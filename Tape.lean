module

public import Scan

@[expose] public section

namespace Rule115
open Color

def zeroSym : Sym := some O

/-- The origin of a tape is its first list cell. Outside it the normalized
symbol is zero. This definition retains both infinite tails. -/
def tape (xs : List Sym) (j : ℤ) : Sym :=
  if j < 0 then zeroSym else xs[j.toNat]?.getD zeroSym

theorem tape_neg (xs : List Sym) {j : ℤ} (h : j < 0) : tape xs j = zeroSym := by
  simp [tape, h]

theorem tape_past (xs : List Sym) {j : ℤ} (h : (xs.length : ℤ) ≤ j) :
    tape xs j = zeroSym := by
  have hn : xs.length ≤ j.toNat := by omega
  simp [tape, List.getElem?_eq_none hn]

theorem tape_nat (xs : List Sym) (n : ℕ) : tape xs n = xs[n]?.getD zeroSym := by
  simp [tape]

theorem tape_inj {xs ys : List Sym} (h : xs.length = ys.length) (he : tape xs = tape ys) :
    xs = ys := by
  apply List.ext_getElem h
  intro n hx hy
  have := congrFun he (n:ℤ)
  simpa [tape_nat, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] using this

private theorem scan_at (a : Color) (l r : Sym) (s : List Sym) (n : ℕ) (hn : n < s.length) :
    (scan a l s r)[n]?.getD r =
      localMove a ((l::s)[n]?.getD r) (s[n]?.getD r) (s[n+1]?.getD r) := by
  induction s generalizing l n with
  | nil => simp at hn
  | cons c s ih =>
    cases n with
    | zero =>
      cases s <;> rfl
    | succ n =>
      exact ih c n (by simpa using hn)

theorem first_safe {w} (v : Word w O) :
    (render w v.val).headD zeroSym = zeroSym ∨ (render w v.val).headD zeroSym = none := by
  obtain ⟨s,h⟩ := v
  change (render w s).headD zeroSym = _ ∨ (render w s).headD zeroSym = _
  unfold render
  cases e : w - s.length with
  | succ k => simp [List.replicate_succ]
  | zero =>
    cases s with
    | nil => simp
    | cons c s =>
      have hc : c = O := h.2.2.2 (by have := good_length h; simp only [List.length_cons] at *; omega)
      subst c; simp [zeroSym]

private theorem safe_site (a : Color) (l r : Sym) (h : r = zeroSym ∨ r = none) :
    localMove a l zeroSym r = zeroSym := by
  rcases h with rfl | rfl <;> cases a <;> simp [localMove, hot, zeroSym]

theorem tape_scan (a : Color) (xs : List Sym)
    (hs : xs.headD zeroSym = zeroSym ∨ xs.headD zeroSym = none) :
    sweep a (tape xs) = tape (scan a zeroSym xs zeroSym) := by
  funext j
  unfold sweep
  by_cases hj : j < 0
  · rw [tape_neg _ hj, tape_neg _ hj]
    apply safe_site
    by_cases h : j+1 < 0
    · exact Or.inl (tape_neg _ h)
    · have e : j+1 = 0 := by omega
      rw [e]
      have : tape xs 0 = xs.headD zeroSym := by cases xs <;> rfl
      rwa [this]
  by_cases he : (xs.length : ℤ) ≤ j
  · rw [tape_past _ he, tape_past _ (show ((scan a zeroSym xs zeroSym).length : ℤ) ≤ j by simpa using he)]
    exact safe_site _ _ _ (Or.inl (tape_past _ (by omega)))
  lift j to ℕ using (by omega) with n
  have hn : n < xs.length := by omega
  have l : tape xs ((n:ℤ)-1) = (zeroSym::xs)[n]?.getD zeroSym := by
    cases n with
    | zero => rfl
    | succ n => simp [tape]
  have rr : tape xs ((n:ℤ)+1) = xs[n+1]?.getD zeroSym := tape_nat xs (n+1)
  rw [l, rr, tape_nat, tape_nat]
  exact (scan_at a zeroSym zeroSym xs n hn).symm

private theorem scan_append (a : Color) (l r : Sym) (u v : List Sym) :
    scan a l (u++v) r =
      scan a l u (v.headD r) ++ scan a (u.getLastD l) v r := by
  induction u generalizing l with
  | nil => simp [scan]
  | cons c u ih =>
    simp only [List.cons_append, scan, ih]
    cases u <;> rfl

def joined {u v} (x : Word u O) (y : Word v O) : List Sym :=
  render u x.val ++ zeroSym :: render v y.val

theorem joined_inj {u v} {x x' : Word u O} {y y' : Word v O}
    (h : joined x y = joined x' y') : x = x' ∧ y = y' := by
  have inj {w} (a b : Word w O) (e : render w a.val = render w b.val) : a = b := by
    apply Subtype.ext
    have strip (n : ℕ) (s : List Color) : (render n s).filterMap id = s := by
      simp [render]
    exact (strip _ _).symm.trans ((congrArg (List.filterMap id) e).trans (strip _ _))
  have eq := List.append_inj h ((render_length x.property).trans (render_length x'.property).symm)
  exact ⟨inj _ _ eq.1, inj _ _ (List.cons.inj eq.2).2⟩

theorem joined_length {u v} (x : Word u O) (y : Word v O) :
    (joined x y).length = u + (v+1) := by simp [joined, render_length x.property, render_length y.property]

theorem independent {u v} (a) (x : Word u O) (y : Word v O) :
    sweep a (tape (joined x y)) = tape (joined (move a x) (move a y)) := by
  have hf := first_safe x
  have first : (joined x y).headD zeroSym = zeroSym ∨ (joined x y).headD zeroSym = none := by
    unfold joined
    cases eq : render u x.val with
    | nil => simp
    | cons b s => simpa [eq] using hf
  rw [tape_scan _ _ first]
  apply congrArg tape
  unfold joined
  rw [scan_append]
  simp only [List.headD_cons, scan]
  rw [safe_site _ _ _ (first_safe y)]
  unfold zeroSym
  rw [scan_word a x, scan_word a y]

end Rule115
