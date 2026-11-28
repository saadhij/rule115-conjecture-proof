module

public import ColorMoves

@[expose] public section

namespace Rule115
open Color

def scan (a : Color) (l : Sym) : List Sym → Sym → List Sym
  | [], _ => []
  | c :: s, r => localMove a l c (s.headD r) :: scan a c s r

private theorem at_star (a : Color) (l : Sym) (r : Color) :
    localMove a l none (some r) = if (l = none ∨ l = some a) ∧ r ≠ a then some a else none := by
  revert l r a
  decide

private theorem at_color (a : Color) (l : Sym) (c r : Color) :
    localMove a l (some c) (some r) =
      if (l = none ∨ l = some a) ∧ c = a ∧ r ≠ a then none else some c := by
  revert l c r a
  decide

def render (w : ℕ) (s : List Color) : List Sym :=
  List.replicate (w-s.length) none ++ s.map some

@[simp] theorem render_length {w r s} (h : Good w r s) : (render w s).length = w := by
  simp [render, Nat.sub_add_cancel (good_length h)]

@[simp] theorem scan_length (a l s r) : (scan a l s r).length = s.length := by
  induction s generalizing l <;> simp_all [scan]

theorem head_map_some (s : List Color) (r) :
    (s.map some).headD (some r) = some (s.headD r) := by cases s <;> rfl

private theorem cold_center (a l c : Color) (r : Sym) (h : l ≠ c) :
    localMove a (some l) (some c) r = some c := by
  by_cases e : l = a <;> by_cases d : c = a <;> simp_all [localMove, hot]

private theorem scan_cold {w r} (a l : Color) (s : List Color) (h : Good w r s)
    (hl : l ≠ s.headD r) : scan a (some l) (s.map some) (some r) = s.map some := by
  induction s generalizing l with
  | nil => rfl
  | cons c s ih =>
    simp only [List.map_cons, scan, cold_center a l c _ hl, ih c h.1 h.2.2.1]

private theorem scan_suffix {w r} (a : Color) (l : Sym) (c : Color) (s : List Color)
    (h : Good w r (c::s)) :
    scan a l ((c::s).map some) (some r) =
      localMove a l (some c) (some (s.headD r)) :: s.map some := by
  simp only [List.map_cons, scan, head_map_some, scan_cold a c s h.1 h.2.2.1]

private theorem hot_right (a : Color) (l : Sym) : localMove a l none none = none := by
  simp [localMove, hot]

private theorem stars (a : Color) (l : Sym) (s : List Sym) (r : Sym) (k : ℕ) :
    scan a l (List.replicate (k+1) none ++ s) r =
      List.replicate k none ++
        localMove a (if k=0 then l else none) none (s.headD r) :: scan a none s r := by
  induction k generalizing l with
  | zero => simp [scan, List.replicate_succ]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, scan, ih]
    simp [List.replicate_succ, hot_right]

private theorem shift_star (n : ℕ) (t : List Sym) :
    List.replicate n none ++ none :: t = none :: (List.replicate n none ++ t) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons none) ih

private theorem scan_render_aux {r : Color} (a : Color) (k : ℕ) (s : List Color)
    (h : Good (k+s.length) r s) :
    scan a (some O) (List.replicate k none ++ s.map some) (some r) =
      render (k+s.length) (rawMove (k+s.length) r a s) := by
  cases s with
  | nil =>
    cases k with
    | zero => simp [rawMove, Can, render, scan]
    | succ k =>
      rw [stars]
      cases k <;> cases a <;> cases r <;>
        simp [Can, rawMove, render, scan, at_star, List.replicate_succ, ← List.replicate_succ']
  | cons c s =>
    have hn : c ≠ s.headD r := h.2.2.1
    have hn' := hn.symm
    cases k with
    | zero =>
      have hc : c = O := h.2.2.2 (by simp)
      subst c
      simp only [List.replicate_zero, List.nil_append, scan_suffix a _ _ _ h]
      cases a <;>
        simp_all [Can, rawMove, render, at_color, List.replicate_succ, -List.headD_eq_head?_getD]
    | succ k =>
      rw [stars, scan_suffix a _ _ _ h, head_map_some]
      cases k with
      | zero =>
        cases a <;> cases c <;>
          simp_all +arith [Can, rawMove, render, at_color, at_star, List.replicate_succ,
            -List.headD_eq_head?_getD]
      | succ k =>
        have h₁ : s.length + 1 < k + 1 + 1 + (s.length + 1) := by omega
        have h₂ : s.length + 1 + 1 ≠ k + 1 + 1 + (s.length + 1) := by omega
        have h₃ : k + 1 + 1 + (s.length + 1) - s.length = k+3 := by omega
        have h₄ : k + 1 + 1 + (s.length + 1) - (s.length+1+1) = k+1 := by omega
        cases a <;> cases c <;>
          simp_all [Can, rawMove, render, at_color, at_star, List.replicate_succ,
            -List.headD_eq_head?_getD, shift_star]

theorem scan_word {w r} (a) (v : Word w r) :
    scan a (some O) (render w v.val) (some r) = render w (move a v).val := by
  rw [move_val]
  let k := w-v.val.length
  have eq : k+v.val.length = w := Nat.sub_add_cancel (good_length v.property)
  change scan a (some O) (List.replicate k none ++ v.val.map some) (some r) = _
  simpa only [eq] using scan_render_aux a k v.val (eq.symm ▸ v.property)

end Rule115
