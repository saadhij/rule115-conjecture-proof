module

public import Physical
public import Tree

@[expose] public section

namespace Rule115
open Color

/-- The stored list is the non-3 suffix, in spatial order. The omitted
leading cells all have symbol 3 (`none`). The right ghost has color r. -/
def Can (w : ℕ) (r a : Color) (s : List Color) : Prop :=
  s.length < w ∧ a ≠ s.headD r ∧ (s.length + 1 = w → a = O)

def Good (w : ℕ) (r : Color) : List Color → Prop
  | [] => True
  | a :: s => Good w r s ∧ Can w r a s

abbrev Word (w : ℕ) (r : Color) := {s : List Color // Good w r s}

theorem good_length {w r s} (h : Good w r s) : s.length ≤ w := by
  cases s with
  | nil => simp
  | cons a s => exact h.2.1

theorem good_snoc (w : ℕ) (r c : Color) (s : List Color) :
    Good (w+1) r (s ++ [c]) ↔ Good w c s ∧ c ≠ r ∧ (w = 0 → c = O) := by
  induction s with
  | nil => simp [Good, Can]
  | cons b s ih =>
    change (Good (w+1) r (s ++ [c]) ∧ Can (w+1) r b (s ++ [c])) ↔ _
    rw [ih]
    have head : (s ++ [c]).headD r = s.headD c := by cases s <;> rfl
    simp only [Good, Can, head, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_lt_add_iff_right, Nat.add_left_inj]
    tauto

private def snocEmb (c : Color) : List Color ↪ List Color :=
  ⟨(· ++ [c]), fun _ _ => List.append_cancel_right⟩

private def extend (c : Color) (s : Finset (List Color)) := s.map (snocEmb c)

private theorem mem_extend {c s x} : x ∈ extend c s ↔ ∃ y ∈ s, y ++ [c] = x := by
  exact Finset.mem_map

private theorem disj_extend (a b : Color) (s t : Finset (List Color)) (h : a ≠ b) :
    Disjoint (extend a s) (extend b t) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  obtain ⟨u, _, rfl⟩ := mem_extend.mp hx
  obtain ⟨v, _, he⟩ := mem_extend.mp hy
  have := congrArg List.getLast? he
  simp at this
  exact h this.symm

private theorem nil_not_extend (c : Color) (s) : [] ∉ extend c s := by
  simp [mem_extend]

private def words : ℕ → Color → Finset (List Color)
  | 0, _ => {[]}
  | 1, r => if r = O then {[]} else {[], [O]}
  | n+2, r =>
    insert [] (extend (rotate r) (words (n+1) (rotate r)) ∪
      extend (rotate (rotate r)) (words (n+1) (rotate (rotate r))))

private theorem mem_words (w : ℕ) (r : Color) (s : List Color) :
    s ∈ words w r ↔ Good w r s := by
  induction w using Nat.strong_induction_on generalizing r s with
  | h w ih =>
    match w with
    | 0 =>
      cases s <;> simp [words, Good, Can]
    | 1 =>
      cases s with
      | nil => cases r <;> simp [words, Good]
      | cons a s =>
        cases s with
        | nil => cases a <;> cases r <;> simp [words, Good, Can]
        | cons b s => cases r <;> simp [words, Good, Can]
    | n+2 =>
      induction s using List.reverseRecOn with
      | nil => simp [words, Good]
      | append_singleton s c _ =>
        rw [good_snoc]
        have ha := ih (n+1) (by omega)
        simp only [words, Finset.mem_insert, Finset.mem_union, mem_extend]
        constructor
        · rintro (h | ⟨y, hy, e⟩ | ⟨y, hy, e⟩)
          · simp at h
          all_goals
            have ec := congrArg List.getLast? e
            simp at ec
            subst c
            have ey := List.append_cancel_right e
            subst y
            exact ⟨(ha _ _).mp hy, by cases r <;> decide, by omega⟩
        · rintro ⟨hs, hcr, _⟩
          have cases' : c = rotate r ∨ c = rotate (rotate r) := by
            cases c <;> cases r <;> simp_all [rotate]
          rcases cases' with rfl | rfl
          · exact Or.inr (Or.inl ⟨_, (ha _ _).mpr hs, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, (ha _ _).mpr hs, rfl⟩)

@[no_expose] instance wordFintype (w : ℕ) (r : Color) : Fintype (Word w r) :=
  Fintype.subtype (words w r) (mem_words w r)

instance (w : ℕ) (r : Color) : DecidableEq (Word w r) := Subtype.instDecidableEq
instance (w : ℕ) (r : Color) : Inhabited (Word w r) := ⟨⟨[], trivial⟩⟩

def count (w : ℕ) (r : Color) := Fintype.card (Word w r)

private theorem count_eq (w r) : count w r = (words w r).card := by
  let : Fintype {s // Good w r s} := wordFintype w r
  exact Fintype.card_of_subtype (words w r) (mem_words w r)

theorem count_succ_succ (n : ℕ) (r : Color) :
    count (n+2) r = 1 + count (n+1) (rotate r) + count (n+1) (rotate (rotate r)) := by
  simp only [count_eq, words]
  rw [Finset.card_insert_of_notMem (by simp [nil_not_extend]),
    Finset.card_union_of_disjoint (disj_extend _ _ _ _ (by cases r <;> decide))]
  simp only [extend, Finset.card_map]
  omega

/-- Simultaneous counts avoid division until after both recurrences are solved. -/
theorem counts (i : ℕ) :
    3 * count (2*i) O + 1 = 4^(i+1) ∧
    3 * count (2*i+1) O + 5 = 2*4^(i+1) ∧
    count (2*i+1) I = count (2*i+1) O + 1 ∧
    count (2*i+1) T = count (2*i+1) O + 1 := by
  induction i with
  | zero => simp only [count_eq]; decide
  | succ i ih =>
    have even (r) := count_succ_succ (2*i) r
    have odd (r) := count_succ_succ (2*i+1) r
    have eO := even O
    have eI := even I
    have eT := even T
    have oO := odd O
    have oI := odd I
    have oT := odd T
    simp only [rotate] at eO eI eT oO oI oT
    rw [Nat.mul_succ, pow_succ (4:ℕ) (i+1)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at eO eI eT oO oI oT ⊢
    omega

/-- Division-free closed form, valid also for the empty word. -/
theorem cardinality (w : ℕ) :
    3 * (Fintype.card (Word w O) : ℤ) =
      (2:ℤ)^(w+2) + 2*(-1:ℤ)^w - 3 := by
  obtain ⟨i, e | e⟩ : ∃ i, w = 2*i ∨ w = 2*i+1 :=
    ⟨w/2, by omega⟩
  · subst w
    have h := (counts i).1
    change 3 * count (2*i) O + 1 = 4^(i+1) at h
    have hi : 3 * (count (2*i) O : ℤ) + 1 = (4:ℤ)^(i+1) := by exact_mod_cast h
    change 3 * (count (2*i) O : ℤ) = _
    rw [show 2*i+2 = 2*(i+1) by omega, pow_mul, pow_mul]
    norm_num at *; linarith
  · subst w
    have h := (counts i).2.1
    have hi : 3 * (count (2*i+1) O : ℤ) + 5 = 2*(4:ℤ)^(i+1) := by exact_mod_cast h
    change 3 * (count (2*i+1) O : ℤ) = _
    rw [show 2*i+1+2 = 2*(i+1)+1 by omega, pow_succ, pow_mul,
      pow_succ (-1:ℤ), pow_mul]
    norm_num at *; linarith

end Rule115
