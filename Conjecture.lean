module

public import Initial
public import Arithmetic

@[expose] public section

namespace Rule115
open Color Equiv Function

theorem step_place {u v} (i : ℕ) (p : Color) (x : Word u O) (y : Word v O) :
    step (place i p x y) =
      place i (rotate p) (move (active p) x) (move (active p) y) := by
  let row := fun j : ℤ => tape (joined x y) (j+2*(i:ℤ)+1)
  change step (decode p ∘ row) = _
  rw [conjugacy]
  funext j
  unfold place
  simp only [Function.comp_apply]
  apply congrArg (decode _)
  rw [← independent]
  unfold sweep row
  rw [show j-1+2*(i:ℤ)+1 = j+2*i+1-1 by ring,
      show j+1+2*(i:ℤ)+1 = j+2*i+1+1 by ring]

theorem triple {u v} (i) (n) (x : Word u O) (y : Word v O) :
    step^[3*n] (place i O x y) =
      place i O ((round u O ^ n) x) ((round v O ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    iterate 3 rw [iterate_succ_apply']
    rw [ih, step_place, step_place, step_place, pow_succ', pow_succ']
    rfl

private theorem phase_at_left {u v} (i p) (x : Word u O) (y : Word v O) :
    place i p x y (-2*(i:ℤ)-2) = decode p zeroSym := by
  unfold place
  rw [tape_neg _ (by omega)]

private theorem place_inj {u v} {i p} {x x' : Word u O} {y y' : Word v O}
    (h : place i p x y = place i p x' y') : x = x' ∧ y = y' := by
  apply joined_inj
  apply tape_inj ((joined_length x y).trans (joined_length x' y').symm)
  funext j
  have e := congrFun h (j-2*(i:ℤ)-1)
  unfold place at e
  rw [show j-2*(i:ℤ)-1+2*i+1 = j by ring] at e
  exact decode_injective p e

theorem round_return {w} (x : Word w O) (n : ℕ) :
    (round w O ^ n) x = x ↔ count w O ∣ n := by
  have h : (round w O).IsCycleOn ((Finset.univ : Finset (Word w O)) : Set _) := by
    simpa using round_cycle w O
  exact h.pow_apply_eq (Finset.mem_univ x)

theorem triple_return (i n : ℕ) :
    step^[3*n] (initial i) = initial i ↔ (count (2*i) O * count (2*i+1) O) ∣ n := by
  rw [initial_place, triple]
  constructor
  · intro he
    obtain ⟨hl,hr⟩ := place_inj he
    exact (counts_coprime i).mul_dvd_of_dvd_of_dvd
      ((round_return _ _).mp hl) ((round_return _ _).mp hr)
  · intro hn
    rw [(round_return _ _).mpr (dvd_trans (dvd_mul_right _ _) hn),
        (round_return _ _).mpr (dvd_trans (dvd_mul_left _ _) hn)]

private theorem divisible_by_three (i n : ℕ) (h : step^[n] (initial i) = initial i) : 3 ∣ n := by
  let k := n/3
  have cases' : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by dsimp [k]; omega
  rcases cases' with e | e | e
  · exact ⟨k,e⟩
  · rw [e, initial_place, iterate_succ_apply', triple, step_place] at h
    have he := congrFun h (-2*(i:ℤ)-2)
    rw [phase_at_left, phase_at_left] at he
    contradiction
  · rw [e, initial_place, iterate_succ_apply', iterate_succ_apply', triple,
      step_place, step_place] at h
    have he := congrFun h (-2*(i:ℤ)-2)
    rw [phase_at_left, phase_at_left] at he
    contradiction

/-- Characterizes all returns, including time zero. -/
theorem returns_iff (i n : ℕ) :
    step^[n] (initial i) = initial i ↔ 3*(count (2*i) O * count (2*i+1) O) ∣ n := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := divisible_by_three i n h
    exact Nat.mul_dvd_mul_left 3 ((triple_return i k).mp h)
  · rintro ⟨k,rfl⟩
    rw [Nat.mul_assoc, triple_return]
    exact dvd_mul_right _ _

/-- Formenti–Kamilya, Conjecture 3 (cb-0105). Minimal period of the
second-order Rule 115 map on the full integer lattice, for every even
family parameter k = 2i. -/
theorem conjecture3 (i : ℕ) :
    minimalPeriod step (initial i) = (2*4^(2*i+2) - 7*4^(i+1) + 5)/3 := by
  rw [← formula]
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    exact (returns_iff _ _).mpr dvd_rfl
  · exact (returns_iff _ _).mp (isPeriodicPt_minimalPeriod step (initial i))

/-- Explicit least-positive-return statement. -/
theorem conjecture3_least (i : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ step^[n] (initial i) = initial i}
      ((2*4^(2*i+2) - 7*4^(i+1) + 5)/3) := by
  rw [← conjecture3]
  have positive : 0 < 3*(count (2*i) O * count (2*i+1) O) := by
    have h₁ : 0 < count (2*i) O := Fintype.card_pos
    have h₂ : 0 < count (2*i+1) O := Fintype.card_pos
    positivity
  have hr : IsPeriodicPt step (3*(count (2*i) O * count (2*i+1) O)) (initial i) :=
    (returns_iff _ _).mpr dvd_rfl
  exact ⟨⟨hr.minimalPeriod_pos positive, isPeriodicPt_minimalPeriod ..⟩,
    fun _ hn => IsPeriodicPt.minimalPeriod_le hn.1 hn.2⟩

#print axioms Rule115.conjecture3
#print axioms Rule115.conjecture3_least

end Rule115
