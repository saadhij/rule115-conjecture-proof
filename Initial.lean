module

public import Tape

@[expose] public section

namespace Rule115
open Color

def alt : ℕ → List Color
  | 0 => []
  | i+1 => O :: I :: alt i

@[simp] theorem alt_length (i) : (alt i).length = 2*i := by induction i <;> simp_all [alt]; omega

@[simp] theorem alt_head (i) : (alt i).headD O = O := by cases i <;> rfl

theorem alt_good (i w) (hw : 2*i ≤ w) : Good w O (alt i) := by
  induction i generalizing w with
  | zero => trivial
  | succ i ih =>
    have h : Good w O (alt i) := ih w (by omega)
    have len := alt_length i
    refine ⟨⟨h, ⟨by omega, ?_, by omega⟩⟩, ⟨?_, (show O ≠ I by decide), fun _ => rfl⟩⟩
    · rw [alt_head]; decide
    · simp only [List.length_cons, alt_length]; omega

def leftWord (i : ℕ) : Word (2*i) O := ⟨alt i, alt_good _ _ (by omega)⟩
def rightWord (i : ℕ) : Word (2*i+1) O := ⟨alt i, alt_good _ _ (by omega)⟩

private theorem alt_at (i n) (h : n < 2*i) :
    ((alt i).map some)[n]? = some (some (if n%2=0 then O else I)) := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change ((alt i).map some)[n]? = _
        rw [ih _ (by omega)]
        rw [show (n+1+1)%2 = n%2 by omega]

/-- Spatial translation back to the coordinates used in the paper. -/
def place {u v} (i : ℕ) (p : Color) (x : Word u O) (y : Word v O) : Config :=
  fun j => decode p (tape (joined x y) (j + 2*(i:ℤ) + 1))

private theorem shaped (i : ℕ) :
    joined (leftWord i) (rightWord i) =
      (alt i).map some ++ zeroSym :: none :: (alt i).map some := by
  simp [joined, leftWord, rightWord, render]

theorem initial_place (i : ℕ) : initial i = place i O (leftWord i) (rightWord i) := by
  funext j
  unfold initial place
  rw [shaped]
  let z := j + 2*(i:ℤ) + 1
  change (_, _) = decode O (tape _ z)
  by_cases hz : z < 0
  · rw [tape_neg _ hz]
    have hj : j ≠ 0 := by dsimp [z] at hz; omega
    have hlo : ¬ (-(2*(i:ℤ)) ≤ j) := by dsimp [z] at hz; omega
    simp [hj, hlo, decode, zeroSym, bits]
  have ez : (z.toNat : ℤ) = z := by omega
  rw [tape, ite_eq_right hz]
  by_cases hl : z.toNat < 2*i
  · rw [List.getElem?_append_left (by simpa using hl), alt_at _ _ hl]
    have hj : j ≠ 0 := by dsimp [z] at *; omega
    by_cases hp : z.toNat%2 = 0
    · have h : j % 2 ≠ 0 := by dsimp [z] at *; omega
      simp [hp, hj, h, decode, bits]
    · have h : -(2*(i:ℤ)) ≤ j ∧ j ≤ 2*(i:ℤ) ∧ j%2=0 := by dsimp [z] at *; omega
      simp [hp, hj, h, decode, bits]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, alt_length]
  generalize hd : z.toNat-2*i = d
  cases d with
  | zero =>
    have e : j = -1 := by dsimp [z] at *; omega
    subst j; simp [decode, zeroSym, bits]
  | succ d =>
    cases d with
    | zero =>
      have e : j = 0 := by dsimp [z] at *; omega
      subst j; simp [decode, bits]
    | succ n =>
      change (_, _) = decode O (((alt i).map some)[n]?.getD zeroSym)
      have hj : j ≠ 0 := by dsimp [z] at *; omega
      by_cases h : n < 2*i
      · rw [alt_at _ _ h]
        by_cases hp : n%2=0
        · have hn : j%2 ≠ 0 := by dsimp [z] at *; omega
          simp [hj, hp, hn, decode, bits]
        · have hn : -(2*(i:ℤ)) ≤ j ∧ j ≤ 2*(i:ℤ) ∧ j%2=0 := by dsimp [z] at *; omega
          simp [hj, hp, hn, decode, bits]
      · rw [List.getElem?_eq_none (by simp; omega)]
        have hb : ¬ j ≤ 2*(i:ℤ) := by dsimp [z] at *; omega
        simp [hj, hb, decode, zeroSym, bits]

end Rule115
