module

public import Words

@[expose] public section

namespace Rule115
open Color

theorem counts_coprime (i : ℕ) : Nat.Coprime (count (2*i) O) (count (2*i+1) O) := by
  obtain ⟨hA, hB, _⟩ := counts i
  let A := count (2*i) O
  let B := count (2*i+1) O
  have h : B+1 = 2*A := by dsimp [A,B]; omega
  change Nat.gcd A B = 1
  have dv : Nat.gcd A B ∣ B+1 := h ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) _
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right A B)).mpr dv)

/-- Natural-number subtraction is safe here: already 2q² ≥ 7q at i=0. -/
theorem formula (i : ℕ) :
    3 * (count (2*i) O * count (2*i+1) O) =
      (2*4^(2*i+2) - 7*4^(i+1) + 5)/3 := by
  obtain ⟨hA, hB, _⟩ := counts i
  let q := 4^(i+1)
  let A := count (2*i) O
  let B := count (2*i+1) O
  change 3*A+1 = q at hA
  change 3*B+5 = 2*q at hB
  have q4 : 4 ≤ q := by dsimp [q]; rw [pow_succ]; have := Nat.one_le_pow i 4 (by decide); omega
  have exponent : 2*i+2 = (i+1)+(i+1) := by omega
  rw [exponent, pow_add]
  change 3*(A*B) = (2*(q*q)-7*q+5)/3
  have bound : 7*q ≤ 2*(q*q) := by nlinarith [Nat.mul_le_mul_right q q4]
  have eq : 9*(A*B)+7*q = 2*(q*q)+5 := by
    nlinarith [congrArg₂ (·*·) hA hB]
  omega

end Rule115
