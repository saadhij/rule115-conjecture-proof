module

public import Conjecture

public section

/-!
# Proof of the advertised Rule 115 statements

Both proofs use the full integer-lattice development in this repository.
The separate Challenge supplies the same physical definitions for inspection.
-/

namespace Rule115.Palomar
open Function

/-- Formenti and Kamilya's Conjecture 3, including the case i = 0. -/
theorem even_period (i : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ step^[n] (initial i) = initial i}
      ((2 * 4^(2*i+2) - 7 * 4^(i+1) + 5) / 3) := by
  exact Rule115.conjecture3_least i

/-- Every return time, including zero, is a multiple of the exact period. -/
theorem return_times (i n : ℕ) :
    step^[n] (initial i) = initial i ↔
      ((2 * 4^(2*i+2) - 7 * 4^(i+1) + 5) / 3) ∣ n := by
  rw [← Rule115.formula]
  exact Rule115.returns_iff i n

end Rule115.Palomar
