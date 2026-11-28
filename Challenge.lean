module

public import Mathlib.Dynamics.PeriodicPts.Defs

@[expose] public section

/-!
# The even periods of second-order Rule 115

Configurations carry an ordered pair of Boolean rows on the full integer lattice.
The first row at time zero has a single 1 at the origin. The second row is the
word `1(01)^(2i)` centered at the origin, with zeros on both infinite tails.
A return is equality at every integer site in both rows.

The first theorem is Conjecture 3 of Formenti and Kamilya
(https://arxiv.org/html/2606.13159v1#S6.SS3). The second gives all return times.
-/

namespace Rule115

/-- Physical bits in the order (previous row, current row). -/
abbrev Cell := Bool × Bool
/-- Both rows on the whole integer lattice. -/
abbrev Config := ℤ → Cell

/-- Wolfram's table, indexed by 4*left + 2*center + right. -/
def wolfram (l c r : Bool) : Bool :=
  Nat.testBit 115 (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Shift the current bit into memory and XOR Rule 115 with the old memory bit. -/
def step (x : Config) (j : ℤ) : Cell :=
  ((x j).2, Bool.xor (x j).1 (wolfram (x (j-1)).2 (x j).2 (x (j+1)).2))

/-- Single memory pulse and centered alternating current word of radius 2i. -/
def initial (i : ℕ) (j : ℤ) : Cell :=
  (decide (j = 0), decide (-(2*(i:ℤ)) ≤ j ∧ j ≤ 2*(i:ℤ) ∧ j % 2 = 0))

namespace Palomar
open Function

/-- Formenti and Kamilya's Conjecture 3, including the case i = 0. -/
theorem even_period (i : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ step^[n] (initial i) = initial i}
      ((2 * 4^(2*i+2) - 7 * 4^(i+1) + 5) / 3) := by
  sorry

/-- Every return time, including zero, is a multiple of the exact period. -/
theorem return_times (i n : ℕ) :
    step^[n] (initial i) = initial i ↔
      ((2 * 4^(2*i+2) - 7 * 4^(i+1) + 5) / 3) ∣ n := by
  sorry

end Palomar
end Rule115
