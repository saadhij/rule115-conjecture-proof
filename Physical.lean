module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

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

inductive Color | O | I | T deriving DecidableEq, Repr
instance : Fintype Color := ⟨{Color.O, Color.I, Color.T}, fun x => by cases x <;> decide⟩
open Color
abbrev Sym := Option Color
abbrev Row := ℤ → Sym

def rotate : Color → Color | O => I | I => T | T => O
def active : Color → Color | O => I | I => O | T => T

def bits : Sym → Cell
  | some O => (false,false)
  | some I => (false,true)
  | some T => (true,false)
  | none => (true,true)

def decode (p : Color) (s : Sym) : Cell :=
  bits (match p with | O => s | I => s.map rotate | T => s.map (rotate ∘ rotate))

def hot (a : Color) (s : Sym) : Bool := s == none || s == some a

def localMove (a : Color) (l c r : Sym) : Sym :=
  if hot a l && hot a c && !hot a r then
    (if c = none then some a else none)
  else c

def sweep (a : Color) (x : Row) (j : ℤ) : Sym :=
  localMove a (x (j-1)) (x j) (x (j+1))

theorem decode_injective (p : Color) : Function.Injective (decode p) := by
  revert p
  decide

theorem decode_bijective (p : Color) : Function.Bijective (decode p) := by
  refine ⟨decode_injective p, ?_⟩
  rintro ⟨m,c⟩
  cases p <;> cases m <;> cases c <;>
    first | exact ⟨some O,rfl⟩ | exact ⟨some I,rfl⟩ | exact ⟨some T,rfl⟩ | exact ⟨none,rfl⟩

/-- Equality of the two local rules for every phase and every neighborhood. -/
theorem local_conjugacy (p : Color) (l c r : Sym) :
    decode (rotate p) (localMove (active p) l c r) =
      ((decode p c).2, Bool.xor (decode p c).1
        (wolfram (decode p l).2 (decode p c).2 (decode p r).2)) := by
  revert p l c r
  decide

theorem conjugacy (p : Color) (x : Row) :
    step (decode p ∘ x) = decode (rotate p) ∘ sweep (active p) x := by
  funext j
  exact (local_conjugacy ..).symm

end Rule115
