module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section

namespace Rule115.Tree
open Equiv

variable {V : Type*} [DecidableEq V] (parent : V → V)

/-- The order of the list specifies the order of multiplication. -/
def product : List V → Perm V
  | [] => 1
  | v :: vs => swap v (parent v) * product vs

theorem product_append (xs ys : List V) :
    product parent (xs ++ ys) = product parent xs * product parent ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih, mul_assoc]

theorem product_fixes {xs : List V} {v : V}
    (h : ∀ x ∈ xs, x ≠ v ∧ parent x ≠ v) : product parent xs v = v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [product, Perm.mul_apply, ih (fun y hy => h y (by simp [hy]))]
    exact swap_apply_of_ne_of_ne (h x (by simp)).1.symm (h x (by simp)).2.symm

private theorem label_swap {B : Type*} (f : V → B) {x y : V} (h : f x = f y) (v : V) :
    f (swap x y v) = f v := by
  by_cases hx : v = x
  · subst v; simpa using h.symm
  by_cases hy : v = y
  · subst v; simpa using h
  rw [swap_apply_of_ne_of_ne hx hy]

theorem label_product {B : Type*} (f : V → B) {xs : List V}
    (h : ∀ v ∈ xs, f v = f (parent v)) (u : V) : f (product parent xs u) = f u := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [product, Perm.mul_apply, label_swap f (h x (by simp))]
    exact ih (fun v hv => h v (by simp [hv])) _

/-- Peel a maximal-rank leaf. A coloring restored by a complete sweep
is constant across every edge of the forest. -/
theorem rigid {B : Type*} (rank : V → ℕ) (f : V → B) (xs : List V)
    (hd : xs.Nodup) (hr : ∀ x ∈ xs, rank (parent x) < rank x)
    (hf : ∀ v, f (product parent xs v) = f v) :
    ∀ x ∈ xs, f x = f (parent x) := by
  classical
  induction n : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp
    | cons u us =>
      let edges := u :: us
      obtain ⟨v, hv, hmax⟩ := edges.toFinset.exists_max_image rank ⟨u, by simp [edges]⟩
      obtain ⟨left, right, heq⟩ := List.append_of_mem (List.mem_toFinset.mp hv)
      change u :: us = left ++ v :: right at heq
      rw [heq] at hd hr hf n ⊢
      have hparts := List.nodup_append.mp hd
      have hn : (left ++ right).Nodup := by
        apply List.nodup_append.mpr
        exact ⟨hparts.1, (List.nodup_cons.mp hparts.2.1).2,
          fun x hx y hy => hparts.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
      have hless (x) (hx : x ∈ left ++ right) : rank (parent x) < rank v := by
        have hmem : x ∈ left ++ v :: right := by simpa only [List.mem_append, List.mem_cons] using (List.mem_append.mp hx).imp_right Or.inr
        exact lt_of_lt_of_le (hr x hmem) (hmax x (List.mem_toFinset.mpr (by change x ∈ u :: us; rw [heq]; exact hmem)))
      have hoff (x) (hx : x ∈ left ++ right) : x ≠ v ∧ parent x ≠ v := by
        constructor
        · rintro rfl
          rcases List.mem_append.mp hx with h | h
          · exact hparts.2.2 _ h _ (by simp) rfl
          · exact (List.nodup_cons.mp hparts.2.1).1 h
        · intro e; exact (ne_of_lt (hless x hx)) (congrArg rank e)
      let A := product parent left
      let D := product parent right
      have ha : A v = v := product_fixes parent (fun x hx => hoff x (List.mem_append_left _ hx))
      have hb : D v = v := product_fixes parent (fun x hx => hoff x (List.mem_append_right _ hx))
      have H (z) : f (A (swap v (parent v) (D z))) = f z := by
        simpa [A, D, product_append, product, Perm.mul_apply] using hf z
      have edge : f (A v) = f (A (parent v)) := by simpa [hb, ha] using (H v).symm
      have rest (z) : f (product parent (left ++ right) z) = f z := by
        rw [product_append, Perm.mul_apply]
        exact (label_swap (fun t => f (A t)) edge (D z)).symm.trans (H z)
      have small := ih (left ++ right).length (by simp only [List.length_append, List.length_cons] at n ⊢; omega) (left ++ right) hn
        (fun x hx => hr x (by simpa only [List.mem_append, List.mem_cons] using
          ((List.mem_append.mp hx).imp_right Or.inr))) rest rfl
      have keep (z) : f (A z) = f z :=
        label_product parent f (fun x hx => small x (List.mem_append_left _ hx)) z
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact small x (List.mem_append_left _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · simpa only [keep] using edge
      · exact small x (List.mem_append_right _ hx)

/-- Every ordering of the edges of a finite rooted tree gives one cycle,
including the singleton tree. Each nonroot vertex indexes its parent edge.
Strict decrease of rank certifies acyclicity and termination at the root. -/
theorem edge_product_single_cycle (root : V) (rank : V → ℕ) (edges : List V)
    (hd : edges.Nodup) (hc : ∀ x, x ∈ edges ↔ x ≠ root)
    (hr : ∀ x ∈ edges, rank (parent x) < rank x) :
    (product parent edges).IsCycleOn Set.univ := by
  let p := product parent edges
  let f := fun v => p.SameCycle root v
  have h := rigid parent rank f edges hd hr (fun v => propext (Perm.sameCycle_apply_right))
  have hall (v : V) : f v := by
    induction n : rank v using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases e : v = root
      · subst v; exact Perm.SameCycle.rfl
      have hv := (hc v).2 e
      rw [h v hv]
      exact ih _ (by have := hr v hv; omega) _ rfl
  exact ⟨p.bijective.bijOn_univ, fun x _ y _ => (hall x).symm.trans (hall y)⟩

end Rule115.Tree
