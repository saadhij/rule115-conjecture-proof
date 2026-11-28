module

public import Words

@[expose] public section

namespace Rule115
open Equiv Color

variable {w : ℕ} {r : Color}

def parent (v : Word w r) : Word w r :=
  ⟨v.val.tail, by cases v with | mk s h => cases s with
                  | nil => trivial
                  | cons _ _ => exact h.1⟩

@[simp] theorem parent_val (v : Word w r) : (parent v).val = v.val.tail := rfl

noncomputable def edges (w) (r a : Color) : List (Word w r) :=
  (Finset.univ.toList.filter (fun v => v.val.head? == some a))

@[simp] theorem mem_edges (a : Color) (v : Word w r) :
    v ∈ edges w r a ↔ v.val.head? = some a := by simp [edges]

theorem edges_nodup (w) (r a) : (edges w r a).Nodup :=
  Finset.univ.nodup_toList.filter _

noncomputable def move (a : Color) : Perm (Word w r) := Tree.product parent (edges w r a)
noncomputable def round (w) (r) : Perm (Word w r) :=
  move T * (move O * move I)

theorem round_cycle (w r) : (round w r).IsCycleOn Set.univ := by
  let es := edges w r T ++ (edges w r O ++ edges w r I)
  have hn (a b : Color) (hab : a ≠ b) (v : Word w r) (hv : v ∈ edges w r a)
      (u : Word w r) (hu : u ∈ edges w r b) : v ≠ u := by
    rintro rfl
    exact hab (Option.some.inj ((mem_edges _ _).mp hv |>.symm.trans ((mem_edges _ _).mp hu)))
  have nd : es.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨edges_nodup .., List.nodup_append.mpr ⟨edges_nodup .., edges_nodup .., hn O I (by decide)⟩, ?_⟩
    intro v hv u hu
    rcases List.mem_append.mp hu with h | h
    · exact hn T O (by decide) _ hv _ h
    · exact hn T I (by decide) _ hv _ h
  let root : Word w r := ⟨[], trivial⟩
  have hc (x : Word w r) : x ∈ es ↔ x ≠ root := by
    change x ∈ edges w r T ++ (edges w r O ++ edges w r I) ↔ x ≠ root
    rw [List.mem_append, List.mem_append, mem_edges, mem_edges, mem_edges]
    rw [ne_eq, Subtype.ext_iff]
    obtain ⟨s,h⟩ := x
    change (s.head? = some T ∨ s.head? = some O ∨ s.head? = some I) ↔ s ≠ []
    cases s with
    | nil => simp
    | cons c s => cases c <;> simp
  have hr (x : Word w r) (hx : x ∈ es) : (parent x).val.length < x.val.length := by
    have h := (hc x).mp hx
    obtain ⟨s,hs⟩ := x
    cases s with
    | nil => exact (h rfl).elim
    | cons c s => exact Nat.lt_succ_self _
  simpa [es, Tree.product_append, round, move] using
    Tree.edge_product_single_cycle parent root (fun v => v.val.length) es nd hc hr

private theorem matching {a : Color} {x y : Word w r} (hx : x ∈ edges w r a)
    (hy : y ∈ edges w r a) (hne : x ≠ y) :
    x ≠ parent y ∧ parent x ≠ y ∧ parent x ≠ parent y := by
  rw [mem_edges] at hx hy
  obtain ⟨xs,hxs⟩ := x
  obtain ⟨ys,hys⟩ := y
  cases xs with
  | nil => simp at hx
  | cons c xs =>
    cases ys with
    | nil => simp at hy
    | cons d ys =>
      simp only [List.head?_cons, Option.some.injEq] at hx hy
      subst c; subst d
      have no (s : List Color) (hs : Can w r a s) : ∀ t, s ≠ a :: t := by
        rintro t rfl; exact hs.2.1 rfl
      refine ⟨fun e => no ys hys.2 xs (congrArg Subtype.val e).symm,
        fun e => no xs hxs.2 ys (congrArg Subtype.val e), ?_⟩
      intro e
      exact hne (Subtype.ext (congrArg (List.cons a) (congrArg Subtype.val e)))

theorem move_edge {a : Color} {v : Word w r} (hv : v ∈ edges w r a) :
    move a v = parent v ∧ move a (parent v) = v := by
  obtain ⟨l,t,eq⟩ := List.append_of_mem hv
  have nd := edges_nodup w r a
  rw [eq, List.nodup_append] at nd
  have other (x) (hx : x ∈ l ++ t) : x ∈ edges w r a ∧ x ≠ v := by
    rw [eq]
    rcases List.mem_append.mp hx with h | h
    · exact ⟨List.mem_append_left _ h, nd.2.2 _ h _ (by simp)⟩
    · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ h),
        fun e => (List.nodup_cons.mp nd.2.1).1 (e ▸ h)⟩
  have fix (s : List (Word w r)) (hs : ∀ x ∈ s, x ∈ l ++ t) :
      Tree.product parent s v = v ∧ Tree.product parent s (parent v) = parent v := by
    have ho x hx := other x (hs x hx)
    have hm x hx := matching (ho x hx).1 hv (ho x hx).2
    exact ⟨Tree.product_fixes _ (fun x hx => ⟨(ho x hx).2, (hm x hx).2.1⟩),
      Tree.product_fixes _ (fun x hx => ⟨(hm x hx).1, (hm x hx).2.2⟩)⟩
  have hl := fix l (fun _ => List.mem_append_left _)
  have ht := fix t (fun _ => List.mem_append_right _)
  simp [move, eq, Tree.product_append, Tree.product, Perm.mul_apply, hl, ht]

instance (w r a s) : Decidable (Can w r a s) := by unfold Can; infer_instance

def rawMove (w : ℕ) (r a : Color) (s : List Color) : List Color :=
  if s.head? = some a then s.tail else if Can w r a s then a :: s else s

theorem move_val (a : Color) (v : Word w r) :
    (move a v).val = rawMove w r a v.val := by
  unfold rawMove
  split_ifs with hd can
  · exact congrArg Subtype.val (move_edge ((mem_edges a v).mpr hd)).1
  · let child : Word w r := ⟨a :: v.val, v.property, can⟩
    have ep : parent child = v := Subtype.ext rfl
    have h := (move_edge ((mem_edges a child).mpr rfl)).2
    rw [ep] at h
    exact congrArg Subtype.val h
  · have fixed : move a v = v := by
      apply Tree.product_fixes
      intro x hx
      have h := (mem_edges _ _).mp hx
      refine ⟨fun e => hd (e ▸ h), ?_⟩
      rintro rfl
      obtain ⟨s,hs⟩ := x
      cases s with
      | nil => simp at h
      | cons b s =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst b
        exact can hs.2
    exact congrArg Subtype.val fixed

end Rule115
