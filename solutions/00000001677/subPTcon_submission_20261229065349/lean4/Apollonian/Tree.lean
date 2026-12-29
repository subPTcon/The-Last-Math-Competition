import Apollonian.Process

/-! Recover the rooted ternary subdivision tree from any insertion history.
A leaf is an available face. Subtrees keep track of disjoint sets of vertices.
-/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

/-- The interior indices and the current leaves of a subdivision tree. -/
inductive Tree (p : V → Finset V) : Face V → Finset V → Finset (Face V) → Prop
  | leaf (f) : Tree p f ∅ {f}
  | node {f : Face V} {x : V} {L M R A B C}
      (birth : p x = f.corners) (new : x ∉ L ∪ M ∪ R)
      (lm : Disjoint L M) (lr : Disjoint L R) (mr : Disjoint M R)
      (l : Tree p (f.left x) L A) (m : Tree p (f.mid x) M B)
      (r : Tree p (f.right x) R C) :
      Tree p f (insert x (L ∪ M ∪ R)) (A ∪ B ∪ C)

namespace Tree
variable {p : V → Finset V} {f g : Face V} {x : V}
  {S : Finset V} {A B C D : Finset (Face V)}

private theorem retain_left (h : A.erase g ∪ D ⊆ C) :
    (A ∪ B).erase g ∪ D ⊆ C ∪ B := by
  intro t ht
  simp only [mem_union, mem_erase] at ht
  rcases ht with ⟨ne, a | b⟩ | d
  · exact mem_union_left _ (h (mem_union_left _ (mem_erase.mpr ⟨ne, a⟩)))
  · exact mem_union_right _ b
  · exact mem_union_left _ (h (mem_union_right _ d))

private theorem retain_right (h : B.erase g ∪ D ⊆ C) :
    (A ∪ B).erase g ∪ D ⊆ A ∪ C := by
  rw [union_comm A B, union_comm A C]
  exact retain_left h

/-- A split extends the tree and preserves all other active faces.
Coverage suffices, so no arbitrary ordering of the leaves is needed. -/
theorem expand (tree : Tree p f S A) (active : g ∈ A)
    (fresh : x ∉ S) (birth : p x = g.corners) :
    ∃ A', Tree p f (insert x S) A' ∧ A.erase g ∪ g.children x ⊆ A' := by
  induction tree with
  | leaf f =>
    have eq := mem_singleton.mp active
    subst g
    have h := node birth (by simp : x ∉ (∅ : Finset V) ∪ ∅ ∪ ∅)
      (by simp) (by simp) (by simp) (leaf _) (leaf _) (leaf _)
    refine ⟨_, by simpa only [union_empty] using h, ?_⟩
    simp [Face.children, union_assoc, subset_iff]
  | @node f v L M R A B C old nv lm lr mr l m r il im ir =>
    simp only [mem_insert, mem_union, not_or] at fresh
    obtain ⟨xv, ⟨xl, xm⟩, xr⟩ := fresh
    simp only [mem_union, not_or] at nv
    simp only [mem_union] at active
    rcases active with (a | b) | c
    · obtain ⟨D, step, keep⟩ := il a xl
      have h := node old (by simp [nv, Ne.symm xv])
        (disjoint_insert_left.mpr ⟨xm, lm⟩) (disjoint_insert_left.mpr ⟨xr, lr⟩) mr
        step m r
      refine ⟨_, ?_, retain_left (retain_left keep)⟩
      rw [insert_union, insert_union, insert_comm] at h
      exact h
    · obtain ⟨D, step, keep⟩ := im b xm
      have h := node old (by simp [nv, Ne.symm xv])
        (disjoint_insert_right.mpr ⟨xl, lm⟩) lr (disjoint_insert_left.mpr ⟨xr, mr⟩)
        l step r
      refine ⟨_, ?_, retain_left (retain_right keep)⟩
      rw [union_insert, insert_union, insert_comm] at h
      exact h
    · obtain ⟨D, step, keep⟩ := ir c xr
      have h := node old (by simp [nv, Ne.symm xv]) lm
        (disjoint_insert_right.mpr ⟨xl, lr⟩) (disjoint_insert_right.mpr ⟨xm, mr⟩)
        l m step
      refine ⟨_, ?_, retain_right keep⟩
      rw [union_insert, insert_comm] at h
      exact h

/-- All older neighbors of an interior vertex are local to this triangle. -/
theorem support (t : Tree p f S A) : ∀ v ∈ S, p v ⊆ S ∪ f.corners := by
  induction t with
  | leaf => simp
  | @node f v L M R A B C birth _ _ _ _ _ _ _ l m r =>
    intro u hu y hy
    simp only [mem_insert, mem_union] at hu ⊢
    rcases hu with rfl | (hu | hu) | hu
    · exact .inr (birth ▸ hy)
    · have a := l u hu hy
      simp only [mem_union, Face.mem, Face.left] at a
      simp only [Face.mem]
      tauto
    · have a := m u hu hy
      simp only [mem_union, Face.mem, Face.mid] at a
      simp only [Face.mem]
      tauto
    · have a := r u hu hy
      simp only [mem_union, Face.mem, Face.right] at a
      simp only [Face.mem]
      tauto

/-- If the region touches a designated corner, every interior vertex
has an older neighbor among the interiors and that corner. -/
theorem hit (t : Tree p f S A) {U : Finset V} (sub : S ⊆ U)
    (corner : (f.corners ∩ U).Nonempty) : ∀ v ∈ S, (p v ∩ U).Nonempty := by
  induction t with
  | leaf => simp
  | @node f x L M R A B C birth _ _ _ _ _ _ _ l m r =>
    have xu := sub (mem_insert_self _ _)
    intro y hy
    simp only [mem_insert, mem_union] at hy
    rcases hy with rfl | (hy | hy) | hy
    · rwa [birth]
    · exact l (fun _ h => sub (by simp [h])) ⟨x, mem_inter.mpr ⟨by simp [Face.left], xu⟩⟩ y hy
    · exact m (fun _ h => sub (by simp [h])) ⟨x, mem_inter.mpr ⟨by simp [Face.mid], xu⟩⟩ y hy
    · exact r (fun _ h => sub (by simp [h])) ⟨x, mem_inter.mpr ⟨by simp [Face.right], xu⟩⟩ y hy

end Tree

theorem Patch.tree {p : V → Finset V} {f : Face V} {S : Finset V}
    {A : Finset (Face V)} (h : Patch p f S A) : ∃ B, Tree p f S B ∧ A ⊆ B := by
  induction h with
  | seed => exact ⟨_, Tree.leaf _, Subset.refl _⟩
  | @step S A g x _ active fresh birth ih =>
    obtain ⟨B, t, sub⟩ := ih
    obtain ⟨C, tc, cover⟩ :=
      t.expand (sub active) (fun u => fresh (mem_union_left _ u)) birth
    exact ⟨C, tc, (union_subset_union (erase_subset_erase _ sub) (Subset.refl _)).trans cover⟩

end TLMC.P00000001677
