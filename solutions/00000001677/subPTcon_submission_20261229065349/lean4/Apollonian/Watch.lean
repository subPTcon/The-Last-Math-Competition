import Apollonian.Faces

/-!
One marked subtriangle evolves only when the selected face belongs to
it. The tracked vertices are insulated from all other active faces.
-/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

structure Cell (V : Type) where
  inn : Finset V
  front : Finset (Face V)

namespace Cell

def start (g : Face V) : Cell V := ⟨∅, {g}⟩

def split (A : Cell V) (g : Face V) (x : V) : Cell V :=
  ⟨insert x A.inn, Face.renew A.front g x⟩

def follow (A : Cell V) (g : Face V) (x : V) : Cell V :=
  if g ∈ A.front then A.split g x else A

end Cell

/-- All old parent lists are preserved, including the initial edges. -/
def update (p : V → Finset V) (g : Face V) (x v : V) : Finset V :=
  if v = x then g.corners else p v

theorem updated {p : V → Finset V} {f g : Face V} {D : Cell V} {x : V}
    (h : Patch p f D.inn D.front) (act : g ∈ D.front) (fresh : x ∉ D.inn ∪ f.corners) :
    Patch (update p g x) f (D.split g x).inn (D.split g x).front := by
  have old : Patch (update p g x) f D.inn D.front := by
    apply h.change_parents
    intro y hy
    have ne : y ≠ x := by rintro rfl; exact fresh (mem_union_left _ hy)
    simp [update, ne]
  exact old.step act fresh (by simp [update])

structure Watch (p : V → Finset V) (f : Face V) (D : Cell V) (b : Face V) (A : Cell V) :
    Prop where
  proper : b.Proper
  corners : b.corners ⊆ D.inn ∪ f.corners
  patch : Patch p b A.inn A.front
  inn : A.inn ⊆ D.inn
  front : A.front ⊆ D.front
  insulated : ∀ h ∈ D.front, h ∉ A.front → Disjoint h.corners A.inn
  sealed : ∀ u ∈ D.inn ∪ f.corners, ∀ v ∈ A.inn, v ∈ p u → u ∈ A.inn

namespace Watch

variable {p : V → Finset V} {f b g : Face V} {D A : Cell V} {x : V}

theorem fresh (h : Watch p f D b A) (hx : x ∉ D.inn ∪ f.corners) :
    x ∉ A.inn ∪ b.corners := by
  intro hx'
  rcases mem_union.mp hx' with a | a
  · exact hx (mem_union_left _ (h.inn a))
  · exact hx (h.corners a)

private theorem insulated_step (h : Watch p f D b A) (hp : Patch p f D.inn D.front)
    (pf : f.Proper) (act : g ∈ D.front) (hx : x ∉ D.inn ∪ f.corners) :
    ∀ t ∈ (D.split g x).front, t ∉ (A.follow g x).front →
      Disjoint t.corners (A.follow g x).inn := by
  intro t ht out
  rcases mem_union.mp ht with old | young
  · obtain ⟨ne, mem⟩ := mem_erase.mp old
    by_cases sel : g ∈ A.front
    · simp only [Cell.follow, if_pos sel, Cell.split, Face.renew] at out ⊢
      exact disjoint_insert_right.mpr ⟨hp.absent pf hx _ mem, h.insulated _ mem
        (fun u => out (mem_union_left _ (mem_erase.mpr ⟨ne, u⟩)))⟩
    · simp only [Cell.follow, if_neg sel] at out ⊢
      exact h.insulated _ mem out
  · by_cases sel : g ∈ A.front
    · simp only [Cell.follow, if_pos sel, Cell.split, Face.renew] at out
      exact (out (mem_union_right _ young)).elim
    · simp only [Cell.follow, if_neg sel]
      apply Disjoint.mono_left (Face.child young).2
      exact disjoint_insert_left.mpr
        ⟨fun a => hx (mem_union_left _ (h.inn a)), h.insulated g act sel⟩

private theorem sealed_step (h : Watch p f D b A) (act : g ∈ D.front) (hx : x ∉ D.inn ∪ f.corners)
    (support : ∀ u ∈ D.inn ∪ f.corners, p u ⊆ D.inn ∪ f.corners) :
    ∀ u ∈ (D.split g x).inn ∪ f.corners, ∀ v ∈ (A.follow g x).inn,
      v ∈ update p g x u → u ∈ (A.follow g x).inn := by
  intro u hu v hv e
  by_cases eq : u = x
  · subst u
    by_cases sel : g ∈ A.front
    · simp [Cell.follow, sel, Cell.split]
    · simp only [Cell.follow, if_neg sel] at hv
      simp only [update, if_true] at e
      exact (disjoint_left.mp (h.insulated g act sel) e hv).elim
  · simp only [update, if_neg eq] at e
    have prev : u ∈ D.inn ∪ f.corners := by
      simpa [Cell.split, insert_union, eq] using hu
    have ne : v ≠ x := fun e' => hx (e' ▸ support u prev e)
    by_cases sel : g ∈ A.front
    · simp only [Cell.follow, if_pos sel, Cell.split, mem_insert, ne, eq, false_or] at hv ⊢
      exact h.sealed u prev v hv e
    · simp only [Cell.follow, if_neg sel] at hv ⊢
      exact h.sealed u prev v hv e

theorem advance (h : Watch p f D b A) (hp : Patch p f D.inn D.front)
    (pf : f.Proper) (act : g ∈ D.front) (hx : x ∉ D.inn ∪ f.corners)
    (support : ∀ u ∈ D.inn ∪ f.corners, p u ⊆ D.inn ∪ f.corners) :
    Watch (update p g x) f (D.split g x) b (A.follow g x) := by
  have fresh := h.fresh hx
  refine ⟨h.proper, h.corners.trans (union_subset_union (subset_insert _ _) (Subset.refl _)),
    ?_, ?_, ?_, h.insulated_step hp pf act hx, h.sealed_step act hx support⟩
  · by_cases sel : g ∈ A.front
    · rw [Cell.follow, if_pos sel]
      exact updated h.patch sel fresh
    · rw [Cell.follow, if_neg sel]
      apply h.patch.change_parents
      intro u hu
      have ne : u ≠ x := by rintro rfl; exact fresh (mem_union_left _ hu)
      simp [update, ne]
  · unfold Cell.follow
    split
    · exact insert_subset_insert _ h.inn
    · exact h.inn.trans (subset_insert _ _)
  · by_cases sel : g ∈ A.front
    · rw [Cell.follow, if_pos sel]
      exact union_subset_union (erase_subset_erase _ h.front) (Subset.refl _)
    · rw [Cell.follow, if_neg sel]
      intro t ht
      have ne : t ≠ g := by rintro rfl; exact sel ht
      exact mem_union_left _ (mem_erase.mpr ⟨ne, h.front ht⟩)

end Watch
end TLMC.P00000001677
