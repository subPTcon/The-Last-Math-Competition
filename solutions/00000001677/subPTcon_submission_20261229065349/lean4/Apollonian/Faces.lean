import Apollonian.Counts

/-! Track the incidences with the three boundary vertices of a face
during its subdivision. Each split adds two available faces. -/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

def Face.load (Z : Finset V) (g : Face V) : ℕ :=
  (if g.a ∈ Z then 1 else 0) + (if g.b ∈ Z then 1 else 0) + (if g.c ∈ Z then 1 else 0)

def charge (Z : Finset V) (A : Finset (Face V)) : ℕ := ∑ g ∈ A, g.load Z

namespace Face
variable {f g : Face V} {x : V} {Z : Finset V} {A : Finset (Face V)}

theorem load_eq (h : g.Proper) : g.load Z = (g.corners ∩ Z).card := by
  have e : g.corners ∩ Z = g.corners.filter (· ∈ Z) := by ext; simp
  calc
    _ = ∑ i ∈ g.corners, if i ∈ Z then 1 else 0 := by
      rw [corners, sum_insert (by simp [h.1, h.2.1]), sum_insert (by simp [h.2.2]),
        sum_singleton, load, Nat.add_assoc]
    _ = _ := by rw [sum_boole, e]; simp

@[simp] theorem load_self (g : Face V) : g.load g.corners = 3 := by
  simp [load]

def renew (A : Finset (Face V)) (g : Face V) (x : V) := A.erase g ∪ g.children x

theorem fresh_separates (g : Face V) (absent : ∀ h ∈ A, x ∉ h.corners) :
    Disjoint A (g.children x) := by
  exact disjoint_left.mpr fun h hh hc => absent h hh (child hc).1

theorem new_card (active : g ∈ A) (absent : ∀ h ∈ A, x ∉ h.corners) :
    (renew A g x).card = A.card + 2 := by
  have hx := absent g active
  simp only [mem, not_or] at hx
  have n : (g.children x).card = 3 := by
    simp [children, left, mid, right, hx.1, hx.2.1]
  rw [renew, card_union_of_disjoint ((fresh_separates g absent).mono_left (erase_subset _ _)), n]
  have := card_erase_add_one active
  omega

theorem new_charge (active : g ∈ A) (absent : ∀ h ∈ A, x ∉ h.corners) (hz : x ∉ Z) :
    charge Z (renew A g x) = charge Z A + g.load Z := by
  have hx := absent g active
  simp only [mem, not_or] at hx
  have kids : charge Z (g.children x) = 2 * g.load Z := by
    simp [charge, children, left, mid, right, hx.1, hx.2.1, load, hz]
    omega
  unfold charge at *
  rw [renew, sum_union ((fresh_separates g absent).mono_left (erase_subset _ _)), kids]
  rw [← sum_erase_add A (fun h => h.load Z) active]
  omega

end Face

namespace Patch
variable {p q : V → Finset V} {f : Face V} {S : Finset V} {A : Finset (Face V)}

theorem change_parents (h : Patch p f S A) (same : ∀ v ∈ S, q v = p v) :
    Patch q f S A := by
  induction h with
  | seed => exact .seed
  | step _ act fresh older ih =>
    exact .step (ih fun v hv => same v (mem_insert_of_mem hv)) act fresh
      ((same _ (mem_insert_self _ _)).trans older)

theorem absent (h : Patch p f S A) (hf : f.Proper) {x : V} (hx : x ∉ S ∪ f.corners) :
    ∀ g ∈ A, x ∉ g.corners :=
  fun g hg a => hx ((h.faces hf g hg).2 a)

/-- Boundary incidences on the leaves equal three plus the cut edges
from interior births to original corners. -/
theorem face_counts (h : Patch p f S A) (hf : f.Proper) :
    A.card = 2*S.card + 1 ∧ charge f.corners A = 3 + arcs p S f.corners := by
  induction h with
  | seed => simp [charge, arcs]
  | @step S A g x old active fresh older ih =>
    have out := old.absent hf fresh
    simp only [mem_union, not_or] at fresh
    change (Face.renew A g x).card = _ ∧ charge _ (Face.renew A g x) = _
    rw [Face.new_card active out, Face.new_charge active out fresh.2,
      Face.load_eq (old.faces hf g active).1, card_insert_of_not_mem fresh.1, ih.1, ih.2]
    unfold arcs
    rw [sum_insert fresh.1, older]
    omega

theorem split_arcs (h : Patch p f S A) (hf : f.Proper) :
    arcs p S S + arcs p S f.corners = 3 * S.card := by
  unfold arcs
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ S, 3 := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨eq, sub, _⟩ := h.inside hf v hv
      have d : Disjoint (p v ∩ S) (p v ∩ f.corners) :=
        h.outer.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint d, ← inter_union_distrib_left, inter_eq_left.mpr sub, eq]
    _ = _ := by simp [Nat.mul_comm]

end Patch
end TLMC.P00000001677
