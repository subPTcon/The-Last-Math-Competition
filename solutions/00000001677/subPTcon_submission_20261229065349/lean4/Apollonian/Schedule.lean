import Apollonian.Stage

/-! The order of the unused labels is specified in advance.
Only the choice of an active face is random. -/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

structure Schedule (s : Seed V) (D : Stage V) (xs : List V) (j : ℕ) : Prop where
  valid : Valid s D
  nodup : xs.Nodup
  fresh : ∀ x ∈ xs, x ∉ D.all.inn ∪ s.f.corners
  cover : ∀ v, v ∈ D.all.inn ∪ s.f.corners ∨ v ∈ xs
  faces : D.all.front.card = 2*j+3

namespace Schedule
variable {s : Seed V} {D : Stage V} {xs : List V} {j : ℕ} {x : V} {g : Face V}

theorem next (h : Schedule s D (x :: xs) j) (act : g ∈ D.all.front) :
    Schedule s (D.next x g) xs (j+1) := by
  have hx := h.fresh x (List.mem_cons_self ..)
  obtain ⟨ne, nd⟩ := List.nodup_cons.mp h.nodup
  refine ⟨h.valid.next hx act, nd, ?_, ?_, ?_⟩
  · intro v hv
    have out := h.fresh v (List.mem_cons_of_mem _ hv)
    have other : v ≠ x := fun e => ne (e ▸ hv)
    simpa only [Stage.next, Cell.split, insert_union, mem_insert, or_iff_right other] using out
  · intro v
    have cover := h.cover v
    simp only [Stage.next, Cell.split, insert_union, mem_insert, List.mem_cons] at cover ⊢
    tauto
  · simp only [Stage.next, Cell.split, Face.new_card act (h.valid.full.absent s.proper hx), h.faces]
    omega

theorem done (h : Schedule s D [] j) : ∀ v, v ∈ D.all.inn ∪ s.f.corners := by
  simpa using h.cover

theorem positive (h : Schedule s D xs j) : 0 < D.all.front.card := by
  rw [h.faces]
  omega

end Schedule

theorem Seed.schedule (s : Seed V) (xs : List V) (nd : xs.Nodup)
    (other : ∀ x ∈ xs, x ≠ s.d ∧ x ∉ s.f.corners)
    (all : ∀ v, v = s.d ∨ v ∈ s.f.corners ∨ v ∈ xs) :
    Schedule s s.initial xs 0 := by
  refine ⟨s.valid, nd, ?_, ?_, ?_⟩
  · simpa [initial, Cell.split, Cell.start] using other
  · simpa [initial, Cell.split, Cell.start, or_assoc] using all
  · rw [(s.valid.full.face_counts s.proper).1]
    simp [initial, Cell.split, Cell.start]

end TLMC.P00000001677
