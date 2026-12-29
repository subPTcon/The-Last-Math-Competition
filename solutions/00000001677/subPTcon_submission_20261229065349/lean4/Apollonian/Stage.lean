import Apollonian.Watch

/-! A finite-state construction for uniform subdivision of the bounded
faces. The first insertion is forced. Two of its three child faces are
marked. The marks do not affect which faces are available for selection. -/

namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

structure Seed (V : Type) [DecidableEq V] where
  f : Face V
  d : V
  proper : f.Proper
  out : d ∉ f.corners

structure Stage (V : Type) where
  p : V → Finset V
  all : Cell V
  red : Cell V
  blue : Cell V

def Stage.next (D : Stage V) (x : V) (g : Face V) : Stage V :=
  ⟨update D.p g x, D.all.split g x, D.red.follow g x, D.blue.follow g x⟩

namespace Seed

variable (s : Seed V)

def a : Face V := s.f.left s.d
def b : Face V := s.f.mid s.d

def initial : Stage V :=
  let p := fun v =>
    if v = s.f.a then {s.f.b} else if v = s.f.b then {s.f.c} else {s.f.a}
  ⟨update p s.f s.d, (Cell.start s.f).split s.f s.d, Cell.start s.a, Cell.start s.b⟩

theorem a_child : s.a ∈ s.f.children s.d := by simp [a, Face.children]
theorem b_child : s.b ∈ s.f.children s.d := by simp [b, Face.children]

theorem distinct : s.a ≠ s.b := by
  intro eq
  have h := congrArg Face.a eq
  exact s.out (Face.mem.mpr (.inl h))

end Seed

/-- The full history and the two marked subhistories obey the same
face-splitting rule. -/
structure Valid (s : Seed V) (D : Stage V) : Prop where
  pa : D.p s.f.a = {s.f.b}
  pb : D.p s.f.b = {s.f.c}
  pc : D.p s.f.c = {s.f.a}
  full : Patch D.p s.f D.all.inn D.all.front
  red : Watch D.p s.f D.all s.a D.red
  blue : Watch D.p s.f D.all s.b D.blue
  apart : Disjoint D.red.inn D.blue.inn
  diff : Disjoint D.red.front D.blue.front

namespace Seed
variable (s : Seed V)

private theorem init_watch (g : Face V) (hg : g ∈ s.f.children s.d) :
    Watch s.initial.p s.f s.initial.all g (Cell.start g) := by
  refine ⟨Face.proper_child hg s.proper s.out, ?_, .seed, empty_subset _, ?_, ?_, ?_⟩
  · simpa [initial, Cell.split, Cell.start, insert_union] using (Face.child hg).2
  · simp [initial, Cell.split, Cell.start, Face.renew, hg]
  · simp [Cell.start]
  · simp [Cell.start]

theorem valid : Valid s s.initial := by
  have hd := s.out
  simp only [Face.mem, not_or] at hd
  refine ⟨?_, ?_, ?_, ?_, s.init_watch _ s.a_child, s.init_watch _ s.b_child, ?_, ?_⟩
  · simp [initial, update, Ne.symm hd.1]
  · simp [initial, update, Ne.symm hd.2.1, s.proper.1.symm]
  · simp [initial, update, Ne.symm hd.2.2, s.proper.2.1.symm, s.proper.2.2.symm]
  · exact updated (D := Cell.start s.f) Patch.seed (mem_singleton_self _)
      (by simp [Cell.start, s.out])
  · simp [initial, Cell.start]
  · simp [initial, Cell.start, s.distinct.symm]

end Seed

namespace Valid

variable {s : Seed V} {D : Stage V} {x : V} {g : Face V}

theorem support (h : Valid s D) :
    ∀ u ∈ D.all.inn ∪ s.f.corners, D.p u ⊆ D.all.inn ∪ s.f.corners := by
  intro u hu
  rcases mem_union.mp hu with a | a
  · exact (h.full.inside s.proper u a).2.1
  · rcases Face.mem.mp a with rfl | rfl | rfl <;> simp [h.pa, h.pb, h.pc, subset_iff]

private theorem disj (h : Valid s D) (hx : x ∉ D.all.inn ∪ s.f.corners) (g : Face V) :
    Disjoint (D.red.follow g x).inn (D.blue.follow g x).inn ∧
    Disjoint (D.red.follow g x).front (D.blue.follow g x).front := by
  have abs := h.full.absent s.proper hx
  by_cases red : g ∈ D.red.front
  · have blue := disjoint_left.mp h.diff red
    simp only [Cell.follow, if_pos red, if_neg blue, Cell.split, Face.renew]
    refine ⟨disjoint_insert_left.mpr ⟨fun a => hx (mem_union_left _ (h.blue.inn a)), h.apart⟩,
      disjoint_union_left.mpr ⟨h.diff.mono_left (erase_subset _ _), ?_⟩⟩
    exact (Face.fresh_separates g (fun u hu => abs u (h.blue.front hu))).symm
  · by_cases blue : g ∈ D.blue.front
    · simp only [Cell.follow, if_neg red, if_pos blue, Cell.split, Face.renew]
      refine ⟨disjoint_insert_right.mpr ⟨fun a => hx (mem_union_left _ (h.red.inn a)), h.apart⟩,
        disjoint_union_right.mpr ⟨h.diff.mono_right (erase_subset _ _), ?_⟩⟩
      exact Face.fresh_separates g (fun u hu => abs u (h.red.front hu))
    · simpa only [Cell.follow, if_neg red, if_neg blue] using And.intro h.apart h.diff

theorem next (h : Valid s D) (hx : x ∉ D.all.inn ∪ s.f.corners) (act : g ∈ D.all.front) :
    Valid s (D.next x g) := by
  obtain ⟨ap, di⟩ := h.disj hx g
  refine ⟨?_, ?_, ?_, updated h.full act hx,
    h.red.advance h.full s.proper act hx h.support,
    h.blue.advance h.full s.proper act hx h.support, ap, di⟩
  all_goals
    simp only [mem_union, Face.mem, not_or] at hx
    simp [Stage.next, update, Ne.symm hx.2.1, Ne.symm hx.2.2.1, Ne.symm hx.2.2.2, h.pa, h.pb, h.pc]

/-- At the last step the stage gives the same network as the
chronological definition, with no subdivision of the outer face. -/
def finish (h : Valid s D) (done : ∀ v, v ∈ D.all.inn ∪ s.f.corners) : Network V where
  p := D.p
  f := s.f
  proper := s.proper
  pa := h.pa
  pb := h.pb
  pc := h.pc
  s := D.all.inn
  t := ∅
  frontS := D.all.front
  frontT := {s.f}
  first := h.full
  second := .seed
  apart := by simp
  cover := fun v => by
    rcases mem_union.mp (done v) with a | a
    · exact .inr (.inl a)
    · exact .inl a

end Valid
end TLMC.P00000001677
