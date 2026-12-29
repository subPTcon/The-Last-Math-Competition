import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

/-!
Face-by-face construction. A map p records the three older neighbors
of each inserted vertex. Its entries are read only at the corresponding
birth steps. Seed edges are oriented cyclically to count every edge once.
-/

namespace TLMC.P00000001677

open Finset

structure Face (V : Type) where
  a : V
  b : V
  c : V
  deriving DecidableEq

variable {V : Type} [DecidableEq V]

namespace Face

def corners (f : Face V) : Finset V := {f.a, f.b, f.c}

def Proper (f : Face V) : Prop := f.a ≠ f.b ∧ f.a ≠ f.c ∧ f.b ≠ f.c

def left (f : Face V) (x : V) : Face V := ⟨x, f.b, f.c⟩
def mid (f : Face V) (x : V) : Face V := ⟨f.a, x, f.c⟩
def right (f : Face V) (x : V) : Face V := ⟨f.a, f.b, x⟩

def children (f : Face V) (x : V) : Finset (Face V) := {f.left x, f.mid x, f.right x}

@[simp] theorem mem {f : Face V} {x : V} :
    x ∈ f.corners ↔ x = f.a ∨ x = f.b ∨ x = f.c := by
  simp [corners]

theorem card {f : Face V} (h : f.Proper) : f.corners.card = 3 := by
  simp [corners, h.1, h.2.1, h.2.2]

theorem child {f g : Face V} {x : V} (h : g ∈ f.children x) :
    x ∈ g.corners ∧ g.corners ⊆ insert x f.corners := by
  simp only [children, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp [left, mid, right, subset_iff]

theorem proper_child {f g : Face V} {x : V} (h : g ∈ f.children x)
    (hp : f.Proper) (hx : x ∉ f.corners) : g.Proper := by
  simp only [children, mem_insert, mem_singleton] at h
  simp only [mem, not_or] at hx
  rcases h with rfl | rfl | rfl
  · exact ⟨hx.2.1, hx.2.2, hp.2.2⟩
  · exact ⟨Ne.symm hx.1, hp.2.1, hx.2.2⟩
  · exact ⟨hp.1, Ne.symm hx.1, Ne.symm hx.2.1⟩

end Face

/-- A chronological history inside one face. S is the set of vertices
inserted so far and A is precisely the set of current face slots. -/
inductive Patch (p : V → Finset V) (f : Face V) : Finset V → Finset (Face V) → Prop
  | seed : Patch p f ∅ {f}
  | step {S A g x} (old : Patch p f S A) (active : g ∈ A)
      (fresh : x ∉ S ∪ f.corners) (older : p x = g.corners) :
      Patch p f (insert x S) (A.erase g ∪ g.children x)

namespace Patch

variable {p : V → Finset V} {f : Face V} {S : Finset V} {A : Finset (Face V)}

theorem faces (h : Patch p f S A) (hf : f.Proper) :
    ∀ g ∈ A, g.Proper ∧ g.corners ⊆ S ∪ f.corners := by
  induction h with
  | seed => simp [hf]
  | @step S A g x old active fresh older ih =>
    intro t ht
    obtain ⟨good, sub⟩ := ih g active
    rcases mem_union.mp ht with a | a
    · obtain ⟨ok, b⟩ := ih _ (mem_of_mem_erase a)
      exact ⟨ok, b.trans (union_subset_union (subset_insert _ _) (Subset.refl _))⟩
    · refine ⟨Face.proper_child a good (fun hx => fresh (sub hx)), ?_⟩
      apply (Face.child a).2.trans
      rw [insert_union]
      exact insert_subset_insert _ sub

theorem outer (h : Patch p f S A) : Disjoint S f.corners := by
  induction h with
  | seed => simp
  | step _ _ fresh _ ih =>
    exact disjoint_insert_left.mpr ⟨fun hx => fresh (mem_union_right _ hx), ih⟩

theorem inside (h : Patch p f S A) (hf : f.Proper) :
    ∀ x ∈ S, (p x).card = 3 ∧ p x ⊆ S ∪ f.corners ∧
      ∀ y ∈ p x, y ∈ S → x ∉ p y := by
  induction h with
  | seed => simp
  | @step S A g x old active fresh older ih =>
    obtain ⟨good, sub⟩ := old.faces hf _ active
    have small : p x ⊆ S ∪ f.corners := older ▸ sub
    have prior : ∀ y ∈ S, x ∉ p y :=
      fun y hy a => fresh ((ih y hy).2.1 a)
    have nx : x ∉ p x := fun hx => fresh (small hx)
    have grow : S ∪ f.corners ⊆ insert x S ∪ f.corners :=
      union_subset_union (subset_insert _ _) (Subset.refl _)
    intro v hnew
    rcases mem_insert.mp hnew with rfl | hv
    · refine ⟨by rw [older, Face.card good], small.trans grow, ?_⟩
      intro y hy h
      rcases mem_insert.mp h with rfl | h
      · exact (nx hy).elim
      · exact prior y h
    · obtain ⟨c, d, b⟩ := ih v hv
      refine ⟨c, d.trans grow, ?_⟩
      intro y hy h
      rcases mem_insert.mp h with rfl | h
      · exact (prior v hv hy).elim
      · exact b y hy h

end Patch

/-- Two sides of a seed triangle. Taking the second history empty gives
the usual bounded-face construction. Both histories may be nonempty. -/
structure Network (V : Type) [DecidableEq V] where
  p : V → Finset V
  f : Face V
  proper : f.Proper
  pa : p f.a = {f.b}
  pb : p f.b = {f.c}
  pc : p f.c = {f.a}
  s : Finset V
  t : Finset V
  frontS : Finset (Face V)
  frontT : Finset (Face V)
  first : Patch p f s frontS
  second : Patch p f t frontT
  apart : Disjoint s t
  cover : ∀ v, v ∈ f.corners ∨ v ∈ s ∨ v ∈ t

end TLMC.P00000001677
