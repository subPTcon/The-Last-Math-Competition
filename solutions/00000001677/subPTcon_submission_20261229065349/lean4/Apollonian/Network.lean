import Apollonian.Block
import Mathlib.Combinatorics.SimpleGraph.Path

/-! Recover the simple graph, prove connectivity and transfer the
subtree estimate to every sufficiently large network. -/

namespace TLMC.P00000001677.Network
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] (N : Network V)

theorem seed_info {v : V} (hv : v ∈ N.f.corners) :
    (N.p v).card = 1 ∧ N.p v ⊆ N.f.corners ∧ ∀ u ∈ N.p v, v ∉ N.p u := by
  rcases Face.mem.mp hv with rfl | rfl | rfl
  · simp [N.pa, N.pb, N.proper.2.1, subset_iff]
  · simp [N.pb, N.pc, N.proper.1.symm, subset_iff]
  · simp [N.pc, N.pa, N.proper.2.2.symm, subset_iff]

theorem closed_s : ClosedIn N.p N.s := by
  intro u v hv edge
  rcases N.cover u with a | a | a
  · exact (disjoint_left.mp N.first.outer hv ((N.seed_info a).2.1 edge)).elim
  · exact a
  · rcases mem_union.mp ((N.second.inside N.proper u a).2.1 edge) with z | z
    · exact (disjoint_left.mp N.apart hv z).elim
    · exact (disjoint_left.mp N.first.outer hv z).elim

theorem closed_t : ClosedIn N.p N.t := by
  intro u v hv edge
  rcases N.cover u with a | a | a
  · exact (disjoint_left.mp N.second.outer hv ((N.seed_info a).2.1 edge)).elim
  · rcases mem_union.mp ((N.first.inside N.proper u a).2.1 edge) with z | z
    · exact (disjoint_left.mp N.apart z hv).elim
    · exact (disjoint_left.mp N.second.outer hv z).elim
  · exact a

theorem oriented {x y : V} (e : y ∈ N.p x) : x ∉ N.p y := by
  intro back
  rcases N.cover x with a | a | a
  · exact (N.seed_info a).2.2 y e back
  · exact (N.first.inside N.proper x a).2.2 y e (N.closed_s a back) back
  · exact (N.second.inside N.proper x a).2.2 y e (N.closed_t a back) back

theorem parents_nonempty (x : V) : (N.p x).Nonempty := by
  apply card_pos.mp
  rcases N.cover x with a | a | a
  · rw [(N.seed_info a).1]; decide
  · rw [(N.first.inside N.proper x a).1]; decide
  · rw [(N.second.inside N.proper x a).1]; decide

/-- Forget the orientation of every birth edge and of the initial triangle. -/
def graph : SimpleGraph V where
  Adj x y := y ∈ N.p x ∨ x ∈ N.p y
  symm := fun _ _ h => h.symm
  loopless := fun _ h => N.oriented (or_self_iff.mp h) (or_self_iff.mp h)

instance decAdj : DecidableRel N.graph.Adj :=
  fun x y => inferInstanceAs (Decidable (y ∈ N.p x ∨ x ∈ N.p y))

theorem adj_iff (x y : V) : N.graph.Adj x y ↔ y ∈ N.p x ∨ x ∈ N.p y := Iff.rfl

theorem adj_of_mem {x y : V} (h : y ∈ N.p x) : N.graph.Adj x y := Or.inl h

private theorem seed_reach {x : V} (h : x ∈ N.f.corners) : N.graph.Reachable x N.f.a := by
  rcases Face.mem.mp h with rfl | rfl | rfl
  · exact .rfl
  · exact (N.adj_of_mem (by rw [N.pa]; simp)).symm.reachable
  · exact (N.adj_of_mem (by rw [N.pc]; simp)).reachable

private theorem patch_reach {S : Finset V} {A : Finset (Face V)} (h : Patch N.p N.f S A) :
    ∀ x ∈ S, N.graph.Reachable x N.f.a := by
  induction h with
  | seed => simp
  | @step S A g x old active _ older ih =>
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · have e : g.a ∈ N.p v := by rw [older]; simp
      apply (N.adj_of_mem e).reachable.trans
      rcases mem_union.mp ((old.faces N.proper g active).2 (show g.a ∈ g.corners by simp))
        with a | a
      · exact ih g.a a
      · exact N.seed_reach a
    · exact ih v h

theorem connected : N.graph.Connected := by
  have reach (x : V) : N.graph.Reachable x N.f.a := by
    rcases N.cover x with a | a | a
    · exact N.seed_reach a
    · exact N.patch_reach N.first x a
    · exact N.patch_reach N.second x a
  letI : Nonempty V := ⟨N.f.a⟩
  exact ⟨fun x y => (reach x).trans (reach y).symm⟩

variable [Fintype V]

theorem order : Fintype.card V = 3 + (N.s.card + N.t.card) := by
  have all : (univ : Finset V) = N.f.corners ∪ (N.s ∪ N.t) := by
    ext v
    simpa only [mem_univ, true_iff, mem_union] using N.cover v
  have sep : Disjoint N.f.corners (N.s ∪ N.t) :=
    disjoint_union_right.mpr ⟨N.first.outer.symm, N.second.outer.symm⟩
  rw [← card_univ, all, card_union_of_disjoint sep, card_union_of_disjoint N.apart,
      Face.card N.proper]

theorem block {k : ℕ} (hk : 0 < k) (hn : 2*k+3 ≤ Fintype.card V) :
    ∃ S, Block N.p S k := by
  rw [N.order] at hn
  by_cases h : k ≤ N.s.card
  · obtain ⟨_, tree, _⟩ := N.first.tree
    exact tree.select_block hk h N.first.outer N.closed_s
      (fun v hv => (N.first.inside N.proper v hv).1)
  · obtain ⟨_, tree, _⟩ := N.second.tree
    exact tree.select_block hk (by omega) N.second.outer N.closed_t
      (fun v hv => (N.second.inside N.proper v hv).1)

end TLMC.P00000001677.Network
