import Apollonian.Network
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Edge counts, using the orientation to older neighbors for bookkeeping.
The graph used for the Laplacian is the undirected simple graph. -/

namespace TLMC.P00000001677
open Finset SimpleGraph
variable {V : Type} [DecidableEq V]

def arcs (p : V → Finset V) (S T : Finset V) : ℕ :=
  ∑ v ∈ S, (p v ∩ T).card

private theorem arcs_as_sum (p : V → Finset V) (S T : Finset V) :
    arcs p S T = ∑ v ∈ S, ∑ u ∈ T, if u ∈ p v then 1 else 0 := by
  apply sum_congr rfl
  intro v _
  rw [sum_boole]
  have h : p v ∩ T = T.filter (· ∈ p v) := by ext; simp [and_comm]
  simp [h]

theorem arcs_closed {p : V → Finset V} {S : Finset V} [Fintype V]
    (hc : ClosedIn p S) : arcs p univ S = arcs p S S := by
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  have empty : p v ∩ S = ∅ := by
    ext u
    constructor
    · intro hu
      exact (hv (hc (mem_inter.mp hu).2 (mem_inter.mp hu).1)).elim
    · simp
  simp [empty]

theorem arcs_bounds {p : V → Finset V} {S : Finset V} {k : ℕ} (h : Block p S k) :
    S.card ≤ arcs p S S + 1 ∧ arcs p S S ≤ 3 * S.card := by
  obtain ⟨r, hr, link⟩ := h.linked
  constructor
  · have lower : (S.erase r).card ≤ arcs p S S := by
      calc
        _ = ∑ _v ∈ S.erase r, 1 := by simp
        _ ≤ ∑ v ∈ S.erase r, (p v ∩ S).card := by
          apply sum_le_sum
          intro v hv
          exact card_pos.mpr (link v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; exact Nat.zero_le _)
    have := card_erase_add_one hr
    omega
  · calc
      _ ≤ ∑ _v ∈ S, 3 := by
        apply sum_le_sum
        intro v hv
        exact (card_le_card inter_subset_left).trans_eq (h.three v hv)
      _ = _ := by simp [Nat.mul_comm]

variable [Fintype V]

def vol (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, G.degree v

/-- The number of ordered adjacencies. In particular inc G S S counts
an internal edge twice. -/
def inc (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  arcs (fun v => G.neighborFinset v) S T

theorem inc_as_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    inc G S T = ∑ v ∈ S, ∑ u ∈ T, if G.Adj v u then 1 else 0 := by
  simp only [inc, arcs_as_sum, mem_neighborFinset]

theorem vol_eq_inc (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    vol G S = inc G S univ := by simp [inc, arcs, vol]

namespace Network
variable (N : Network V)

theorem degree_pos (v : V) : 0 < N.graph.degree v := by
  obtain ⟨u, hu⟩ := N.parents_nonempty v
  exact (N.graph.degree_pos_iff_exists_adj v).mpr ⟨u, N.adj_of_mem hu⟩

theorem count (S T : Finset V) :
    inc N.graph S T = arcs N.p S T + arcs N.p T S := by
  rw [inc_as_sum, arcs_as_sum, arcs_as_sum N.p T S,
    sum_comm (s := T) (t := S), ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [N.adj_iff]
  by_cases h : u ∈ N.p v
  · simp [h, N.oriented h]
  · simp [h]

theorem total : vol N.graph univ + 12 = 6 * Fintype.card V := by
  have cover : (univ : Finset V) = N.f.corners ∪ (N.s ∪ N.t) :=
    by ext v; simpa only [mem_univ, true_iff, mem_union] using N.cover v
  have sep : Disjoint N.f.corners (N.s ∪ N.t) :=
    disjoint_union_right.mpr ⟨N.first.outer.symm, N.second.outer.symm⟩
  have out : arcs N.p univ univ = 3 + 3*N.s.card + 3*N.t.card := by
    simp only [arcs, inter_univ]
    rw [cover, sum_union sep, sum_union N.apart,
        sum_congr (s₂ := N.f.corners) rfl (fun v hv => (N.seed_info hv).1),
        sum_congr (s₂ := N.s) rfl (fun v hv => (N.first.inside N.proper v hv).1),
        sum_congr (s₂ := N.t) rfl (fun v hv => (N.second.inside N.proper v hv).1)]
    simp only [sum_const, smul_eq_mul, mul_one, Face.card N.proper]
    omega
  rw [vol_eq_inc, N.count, out, N.order]
  omega

theorem block_counts {S : Finset V} {k : ℕ} (h : Block N.p S k) :
    4*k ≤ vol N.graph S + 1 ∧ vol N.graph S ≤ 18*k ∧
    vol N.graph S ≤ 2 * inc N.graph S S + 3 := by
  have out : arcs N.p S univ = 3 * S.card := by
    simp only [arcs, inter_univ]
    rw [sum_congr (s₂ := S) rfl h.three]
    simp [Nat.mul_comm]
  rw [vol_eq_inc, N.count, out, arcs_closed h.closed, N.count]
  obtain ⟨lo, hi⟩ := arcs_bounds h
  have := h.low
  have := h.high
  omega

end Network
end TLMC.P00000001677
