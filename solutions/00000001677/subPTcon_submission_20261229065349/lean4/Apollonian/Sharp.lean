import Apollonian.Fan
import Apollonian.Hubs
import Apollonian.Limit

/-! The universal asymptotic upper bound is sharp. The selection rule
here is deterministic, in contrast to the uniform law in Uniform. -/

noncomputable section
namespace TLMC.P00000001677.Fan
open Finset Filter Topology

theorem lower (n : ℕ) : 1/2 ≤ gap (net n).graph := by
  have ne : a n ≠ b n := by simp [a, b, Fin.ext_iff]
  apply (net n).hub_bound ne (hubs n).1 (hubs n).2
  intro v va vb
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc
    _ ≤ _ := card_le_card (rim v va vb)
    _ ≤ _ := by
      have t := card_insert_le (a n) ({b n, prev v, after v} : Finset _)
      have u := card_insert_le (b n) ({prev v, after v} : Finset _)
      have w := card_insert_le (prev v) ({after v} : Finset _)
      rw [card_singleton] at w
      omega

theorem sharp : Tendsto (fun n => gap (net n).graph) atTop (𝓝 (1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply (uniform_bound he).mono
  intro n h
  have ord : n ≤ Fintype.card (Vertex n) := by simp [Vertex]
  have bound := h _ (possible_gap (net n) ord)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lower n))]
  linarith

end TLMC.P00000001677.Fan
