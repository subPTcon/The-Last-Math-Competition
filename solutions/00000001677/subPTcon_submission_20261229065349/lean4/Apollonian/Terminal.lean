import Apollonian.Ratio
import Apollonian.Estimate

/-! Relate the marked regions to the actual normalized Laplacian.
A marked region need not have received any insertion. -/

noncomputable section
namespace TLMC.P00000001677
open Finset SimpleGraph
variable {V : Type} [DecidableEq V]

/-- Total on arbitrary parent tables, so that finite expectations do
not need proof arguments. It agrees with Network.graph at completion. -/
def rawGraph (p : V → Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (y ∈ p x ∨ x ∈ p y)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := fun _ h => h.1 rfl

instance rawDec (p : V → Finset V) : DecidableRel (rawGraph p).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (y ∈ p x ∨ x ∈ p y)))

theorem Network.raw_eq (N : Network V) : rawGraph N.p = N.graph := by
  ext x y
  exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

variable [Fintype V]

def payoff (D : Stage V) : ℝ := gap (rawGraph D.p)

private theorem same_gap {G H : SimpleGraph V} [a : DecidableRel G.Adj]
    [b : DecidableRel H.Adj] (h : G = H) : gap G = gap H := by
  subst H
  cases Subsingleton.elim a b
  rfl

theorem Valid.payoff_eq {s : Seed V} {D : Stage V} (h : Valid s D)
    (done : ∀ v, v ∈ D.all.inn ∪ s.f.corners) :
    payoff D = gap (h.finish done).graph := same_gap (h.finish done).raw_eq

private theorem cut_ratio {s i w B m : ℝ}
    (hm : 0 < m) (hb : 0 ≤ B) (size : m ≤ s) (small : 2 * s ≤ w) (cut : s ≤ i+B) :
    (s-i)*w / (s*(w-s)) ≤ 2 * (B/m) := by
  have hs := hm.trans_le size
  have hw : 0 < w := by linarith
  have hws : 0 < w-s := by linarith
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (mul_pos hs hws) hm).mpr
  calc
    _ ≤ B*w*m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hw.le) hm.le
    _ ≤ B*(2*(w-s))*m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hb) hm.le
    _ ≤ B*(2*(w-s))*s := mul_le_mul_of_nonneg_left size (by positivity)
    _ = _ := by ring

theorem Network.region_bound (N : Network V) {A : Cell V} {b : Face V}
    (patch : Patch N.p b A.inn A.front) (proper : b.Proper) (closed : ClosedIn N.p A.inn)
    (small : 2 * vol N.graph A.inn ≤ vol N.graph univ) :
    gap N.graph ≤ 2 * ratio b A := by
  obtain ⟨m, B⟩ := patch.face_counts proper
  by_cases empty : A.inn.card = 0
  · apply N.gap_spec.2.trans
    have hb : 3 ≤ (charge b.corners A.front : ℝ) := by
      exact_mod_cast (show 3 ≤ charge b.corners A.front by omega)
    simp only [ratio, show A.front.card = 1 by omega, Nat.cast_one, div_one]
    linarith
  have out : arcs N.p A.inn univ = 3 * A.inn.card := by
    simp only [arcs, inter_univ]
    rw [sum_congr (s₂ := A.inn) rfl (fun v hv => (patch.inside proper v hv).1)]
    simp [Nat.mul_comm]
  have volume : vol N.graph A.inn = 3 * A.inn.card + arcs N.p A.inn A.inn := by
    rw [vol_eq_inc, N.count, out, arcs_closed closed]
  have cut : vol N.graph A.inn ≤ inc N.graph A.inn A.inn + charge b.corners A.front := by
    rw [N.count]
    have := patch.split_arcs proper
    omega
  have bound := (cut_bound N.graph N.connected N.degree_pos A.inn (by omega) (by omega)).2
  exact bound.trans (cut_ratio
    (by exact_mod_cast (show 0 < A.front.card by omega)) (by positivity)
    (by exact_mod_cast (show A.front.card ≤ vol N.graph A.inn by omega))
    (by exact_mod_cast small) (by exact_mod_cast cut))

theorem Valid.terminal {s : Seed V} {D : Stage V} (h : Valid s D)
    (done : ∀ v, v ∈ D.all.inn ∪ s.f.corners) :
    0 ≤ payoff D ∧ payoff D ≤ 2 * potential s D := by
  let N := h.finish done
  rw [h.payoff_eq done]
  refine ⟨N.gap_pos.le, ?_⟩
  have disj : vol N.graph D.red.inn + vol N.graph D.blue.inn ≤ vol N.graph univ := by
    unfold vol
    rw [← sum_union h.apart]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  by_cases small : 2 * vol N.graph D.red.inn ≤ vol N.graph univ
  · have bound := N.region_bound h.red.patch h.red.proper
      (fun {u v} hv e => h.red.sealed u (done u) v hv e) small
    exact bound.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (ratio_nonneg _ _)) (by norm_num))
  · have bound := N.region_bound h.blue.patch h.blue.proper
      (fun {u v} hv e => h.blue.sealed u (done u) v hv e) (by omega)
    exact bound.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (ratio_nonneg _ _)) (by norm_num))

end TLMC.P00000001677
