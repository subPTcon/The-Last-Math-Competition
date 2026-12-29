import Apollonian.Schedule
import Apollonian.Terminal
import Apollonian.Decay

/-! Exact expectation for a finite random Apollonian network, by
backward induction. At each step the denominator is the number of
active faces of the whole graph at that step. -/

noncomputable section
namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

def avg (pay : Stage V → ℝ) (xs : List V) : Stage V → ℝ :=
  xs.foldr (fun x cont D =>
    (∑ g ∈ D.all.front, cont (D.next x g)) / D.all.front.card) pay

theorem avg_nil (pay : Stage V → ℝ) (D : Stage V) : avg pay [] D = pay D := rfl

theorem avg_cons (pay : Stage V → ℝ) (x : V) (xs : List V) (D : Stage V) :
    avg pay (x :: xs) D =
      (∑ g ∈ D.all.front, avg pay xs (D.next x g)) / D.all.front.card := rfl

namespace Schedule
variable {s : Seed V} {D : Stage V} {xs : List V} {j : ℕ}

theorem mass_one (h : Schedule s D xs j) : avg (fun _ => 1) xs D = 1 := by
  induction xs generalizing D j with
  | nil => rfl
  | cons x xs ih =>
    have pos : 0 < (D.all.front.card : ℝ) := by exact_mod_cast h.positive
    rw [avg_cons, sum_congr rfl (fun _ hg => ih (h.next hg))]
    simp [pos.ne']

theorem lower_sum (h : Schedule s D xs j) {a b : Stage V → ℝ}
    (large : ∀ E, 1 ≤ a E + b E) : 1 ≤ avg a xs D + avg b xs D := by
  induction xs generalizing D j with
  | nil => exact large D
  | cons x xs ih =>
    have pos : 0 < (D.all.front.card : ℝ) := by exact_mod_cast h.positive
    rw [avg_cons, avg_cons, ← add_div, le_div_iff₀ pos, one_mul, ← sum_add_distrib]
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := D.all.front) (fun g hg => ih (h.next hg))

private theorem recurrence (h : Schedule s D xs j) :
    (D.all.front.card : ℝ) * decay (j+1) = ((D.all.front.card : ℝ)-1/3) * decay j := by
  have f : (D.all.front.card : ℝ) = 2*j+3 := by exact_mod_cast h.faces
  rw [decay_succ, factor, f]
  have pos : 0 < 2*(j : ℝ)+3 := by positivity
  field_simp
  ring

theorem step_bound {x : V} (h : Schedule s D (x :: xs) j) {K : ℝ} (kp : 0 ≤ K)
    (f : Face V → ℝ)
    (step : ∀ g ∈ D.all.front, f g * decay (j+1) ≤ K * potential s (D.next x g)) :
    ((∑ g ∈ D.all.front, f g) / D.all.front.card) * decay j ≤ K * potential s D := by
  have fp : 0 < (D.all.front.card : ℝ) := by exact_mod_cast h.positive
  have hx := h.fresh x (List.mem_cons_self ..)
  have sums : (∑ g ∈ D.all.front, f g) * decay (j+1) ≤
      K * (((D.all.front.card : ℝ)-1/3) * potential s D) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h.valid.contract hx) kp)
    rw [sum_mul, mul_sum]
    exact sum_le_sum step
  rw [div_mul_eq_mul_div, div_le_iff₀ fp]
  apply le_of_mul_le_mul_right _ (decay_pos (j+1))
  rw [mul_right_comm _ (decay j) (decay (j+1))]
  apply le_trans (mul_le_mul_of_nonneg_right sums (decay_pos j).le)
  rw [mul_assoc _ (D.all.front.card : ℝ), h.recurrence]
  exact le_of_eq (by ring)

/-- The same estimate applies to the gap and to tail indicators. -/
theorem average (h : Schedule s D xs j) (pay : Stage V → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (final : ∀ E : Stage V, Valid s E → (∀ v, v ∈ E.all.inn ∪ s.f.corners) →
      0 ≤ pay E ∧ pay E ≤ C * potential s E) :
    0 ≤ avg pay xs D ∧ avg pay xs D * decay j ≤ C * decay (j+xs.length) * potential s D := by
  induction xs generalizing D j with
  | nil =>
    obtain ⟨pos, hi⟩ := final D h.valid h.done
    refine ⟨pos, ?_⟩
    rw [avg_nil, List.length_nil, Nat.add_zero, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right hi (decay_pos j).le
  | cons x xs ih =>
    rw [avg_cons, List.length_cons, show j+(xs.length+1) = j+1+xs.length by omega]
    exact ⟨div_nonneg (sum_nonneg fun _ hg => (ih (h.next hg)).1) (by positivity),
      h.step_bound (mul_nonneg hc (decay_pos _).le) _ (fun _ hg => (ih (h.next hg)).2)⟩

theorem start (h : Schedule s s.initial xs 0) (pay : Stage V → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (final : ∀ E : Stage V, Valid s E → (∀ v, v ∈ E.all.inn ∪ s.f.corners) →
      0 ≤ pay E ∧ pay E ≤ C * potential s E) :
    0 ≤ avg pay xs s.initial ∧ avg pay xs s.initial ≤ 6 * C * decay xs.length := by
  obtain ⟨lo, hi⟩ := h.average pay hc final
  rw [decay_initial, mul_one, Nat.zero_add, potential_initial] at hi
  exact ⟨lo, hi.trans_eq (by ring)⟩

end Schedule
end TLMC.P00000001677
