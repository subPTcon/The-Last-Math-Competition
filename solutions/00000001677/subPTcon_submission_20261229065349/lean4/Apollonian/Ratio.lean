import Apollonian.Stage
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
For a marked region the potential is the average number of original
corners on an active face of the region. We sum over all available
choices in the entire graph, including those outside the region.
-/

noncomputable section
namespace TLMC.P00000001677
open Finset
variable {V : Type} [DecidableEq V]

def ratio (b : Face V) (A : Cell V) : ℝ :=
  (charge b.corners A.front : ℝ) / (A.front.card : ℝ)

theorem ratio_nonneg (b : Face V) (A : Cell V) : 0 ≤ ratio b A := by
  unfold ratio
  positivity

def potential (s : Seed V) (D : Stage V) : ℝ :=
  ratio s.a D.red + ratio s.b D.blue

theorem potential_nonneg (s : Seed V) (D : Stage V) : 0 ≤ potential s D :=
  add_nonneg (ratio_nonneg _ _) (ratio_nonneg _ _)

theorem potential_initial (s : Seed V) : potential s s.initial = 6 := by
  norm_num [potential, Seed.initial, Cell.start, ratio, charge]

namespace Watch
variable {p : V → Finset V} {f b : Face V} {D A : Cell V} {x : V}

private theorem step_ratio (h : Watch p f D b A) (hx : x ∉ D.inn ∪ f.corners) (g : Face V) :
    ratio b (A.follow g x) = ratio b A +
      if g ∈ A.front then ((g.load b.corners : ℝ) - 2 * ratio b A) / (A.front.card + 2 : ℝ)
      else 0 := by
  by_cases hg : g ∈ A.front
  · have fresh := h.fresh hx
    have absent := h.patch.absent h.proper fresh
    have pos : 0 < (A.front.card : ℝ) := by
      exact_mod_cast (card_pos.mpr (show A.front.Nonempty from ⟨g, hg⟩))
    have outside : x ∉ b.corners := fun a => fresh (mem_union_right _ a)
    simp only [Cell.follow, if_pos hg, Cell.split, ratio,
      Face.new_charge hg absent outside, Face.new_card hg absent, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  · simp [Cell.follow, hg]

/-- The sum over all global choices is (F - m / (m+2)) times the
current ratio, where m is the local and F the global face count. -/
theorem sum_ratio (h : Watch p f D b A) (hx : x ∉ D.inn ∪ f.corners) :
    (∑ g ∈ D.front, ratio b (A.follow g x)) =
      ((D.front.card : ℝ) - (A.front.card : ℝ) / (A.front.card + 2)) * ratio b A := by
  have card := (h.patch.face_counts h.proper).1
  have m : 0 < (A.front.card : ℝ) := by exact_mod_cast (show 0 < A.front.card by omega)
  have total : (∑ g ∈ A.front, (g.load b.corners : ℝ)) =
      (A.front.card : ℝ) * ratio b A := by
    rw [ratio, mul_div_cancel₀ _ m.ne']
    simp [charge]
  have active : D.front.filter (· ∈ A.front) = A.front := by
    ext g
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun a => h.front a
  simp_rw [h.step_ratio hx]
  rw [sum_add_distrib, ← sum_filter, active, ← sum_div, sum_sub_distrib, total,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem contraction (h : Watch p f D b A) (hx : x ∉ D.inn ∪ f.corners) :
    (∑ g ∈ D.front, ratio b (A.follow g x)) ≤
      ((D.front.card : ℝ) - 1/3) * ratio b A := by
  have card := (h.patch.face_counts h.proper).1
  have m : 1 ≤ (A.front.card : ℝ) := by exact_mod_cast (show 1 ≤ A.front.card by omega)
  rw [h.sum_ratio hx]
  apply mul_le_mul_of_nonneg_right _ (ratio_nonneg _ _)
  apply sub_le_sub_left
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

end Watch

theorem Valid.contract {s : Seed V} {D : Stage V} (h : Valid s D) {x : V}
    (hx : x ∉ D.all.inn ∪ s.f.corners) :
    (∑ g ∈ D.all.front, potential s (D.next x g)) ≤
      ((D.all.front.card : ℝ) - 1/3) * potential s D := by
  simp only [potential, Stage.next, sum_add_distrib, mul_add]
  exact add_le_add (h.red.contraction hx) (h.blue.contraction hx)

end TLMC.P00000001677
