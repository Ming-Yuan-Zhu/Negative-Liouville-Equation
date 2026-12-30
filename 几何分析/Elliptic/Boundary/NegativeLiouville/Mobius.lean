module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import TauCeti.Analysis.Complex.Conformal.Moebius

set_option doc.verso true

/-!
# 圆盘 Möbius 自同构及其伸缩因子

记 $`T_a(z)=(z-a)/(1-\bar a z)`，$`J_a(z)=(1-|a|^2)/|1-\bar a z|^2`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def mob (a z : ℂ) := (z-a)/(1-star a*z)
@[expose] def jac (a z : ℂ) := (1-‖a‖^2)/‖1-star a*z‖^2

variable {a : ℂ} (ha : ‖a‖ < 1)
include ha

/-- **自同构的分母不为零**　若 $`|a|<1` 且 $`z\in X`，则 $`1-\bar a z\ne0`。 -/
theorem mob_den {z : ℂ} (hz : z ∈ X) : 1 - star a * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) ha

/-- **自同构的正则性**　若 $`|a|<1`，则对每个 $`z\in X`，$`T_a` 在 $`z` 附近为 $`C^2`。 -/
theorem mob_reg : ∀ z ∈ X, ContDiffAt ℝ 2 (mob a) z := by
  intro z hz
  have hc : ContDiffAt ℂ 2 (mob a) z := (contDiffAt_id.sub contDiffAt_const).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (mob_den ha hz)
  exact hc.restrict_scalars ℝ

/-- **开盘保持性**　若 $`|a|<1` 且 $`z\in D`，则 $`T_a(z)\in D`。 -/
theorem mob_D {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : mob a z ∈ ball (0 : ℂ) 1 :=
  TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha hz

/-- **边界保持性**　若 $`|a|<1` 且 $`z\in Y`，则 $`T_a(z)\in Y`。 -/
theorem mob_Y {z : ℂ} (hz : z ∈ Y) : mob a z ∈ Y := by
  have hd := mob_den ha (sphere_subset_closedBall hz)
  have hn := mem_sphere_zero_iff_norm.mp hz
  have he : ‖1 - star a * z‖ = ‖z-a‖ := by
    have h : ‖1 - star a * z‖ ^ 2 - ‖z-a‖ ^ 2 = (1-‖a‖^2)*(1-‖z‖^2) := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hn] at h
    nlinarith [norm_nonneg (1-star a*z), norm_nonneg (z-a)]
  rw [mem_sphere_zero_iff_norm, mob, norm_div, ← he, div_self (norm_ne_zero_iff.mpr hd)]

/-- **闭盘保持性**　若 $`|a|<1` 且 $`z\in X`，则 $`T_a(z)\in X`。 -/
theorem mob_X {z : ℂ} (hz : z ∈ X) : mob a z ∈ X := by
  rcases (mem_closedBall.mp hz).lt_or_eq with h | h
  · exact ball_subset_closedBall (mob_D ha (mem_ball.mpr h))
  · exact sphere_subset_closedBall (mob_Y ha (mem_sphere.mpr h))

/-- **自同构的逆**　若 $`|a|<1` 且 $`z\in X`，则 $`T_{-a}(T_a(z))=z`。 -/
theorem mob_inv {z : ℂ} (hz : z ∈ X) : mob (-a) (mob a z) = z := by
  rw [mob, star_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add]
  exact TauCeti.unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
    (mob_den ha hz) (mob_den ha (mem_closedBall_zero_iff.mpr ha.le))

/-- **伸缩因子的正性**　若 $`|a|<1` 且 $`z\in X`，则 $`J_a(z)>0`。 -/
theorem jac_pos {z : ℂ} (hz : z ∈ X) : 0 < jac a z :=
  div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha)
    (sq_pos_of_pos (norm_pos_iff.mpr (mob_den ha hz)))

/-- **伸缩因子的正则性**　若 $`|a|<1`，则 $`J_a` 在闭盘每点附近为 $`C^1`。 -/
theorem jac_reg : Test (jac a) := by
  intro z hz
  exact contDiffAt_const.div
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).norm_sq ℝ)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (mob_den ha hz)))

/-- **自同构的复导数模**　若 $`|a|<1` 且 $`z\in X`，则 $`T_a` 在 $`z` 处复可微，
且 $`|T_a'(z)|=J_a(z)`。 -/
theorem mob_deriv {z : ℂ} (hz : z ∈ X) : ∃ c : ℂ, HasDerivAt (mob a) c z ∧ ‖c‖ = jac a z := by
  refine ⟨_, TauCeti.hasDerivAt_unitDiscMoebiusFormula a z (mob_den ha hz), ?_⟩
  rw [norm_div, norm_pow, TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one ha.le]
  rfl

end GeometricAnalysis.NegativeLiouville
end
