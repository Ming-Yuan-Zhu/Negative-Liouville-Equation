module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

set_option doc.verso true

/-!
# 圆盘 Möbius 伸缩因子的边界通量

记 $`J_a(z)=(1-|a|^2)/|1-\bar a z|^2`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian
open GeometricAnalysis.DiskTools.Neumann
open GeometricAnalysis.DiskGeometry.PID
namespace GeometricAnalysis.NegativeLiouville

variable {a : ℂ} (ha : ‖a‖ < 1)
include ha

/-- **伸缩因子对数的局部表示**

若 $`|a|<1` 且 $`z\in X`，则在 $`z` 的某邻域中
$`2\log J_a(w)=2(\log(1-|a|^2)-\log |1-\bar a w|^2)`。 -/
theorem jac_log_local {z : ℂ} (hz : z ∈ X) :
    (fun w ↦ 2 * log (jac a w)) =ᶠ[𝓝 z]
      fun w ↦ 2 * (log (1-‖a‖^2) - log (‖1 - star a * w‖^2)) := by
  have hc : Continuous (fun w : ℂ ↦ 1 - star a * w) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (mob_den ha hz)] with w hw
  rw [jac, Real.log_div (by nlinarith [norm_nonneg a]) (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))]

/-- **伸缩因子对数的调和性**

若 $`|a|<1`，则对每个 $`z\in X`，$`2\log J_a` 在 $`z` 附近调和。 -/
theorem jac_log_harmonic {z : ℂ} (hz : z ∈ X) :
    HarmonicAt (fun w ↦ 2 * log (jac a w)) z := by
  have hc : AnalyticAt ℂ (fun w : ℂ ↦ 1 - star a * w) z := by fun_prop
  have hh := (hc.harmonicAt_log_norm (mob_den ha hz)).const_smul (c := (2:ℝ))
  rw [harmonicAt_congr_nhds (jac_log_local ha hz)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  exact ((harmonicAt_const (log (1-‖a‖^2))).sub hh).const_smul (c := (2:ℝ))

/-- **伸缩因子对数的法向导数**

若 $`|a|<1` 且 $`z\in Y`，则
$`\nabla(2\log J_a)(z)\cdot z=2(J_a(z)-1)`。 -/
theorem jac_log_normal {z : ℂ} (hz : z ∈ Y) :
    inner ℝ (∇ (fun w ↦ 2 * log (jac a w)) z) z = 2 * (jac a z - 1) := by
  have hX : z ∈ X := sphere_subset_closedBall hz
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (mob_den ha hX))
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (star a)).const_sub 1
  have hf := ((hd.norm_sq.log hn).const_sub (log (1-‖a‖^2))).const_mul 2
  simp only [id_eq] at hf
  rw [inner_gradient_left, (jac_log_local ha hX).fderiv_eq, hf.fderiv]
  change 2 * -((‖1-star a*z‖^2)⁻¹ * ((2 : ℕ) • inner ℝ (1-star a*z) (-(star a*z)))) = _
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  have hq : ‖star a*z‖ = ‖a‖ := by rw [norm_mul, norm_star, mem_sphere_zero_iff_norm.mp hz, mul_one]
  rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hq, jac]
  have he := mul_inv_cancel₀ hn
  rw [div_eq_mul_inv]
  rw [norm_sub_sq_real, hq, norm_one] at he ⊢
  linarith only [he]

/-- **伸缩因子对数的弱边界通量恒等式**

若 $`|a|<1`，则对每个圆盘测试函数 $`\varphi`，
$`\int_D\nabla(2\log J_a)\cdot\nabla\varphi\,dA=2\int_Y(J_a-1)\varphi\,ds`。 -/
theorem jac_log_weak (φ : Scalar) (hφ : Test φ) :
    (∫ z, inner ℝ (∇ (fun w ↦ 2 * log (jac a w)) z) (∇ φ z) ∂area) =
      2 * (∫ z, (jac a z - 1) * φ z ∂ds) := by
  let f (w : ℂ) := 2 * log (jac a w)
  have hc (z : ℂ) (hz : z ∈ X) : ContDiffAt ℝ 1 (∇ f) z :=
    (jac_log_harmonic ha hz).1.gradient_right (by decide)
  have hdiv (z : ℂ) (hz : z ∈ X) : areaDiv (∇ f) z = 0 := by
    have h : Δ f z = 0 := (jac_log_harmonic ha hz).2.self_of_nhds
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI] at h
    simpa [Fin.sum_univ_two, Complex.inner, areaDiv] using h
  have h := flux_general (fun z ↦ φ z • ∇ f z) (fun z hz ↦ (hφ z hz).smul (hc z hz))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [area_mem] with z hz
    change inner ℝ (∇ f z) (∇ φ z) = areaDiv (fun w ↦ φ w • ∇ f w) z
    rw [areaDiv_smul ((hφ z hz).differentiableAt one_ne_zero)
      ((hc z hz).differentiableAt one_ne_zero), hdiv z hz, mul_zero, zero_add,
      real_inner_comm, inner_gradient_left]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ds_mem] with z hz
    unfold f
    rw [real_inner_smul_left, jac_log_normal ha hz]
    ring

end GeometricAnalysis.NegativeLiouville
end
