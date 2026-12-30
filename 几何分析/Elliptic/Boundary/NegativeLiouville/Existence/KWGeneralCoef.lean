module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralLimit
import TauCeti.Analysis.Calculus.TangentCone.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 圆盘两种曲率的共形方向导数收敛
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h H : Scalar} {p : ℂ} {G : ℕ → Scalar}

/-- **一般负高斯曲率的带符号矩恒等式**　设 $`u` 是原圆盘弱解，
$`K,H` 在闭盘各点附近为 $`C^1`，$`K\le 0` 于闭盘，$`H=h` 于圆周。
则任意 $`a\in\mathbb C` 满足
$`\int_D DK_z[V_a(z)]e^u\,dA=-2\int_Y DH_z[V_a(z)]e^{u/2}\,ds`。 -/
theorem Solution.kw_general (w : Solution) (hK : Test w.K) (hh : Test H)
    (hn : ∀ z ∈ X, w.K z ≤ 0) (he : EqOn w.h H Y) (a : ℂ) :
    (∫ z, kwDir w.K a z * exp (w.u z) ∂area) =
      -2*(∫ z, kwDir H a z * exp (w.u z / 2) ∂ds) := by
  have hw := w.kazdan_warner (κ := -w.K) (fun z hz ↦ (hK z hz).neg) hh
    (fun z hz ↦ abs_of_nonpos (hn z hz)) he a
  have hneg : (∫ z, fderiv ℝ (-w.K) z (kwField a z) * exp (w.u z) ∂area) =
      -(∫ z, kwDir w.K a z * exp (w.u z) ∂area) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [area_mem] with z hz
    rw [((hK z hz).differentiableAt one_ne_zero).hasFDerivAt.neg.fderiv,← neg_mul]
    rfl
  rw [hneg] at hw
  rw [neg_mul,neg_eq_iff_eq_neg.mp hw]
  rfl

/-- **高斯曲率的共形导数一致收敛**　设解列的两种曲率在闭盘、圆周
$`C^1` 收敛至 $`K<0,h>0`。若每个 $`K_n` 及 $`K` 在闭盘各点附近为
$`C^1`，则任意 $`a\in\mathbb C` 满足 $`DK_n[V_a]\to DK[V_a]` 在闭盘一致。 -/
theorem Converges.kw_K (cv : Converges s K h)
    (hk : ∀ n, Test (s n).K) (hK : Test K) (a : ℂ) :
    TendstoUniformlyOn (fun n ↦ kwDir (s n).K a) (kwDir K a) atTop X := by
  have hc : ContinuousOn (kwField a) X := by unfold kwField; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cv.K1 (ε/(|C|+1)) (by positivity)]
    with n hn z hz
  have he := hn z hz
  have hd := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one z hz
  rw [((hK z hz).differentiableAt one_ne_zero).fderivWithin hd,
    ((hk n z hz).differentiableAt one_ne_zero).fderivWithin hd,dist_eq_norm] at he
  rw [kwDir,kwDir,dist_eq_norm]
  change ‖(fderiv ℝ K z - fderiv ℝ (s n).K z) (kwField a z)‖ < ε
  exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
    ((mul_le_mul_of_nonneg_left (show ‖kwField a z‖ ≤ |C|+1 by
      linarith [hC z hz,le_abs_self C]) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ (by positivity)).mp he))

/-- **边界迹的角导数**　若 $`H` 在闭盘各点附近为 $`C^1` 且
$`h|_Y=H|_Y`，则对 $`z\in Y` 有
$`\frac{d}{d\theta}h(e^{i\theta})|_{\theta=\arg z}=DH_z[iz]`。 -/
theorem kw_trace_deriv (hc : Test H) (he : EqOn h H Y) {z : ℂ} (hz : z ∈ Y) :
    deriv (h ∘ circleMap 0 1) z.arg = kwTang H z := by
  have h₁ : h ∘ circleMap 0 1 = H ∘ circleMap 0 1 :=
    funext fun t ↦ he (circleMap_mem_sphere 0 zero_le_one t)
  have h₂ : circleMap 0 1 z.arg = z := by
    simpa only [mem_sphere_zero_iff_norm.mp hz] using circleMap_zero_norm_arg z
  have hd := hc _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one z.arg))
  have h₃ := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.arg
      (hasDerivAt_circleMap 0 1 z.arg)
  rw [h₁,h₃.deriv,h₂,kwTang]

/-- **测地曲率的共形导数一致收敛**　设解列的两种曲率在闭盘、圆周
$`C^1` 收敛至 $`K<0,h>0`，且 $`h_n|_Y=G_n|_Y,h|_Y=H|_Y`，
其中 $`G_n,H` 在闭盘各点附近为 $`C^1`。则任意 $`a\in\mathbb C` 满足
$`DG_n[V_a]\to DH[V_a]` 在圆周一致。 -/
theorem Converges.kw_h (cv : Converges s K h)
    (hg : ∀ n, Test (G n)) (hH : Test H)
    (hG : ∀ n, EqOn (s n).h (G n) Y) (hh : EqOn h H Y) (a : ℂ) :
    TendstoUniformlyOn (fun n ↦ kwDir (G n) a) (kwDir H a) atTop Y := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp cv.h1 (ε/(2*‖a‖+1)) (by positivity)]
    with n hn z hz
  have he := hn z.arg
  rw [kw_trace_deriv hH hh hz,kw_trace_deriv (hg n) (hG n) hz,Real.dist_eq] at he
  rw [kwDir_boundary _ hz,kwDir_boundary _ hz,Real.dist_eq,← mul_sub,abs_mul,mul_comm]
  have h₁ := Complex.abs_im_le_norm (star a*z)
  rw [norm_mul,norm_star,mem_sphere_zero_iff_norm.mp hz,mul_one] at h₁
  exact (mul_le_mul_of_nonneg_left (show |2*(star a*z).im| ≤ 2*‖a‖+1 by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith) (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp he)

end GeometricAnalysis.NegativeLiouville
end
