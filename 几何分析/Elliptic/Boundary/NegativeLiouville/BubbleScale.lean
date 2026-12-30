module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Bubble
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem

set_option doc.verso true

/-!
# 负曲率标准泡的二次增长界
-/

public noncomputable section
open Real Metric
namespace GeometricAnalysis.NegativeLiouville

/-- **边界点处的半平面坐标**　设 $`y,x\in\mathbb C,\ell\in\mathbb R`，
取 $`Z_{y,\ell}(x)=i(1-\overline y x)/\ell`。 -/
@[expose] def halfCoord (y : ℂ) (l : ℝ) (x : ℂ) := Complex.I * (1 - star y*x) / (l : ℂ)

/-- **半平面坐标的虚部与模长**　若 $`y\in\partial D,\ell>0,x\in\overline D`，则
$`\operatorname{Im} Z_{y,\ell}(x)\ge0` 且 $`|Z_{y,\ell}(x)|=|x-y|/\ell`。 -/
theorem halfCoord_spec {y x : ℂ} {l : ℝ} (hy : y ∈ Y) (hl : 0 < l) (hx : x ∈ X) :
    0 ≤ (halfCoord y l x).im ∧ ‖halfCoord y l x‖ = dist x y / l := by
  have hy' := mem_sphere_zero_iff_norm.mp hy
  constructor
  · have hre : (star y * x).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_star, hy', one_mul]
      exact mem_closedBall_zero_iff.mp hx
    rw [halfCoord, Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.sub_re, Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr hre) hl.le
  · have he : star y * y = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hy']
      simp
    have hsub : 1 - star y * x = star y * (y - x) := by rw [mul_sub, he]
    rw [halfCoord, norm_div, norm_mul, Complex.norm_I, one_mul, hsub, norm_mul, norm_star,
      hy', one_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, dist_eq_norm, norm_sub_rev]

namespace HalfBubble

/-- **标准泡分母与二次权的双侧比较**　对任意由
$`\kappa,\lambda>0,\ h/\sqrt\kappa>1,\ \xi\in\mathbb R` 决定的负曲率标准泡，
令 $`Q(z)=|z-\xi+i\lambda h/\sqrt\kappa|^2-\lambda^2`。
存在 $`A,B>0`，使所有 $`\operatorname{Im}z\ge0` 均满足
$`Q(z)\le A(1+|z|^2)` 和 $`1+|z|^2\le BQ(z)`。 -/
theorem den_bounds (w : HalfBubble) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, 0 ≤ z.im →
      w.den z ≤ A * (1 + ‖z‖ ^ 2) ∧ 1 + ‖z‖ ^ 2 ≤ B * w.den z := by
  have hq := w.q_pos (y := 0) le_rfl
  have hb := w.hl.trans w.height.2
  let A := 2 + 2*w.ξ^2 + 2*w.b^2
  let D := (1 + 2*w.ξ^2) / w.q 0
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A,2+D,by unfold A; positivity,by positivity,?_⟩
  intro z hz
  have h₀ : w.q 0 ≤ w.den z := by
    rw [den_eq, q, q]
    linarith only [sq_nonneg (z.re - w.ξ), sq_nonneg z.im, mul_nonneg hb.le hz]
  have h₁ : 1 + 2*w.ξ^2 ≤ D * w.den z := by
    have h := mul_le_mul_of_nonneg_left h₀ hD.le
    rwa [show D * w.q 0 = 1 + 2*w.ξ^2 from div_mul_cancel₀ _ hq.ne'] at h
  constructor
  · have hA : 2 ≤ A := by unfold A; linarith [sq_nonneg w.ξ,sq_nonneg w.b]
    rw [mul_add, mul_one]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (sq_nonneg _)))
    rw [den_eq, q, Complex.sq_norm, Complex.normSq_apply]
    unfold A
    linarith only [sq_nonneg (z.re + w.ξ),sq_nonneg (z.im - w.b),sq_nonneg w.l]
  · rw [add_mul]
    refine le_trans ?_ (add_le_add le_rfl h₁)
    rw [den_eq, q, Complex.sq_norm, Complex.normSq_apply]
    unfold q at hq
    linarith only [sq_nonneg (z.re - 2*w.ξ),sq_nonneg z.im,mul_nonneg hb.le hz,hq]

/-- **边界重标度下标准泡的统一对数估计**　对任意由
$`\kappa,\lambda>0,\ h/\sqrt\kappa>1,\ \xi\in\mathbb R` 决定的负曲率标准泡
$`u`，存在 $`C>0`，使得对所有 $`y\in\partial D,\ell>0,x\in\overline D`，
$`\left|u\left(i(1-\overline y x)/\ell\right)+2\log(1+(|x-y|/\ell)^2)\right|\le C`。 -/
theorem scale_bound (w : HalfBubble) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℂ) (l : ℝ) (x : ℂ), y ∈ Y → 0 < l → x ∈ X →
      |w.u (halfCoord y l x) + 2 * log (1 + (dist x y / l)^2)| ≤ C := by
  obtain ⟨A,B,hA,hB,hcomp⟩ := w.den_bounds
  let a := log (2 * w.l / √w.κ)
  let L := 2 * (a - log A)
  let U := 2 * (a + log B)
  refine ⟨1 + |L| + |U|, by positivity, ?_⟩
  intro y l x hy hl hx
  obtain ⟨hz,hnorm⟩ := halfCoord_spec hy hl hx
  let z := halfCoord y l x
  have hQ := w.den_pos hz
  have hN : 0 < 1 + ‖z‖ ^ 2 := by positivity
  obtain ⟨hq,hn⟩ := hcomp z hz
  have h₁ := log_le_log hQ hq
  have h₂ := log_le_log hN hn
  rw [log_mul hA.ne' hN.ne'] at h₁
  rw [log_mul hB.ne' hQ.ne'] at h₂
  rw [← hnorm, u, abs_le]
  change -(1 + |L| + |U|) ≤ 2 * (a - log (w.den z)) + 2 * log (1 + ‖z‖ ^ 2) ∧
    2 * (a - log (w.den z)) + 2 * log (1 + ‖z‖ ^ 2) ≤ 1 + |L| + |U|
  constructor
  · refine le_trans (b := L) ?_ ?_
    · linarith only [neg_le_abs L,abs_nonneg U]
    · unfold L
      linarith only [h₁]
  · refine le_trans (b := U) ?_ ?_
    · unfold U
      linarith only [h₂]
    · linarith only [le_abs_self U,abs_nonneg L]

end HalfBubble
end GeometricAnalysis.NegativeLiouville
end
