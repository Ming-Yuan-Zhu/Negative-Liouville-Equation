module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 闭盘通量公式与峰值迭代
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open Complex GeometricAnalysis.DiskGeometry.PID

/-- **闭盘向量场的通量公式**　对每个在 $`X` 各点附近为 $`C^1` 的
$`V:\mathbb C\to\mathbb C`，$`\int_Y\langle V,x\rangle\,ds=\int_D\operatorname{div}V`。 -/
theorem flux_general (V : ℂ → ℂ) (hV : ∀ x ∈ X, ContDiffAt ℝ 1 V x) :
    (∫ x, inner ℝ (V x) x ∂ds) =
      ∫ x, (fderiv ℝ V x 1).re + (fderiv ℝ V x I).im ∂area := by
  let L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  let W (x : ℂ) := L ((innerSL ℝ (V x)).comp (ContinuousLinearMap.mul ℝ ℂ (-I)))
  have hc (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) : ContDiffAt ℝ 1 W x := by
    have hi : ContDiffAt ℝ 1 (fun y => innerSL ℝ (V y)) x :=
      (innerSL ℝ (E := ℂ)).contDiff.contDiffAt.comp x
        (hV x hx)
    exact L.contDiff.contDiffAt.comp x (hi.clm_comp contDiffAt_const)
  have h := TauCeti.integral_extDeriv_closedBall zero_le_one hc
  have he (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) : extDeriv W x ![1,I] = areaDiv V x := by
    have hd := (hc x hx).differentiableAt one_ne_zero
    rw [TauCeti.extDeriv_apply_pair, ← fderiv_continuousAlternatingMap_apply_const_apply hd,
      ← fderiv_continuousAlternatingMap_apply_const_apply hd]
    have hv (w : ℂ) : fderiv ℝ (fun y => inner ℝ (V y) w) x =
        _ := (((hV x hx).differentiableAt one_ne_zero).hasFDerivAt.inner
          ℝ (hasFDerivAt_const w x)).fderiv
    change fderiv ℝ (fun y => inner ℝ (V y) (-I * I)) x 1 -
      fderiv ℝ (fun y => inner ℝ (V y) (-I * 1)) x I = _
    rw [hv, hv]
    simp [areaDiv, neg_mul, Complex.inner]
  have hw (w : ℂ) : -I * (w * I) = w := by
    rw [neg_mul, mul_left_comm, I_mul_I, mul_neg_one, neg_neg]
  rw [setIntegral_congr_fun measurableSet_closedBall he,
    setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 1),
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)] at h
  have hi : Integrable (fun x ↦ inner ℝ (V x) x) ds :=
    int_ds ((show ContinuousOn V X from fun x hx ↦
      (hV x hx).continuousAt.continuousWithinAt).inner continuousOn_id
        |>.mono sphere_subset_closedBall)
  rw [ds, integral_map (continuous_circleMap 0 1).aemeasurable hi.aestronglyMeasurable]
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with t
  change _ = inner ℝ (V _) (-I * (circleMap 0 1 t * I))
  rw [hw]

/-- **径向通量公式**　对每个圆盘测试函数 $`g`，
$`\int_Y g\,ds=\int_D(\nabla g\cdot x+2g)\,dA`。 -/
theorem disk_flux (g : Scalar) (hg : Test g) :
    (∫ x, g x ∂ds) = ∫ x, inner ℝ (∇ g x) x + 2 * g x ∂area := by
  have h := flux_general (fun x ↦ g x • x) (fun x hx ↦ (hg x hx).smul contDiffAt_id)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx]
    ring
  apply integral_congr_ae
  filter_upwards [area_mem] with x hx
  change areaDiv (fun y ↦ g y • id y) x = _
  rw [areaDiv_smul ((hg x hx).differentiableAt one_ne_zero) differentiableAt_id,
    inner_gradient_left]
  simp [areaDiv]
  ring

/-- **切向通量公式**　对每个圆盘测试函数 $`g`，$`\int_D Dg(x)[ix]\,dA=0`。 -/
theorem disk_rotation (g : Scalar) (hg : Test g) :
    (∫ x, fderiv ℝ g x (x * I) ∂area) = 0 := by
  let V := fun x : ℂ ↦ x * I
  have hc : ContDiff ℝ 1 V := contDiff_id.mul contDiff_const
  have ht : Tangent (fun x ↦ g x • V x) := by
    intro z _
    rw [real_inner_smul_left]
    refine mul_eq_zero.mpr (Or.inr ?_)
    simp only [V, Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im]
    ring
  refine Eq.trans ?_ (area_divergence
    (fun x hx ↦ (hg x (mem_closedBall_zero_iff.mpr hx)).smul hc.contDiffAt) ht)
  apply integral_congr_ae
  filter_upwards [area_mem] with x hx
  change _ = areaDiv (fun y ↦ g y • V y) x
  rw [areaDiv_smul ((hg x hx).differentiableAt one_ne_zero) (hc.differentiable one_ne_zero x)]
  have hv : areaDiv V x = 0 := by
    have hv' := ((hasFDerivAt_id (𝕜 := ℝ) x).mul_const I).fderiv
    change fderiv ℝ V x = _ at hv'
    simp [areaDiv, hv']
  rw [hv,mul_zero,zero_add]

/-- **峰值超水平集递推的面积下界**　设 $`C,\ell>0`，$`m:\mathbb R\to\mathbb R`
单调不增，$`m(1/2)>0`。若每当 $`k\ge0,d>0,k+d\le1` 时，
$`m(k+d)\le C m(k)^2/(\ell^2d^2)`，则 $`m(0)\ge\ell^2/(64C)`。 -/
theorem peak_iteration {m : ℝ → ℝ} {C l : ℝ} (hC : 0 < C) (hl : 0 < l)
    (hm : Antitone m) (hp : 0 < m (1/2))
    (hs : ∀ k d : ℝ, 0 ≤ k → 0 < d → k + d ≤ 1 → m (k+d) ≤ C / (l^2 * d^2) * m k ^ 2) :
    l^2 / (64*C) ≤ m 0 := by
  by_contra! ht
  have hi (n : ℕ) : m ((1 - (1/2:ℝ)^n) / 2) ≤ ((1/2:ℝ)^n) ^ (2:ℕ) * (l^2/(64*C)) := by
    induction n with
    | zero => simpa using ht.le
    | succ n ih =>
      rw [pow_succ]
      have ht0 : 0 < (1/2:ℝ)^n := by positivity
      have ht1 : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      generalize (1/2:ℝ)^n = t at ih ht0 ht1 ⊢
      have hn : 0 < m ((1-t)/2) := hp.trans_le (hm (by linarith))
      rw [show (1-t*(1/2))/2 = (1-t)/2 + t/4 by ring]
      refine (hs _ _ (by linarith) (by positivity) (by linarith)).trans ?_
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le ih 2) (by positivity)).trans_eq ?_
      field_simp
      ring
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ) < 1)).pow 2
  obtain ⟨n,hn⟩ := ((he.mul_const (l^2/(64*C))).eventually_lt_const
    (show (0:ℝ)^2 * (l^2/(64*C)) < m (1/2) by simpa using hp)).exists
  have hpos : 0 < (1/2:ℝ)^n := by positivity
  exact hn.not_ge ((hm (by linarith)).trans (hi n))

end GeometricAnalysis.NegativeLiouville
end
