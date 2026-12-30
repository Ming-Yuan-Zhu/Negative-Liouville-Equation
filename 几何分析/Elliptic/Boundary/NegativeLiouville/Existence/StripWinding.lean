module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.StripTrace
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.HarmonicExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option doc.verso true

/-!
# 余弦型解的非零绕数条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a d : ℝ} {H : Scalar}

/-- **余弦型数据的一阶导数**　设 $`a>0,d\in\mathbb R`。若 $`H` 在闭盘附近为
$`C^1` 且在圆周等于余弦型边界数据，则每个 $`z=x+iy\in Y,w\in\mathbb C` 满足
$`DH(z)[iz]=-axy\cos(ax)` 和 $`DK(z)[w]=da\sin(ax)\Re w`。 -/
theorem strip_derivatives (ha : 0 < a) (hH : Test H) (he : EqOn (stripH a d) H Y)
    {z : ℂ} (hz : z ∈ Y) (w : ℂ) :
    fderiv ℝ H z (z*Complex.I) = -a*(z.re*z.im)*cos (a*z.re) ∧
    fderiv ℝ (stripK a d) z w = d*a*sin (a*z.re)*w.re := by
  have h := (Complex.reCLM.hasFDerivAt (x := z)).const_mul a
  constructor
  · have ht : Test (stripH a d) := fun _ _ ↦ (strip_smooth a d).2.2.contDiffAt.of_le (by simp)
    change kwTang H z = _
    rw [← kw_trace_deriv hH he hz,kw_trace_deriv ht (fun _ _ ↦ rfl) hz,kwTang]
    have hq := ((strip_smooth a d).1.differentiable (by simp) z).hasFDerivAt
    have hd := hq.add (Complex.reCLM.hasFDerivAt.mul h.sin)
    rw [show fderiv ℝ (stripH a d) z = _ from hd.fderiv]
    change fderiv ℝ (stripFactor a d) z (z*Complex.I) + _ = _
    rw [← inner_gradient_left,(strip_jet ha d z).1]
    simp [Complex.inner,-Complex.ofReal_sin]
    ring
  · have hk := (h.cos.const_mul d).const_sub (-1)
    rw [show fderiv ℝ (stripK a d) z = _ from hk.fderiv]
    simp
    ring

/-- **余弦型数据的一阶符号**　若 $`0<a\le1/2,d\ge0` 且 $`z=x+iy\in X`，
则 $`\cos(ax)>0`，$`da x\sin(ax)\ge0`。 -/
theorem strip_signs (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d) {z : ℂ}
    (hz : z ∈ X) : 0 < cos (a*z.re) ∧ 0 ≤ d*a*sin (a*z.re)*z.re := by
  have hx : |z.re| ≤ 1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp hz)
  have hr : |a*z.re| ≤ 1/2 := by rw [abs_mul,abs_of_pos ha];nlinarith
  constructor
  · nlinarith [one_sub_sq_div_two_le_cos (x := a*z.re),sq_abs (a*z.re),abs_nonneg (a*z.re)]
  rw [mul_assoc (d*a)]
  apply mul_nonneg (mul_nonneg hd ha.le)
  rcases le_total 0 z.re with h|h
  · exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha.le h)
      (by linarith [(abs_le.mp hr).2,two_le_pi])) h
  · exact mul_nonneg_of_nonpos_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le
      (mul_nonpos_of_nonneg_of_nonpos ha.le h) (by linarith [(abs_le.mp hr).1,two_le_pi])) h

/-- **余弦型解对应的非零绕数**　若 $`0<a\le1/2,d\ge0`，$`H` 在闭盘附近为
$`C^1`，为余弦型边界数据的调和延拓，则 $`\nabla\Phi` 在圆周处处非零且绕数为
$`-1`，其中 $`\Phi=H+\sqrt{H^2+K}`，$`K(z)=-1-d\cos(a\Re z)`。 -/
theorem strip_winding (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d) (hH : Test H)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn (stripH a d) H Y) :
    (∀ z ∈ Y, ∇ (Phi (stripK a d) H) z ≠ 0) ∧
      boundaryWinding (∇ (Phi (stripK a d) H)) = -1 := by
  let K := stripK a d
  have hk : Test K := fun _ _ ↦ (strip_smooth a d).2.1.contDiffAt.of_le (by simp)
  have hs (z : ℂ) (hz : z ∈ Y) : 0 < H z ∧ 0 < (H z)^2 + K z := by
    have hb := (strip_bounds ha ha' hd (sphere_subset_closedBall hz)).2
    rw [he hz] at hb
    exact ⟨(sqrt_nonneg _).trans_lt hb.2,by
      change 0 < (H z)^2 + stripK a d z
      nlinarith [sq_sqrt (abs_nonneg (stripK a d z)),sqrt_nonneg |stripK a d z|,
        neg_le_abs (stripK a d z)]⟩
  let b := fun z ↦ 1 / (2 * √((H z)^2 + K z))
  have hb (z : ℂ) (hz : z ∈ Y) : 0 < b z :=
    div_pos zero_lt_one (mul_pos zero_lt_two (sqrt_pos.mpr (hs z hz).2))
  have hf (z : ℂ) (hz : z ∈ Y) (w : ℂ) :
      inner ℝ (∇ (Phi K H) z) w =
        (1+2*H z*b z) * fderiv ℝ H z w + b z * (d*a*sin (a*z.re)*w.re) := by
    have hx := sphere_subset_closedBall hz
    rw [gradient_Phi ((hH z hx).differentiableAt one_ne_zero)
        ((hk z hx).differentiableAt one_ne_zero) (hs z hz).2,inner_add_left,
      real_inner_smul_left,inner_add_left,real_inner_smul_left,inner_gradient_left,
      inner_gradient_left, (strip_derivatives ha hH he hz w).2]
    unfold b
    ring
  apply winding_axes
  · intro z hz
    have hx := sphere_subset_closedBall hz
    have hg := smooth_Phi (hH z hx) (hk z hx) (hs z hz).2
    exact ((toDual ℝ ℂ).symm.continuous.continuousAt.comp
      (hg.continuousAt_fderiv (by decide))).continuousWithinAt
  · intro z hz hxy
    rw [hf z hz,(strip_derivatives ha hH he hz z).1,Complex.mul_I_re]
    have h₁ := (hs z hz).1
    have h₂ := hb z hz
    obtain ⟨h₃,h₄⟩ := strip_signs ha ha' hd (sphere_subset_closedBall hz)
    have h₅ : 0 < (1+2*H z*b z)*a*cos (a*z.re)*(z.re*z.im)^2 := by positivity
    have h₆ := mul_nonneg (mul_nonneg h₂.le h₄) (sq_nonneg z.im)
    linarith only [h₅,h₆]
  · intro z hz hxy
    rw [hf z hz]
    have h₁ := (hs z hz).1
    have h₂ := hb z hz
    have ht := strip_normal ha ha' hH hh he hz
    have hn : z ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
    rcases mul_eq_zero.mp hxy with hx|hy
    · have hi : z.im ≠ 0 := fun h ↦ hn (Complex.ext hx h)
      have hm := ht.2 hx
      rw [hx,zero_pow (by decide : 2 ≠ 0),zero_sub,mul_zero,mul_zero,add_zero]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_ne_zero hi))
        (mul_neg_of_pos_of_neg (by positivity) hm)
    · have hr : z.re ≠ 0 := fun h ↦ hn (Complex.ext h hy)
      rw [hy,zero_pow (by decide : 2 ≠ 0),sub_zero]
      exact mul_pos (sq_pos_of_ne_zero hr)
        (add_pos_of_pos_of_nonneg (mul_pos (by positivity) (ht.1 hy))
          (mul_nonneg h₂.le (strip_signs ha ha' hd (sphere_subset_closedBall hz)).2))

/-- **同时满足绕数假设和原弱式的余弦型解族**　给定 $`0<a\le1/2,d\ge0`，
令 $`K(z)=-1-d\cos(ax)`，$`h(z)=(\cos(ax)+d)/a+x\sin(ax)`，$`x=\Re z`。
则 $`K,h` 光滑，$`K<0` 于闭盘，$`h>\sqrt{|K|}` 于圆周。
存在 $`h` 的光滑调和延拓 $`H`，使 $`\nabla\Phi` 在圆周处处非零、绕数为 $`-1`，
并存在系数恰为 $`K,h` 的标量弱解。 -/
theorem strip_existence (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d) :
    let K := stripK a d
    let h := stripH a d
    ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ h ∧ (∀ z ∈ X, K z < 0) ∧
      (∀ z ∈ Y, √|K z| < h z) ∧
      (∃ H : Scalar, ContDiff ℝ ∞ H ∧ HarmonicContOnCl H (ball (0:ℂ) 1) ∧ EqOn h H Y ∧
        (∀ z ∈ Y, ∇ (Phi K H) z ≠ 0) ∧ boundaryWinding (∇ (Phi K H)) = -1) ∧
      ∃ s : Solution, s.K = K ∧ s.h = h := by
  intro K h
  obtain ⟨_,hk,hb⟩ := strip_smooth a d
  obtain ⟨H,hH,hh,he⟩ := harmonic_extension_global (hb.comp (contDiff_circleMap 0 1))
  obtain ⟨s,hs,hs',_⟩ := strip_solution (h := h) ha ha' hd rfl (fun _ _ ↦ rfl)
  exact ⟨hk,hb,fun _ hz ↦ (strip_bounds ha ha' hd hz).2.1,
    fun _ hz ↦ (strip_bounds ha ha' hd (sphere_subset_closedBall hz)).2.2,
    ⟨H,hH,hh,he,strip_winding ha ha' hd (fun _ _ ↦ hH.contDiffAt.of_le (by simp)) hh he⟩,
    s,hs,hs'⟩

end GeometricAnalysis.NegativeLiouville
end

