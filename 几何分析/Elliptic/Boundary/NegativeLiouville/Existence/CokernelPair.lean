module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Original
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelLift
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelMode
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelTest

set_option doc.verso true

/-!
# 余核矩与轨道上的一阶向量
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K G H u k Z : Scalar} {c a : ℝ} {x : ℂ}

/-- **共形 Jacobi 场与源项配对**　设 $`u,k,H,Z` 在闭盘附近为 $`C^1`，
$`w\in\mathbb C`，且 $`Z=Du[V_w]+2\sigma_w` 于闭盘。若
$`\int_D ke^u Z+\int_Y H e^{u/2} Z=0`，则
$`\int_D Dk[V_w]e^u+2\int_Y DH[V_w]e^{u/2}=0`。 -/
theorem kw_source_pair (hu : Test u) (hk : Test k) (hH : Test H) (hZ : Test Z) (w : ℂ)
    (he : ∀ z ∈ X, Z z = kwDir u w z + 2 * kwRate w z)
    (hp : (∫ z, k z * exp (u z) * Z z ∂area) + (∫ z, H z * exp (u z / 2) * Z z ∂ds) = 0) :
    (∫ z, kwDir k w z * exp (u z) ∂area) + 2 * (∫ z, kwDir H w z * exp (u z / 2) ∂ds) = 0 := by
  have ha : (∫ z, k z * exp (u z) * Z z ∂area) +
      (∫ z, kwDir k w z * exp (u z) ∂area) = 0 := by
    erw [← integral_add (int_area ((hk.cont.mul hu.cont.rexp).mul hZ.cont))
      (int_area ((kw_deriv_cont hk w).mul hu.cont.rexp))]
    refine Eq.trans ?_ (kw_area (f := fun z ↦ k z * exp (u z))
      (fun z hz ↦ (hk z hz).mul (hu z hz).exp) w)
    apply integral_congr_ae
    filter_upwards [area_mem] with z hz
    have h := ((hk z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hv := ((hu z hz).differentiableAt one_ne_zero).hasFDerivAt
    simp only [Pi.mul_apply]
    erw [he z hz, (h.mul hv.exp).fderiv]
    simp [kwDir]
    ring
  have hb : (∫ z, H z * exp (u z / 2) * Z z ∂ds) +
      2 * (∫ z, kwDir H w z * exp (u z / 2) ∂ds) = 0 := by
    have h₁ := int_ds ((hH.trace.mul (hu.trace.div_const 2).rexp).mul hZ.trace)
    have h₂ := (int_ds (((kw_deriv_cont hH w).mono sphere_subset_closedBall).mul
      (hu.trace.div_const 2).rexp)).const_mul 2
    erw [← integral_const_mul,← integral_add h₁ h₂]
    refine Eq.trans ?_ (kw_arc (f := fun z ↦ 2 * (H z * exp (u z / 2)))
      (fun z hz ↦ contDiffAt_const.mul ((hH z hz).mul ((hu z hz).div_const 2).exp)) w)
    apply integral_congr_ae
    filter_upwards [ds_mem.mono fun _ hy ↦ sphere_subset_closedBall hy] with z hz
    have h := ((hH z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hv := ((hu z hz).differentiableAt one_ne_zero).hasFDerivAt
    simp only [Pi.mul_apply,he z hz,div_eq_mul_inv]
    erw [((h.mul (hv.mul_const (2:ℝ)⁻¹).exp).const_mul 2).fderiv]
    simp [kwDir]
    ring
  exact by linarith

/-- **线性边界扰动的调和性**　对 $`b\in\mathbb C`，$`z\mapsto\langle b,z\rangle`
在开盘调和且连续到闭盘。 -/
theorem linearTrace_harmonic (b : ℂ) :
    HarmonicContOnCl (linearTrace b) (ball (0:ℂ) 1) := by
  refine ⟨fun z _ ↦ ?_, (innerSL ℝ b).continuous.continuousOn⟩
  have hf : AnalyticAt ℂ (fun x : ℂ ↦ x * star b) z := by fun_prop
  exact hf.harmonicAt_re

/-- **移动标架下的边界配对**　设 $`c<a<2c`，$`x\in D`，且
$`e^{u/2}=j_x/(a-c)` 于圆周。对 $`b,w\in\mathbb C`，
$`\int_Y Dg_b[V_{\beta_x(w)}]e^{u/2}=-2\pi(1-|x|^2)\langle b,w\rangle/(a-c)`。 -/
theorem linearTrace_moment (c a : ℝ) (hx : ‖x‖ < 1)
    (he : ∀ z ∈ Y, exp (u z / 2) = jac x z / (a-c)) (b w : ℂ) :
    (∫ z, kwDir (linearTrace b) (initialField x w) z * exp (u z / 2) ∂ds) =
      -(2*π/(a-c)) * (1-‖x‖^2) * inner ℝ b w := by
  have h := kw_harmonic_weight (linearTrace_test b) (linearTrace_harmonic b)
    (initialField x w) hx
  refine Eq.trans (b := (∫ z, kwDir (linearTrace b) (initialField x w) z * jac x z ∂ds) /
    (a-c)) ?_ ?_
  · rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [ds_mem] with z hz
    rw [he z hz,mul_div_assoc]
  rw [h,kwDir,linearTrace_fderiv,kwField_initialField,innerSL_apply_apply,
    real_inner_smul_right]
  ring

/-- **沿处方与边界扰动的矩分解**　设 $`K,G,H` 于闭盘附近为 $`C^1`，$`s`
为原方程的解。取 $`a,c,r\in\mathbb R,b,w\in\mathbb C`，
$`k=r(K-a^2+2ac-G),l=r(H-c)+g_b`。若
$`\int_D Dk[V_w] e^u +2\int_Y Dl[V_w]e^{u/2}=0`，
则 $`r B_s(w)+2\int_Y Dg_b[V_w]e^{u/2}=0`。 -/
theorem source_moment_split (hK : Test K) (hG : Test G) (hH : Test H)
    (s : Solution) (a c r : ℝ) (b w : ℂ)
    (hp : (∫ z, kwDir (fun z ↦ r * (K z - (a^2-2*a*c) - G z)) w z * exp (s.u z) ∂area) +
      2 * (∫ z, kwDir (fun z ↦ r * (H z - c) + linearTrace b z) w z *
        exp (s.u z / 2) ∂ds) = 0) :
    r * initialResidual K G H s w +
      2 * (∫ z, kwDir (linearTrace b) w z * exp (s.u z / 2) ∂ds) = 0 := by
  have hi (f : Scalar) (hf : Test f) := int_ds
    (((kw_deriv_cont hf w).mono sphere_subset_closedBall).mul (s.reg.trace.div_const 2).rexp)
  have ha : (∫ z, kwDir (fun z ↦ r * (K z - (a^2-2*a*c) - G z)) w z * exp (s.u z) ∂area) =
      r * (∫ z, (fderiv ℝ K z - fderiv ℝ G z) (kwField w z) * exp (s.u z) ∂area) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [area_mem] with z hz
    have h := ((hK z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hg := ((hG z hz).differentiableAt one_ne_zero).hasFDerivAt
    erw [kwDir,(((h.sub_const (a^2-2*a*c)).sub hg).const_mul r).fderiv]
    simp [mul_assoc]
  have hb : (∫ z, kwDir (fun z ↦ r * (H z - c) + linearTrace b z) w z *
        exp (s.u z / 2) ∂ds) =
      r * (∫ z, kwDir H w z * exp (s.u z / 2) ∂ds) +
      (∫ z, kwDir (linearTrace b) w z * exp (s.u z / 2) ∂ds) := by
    erw [← integral_const_mul,← integral_add ((hi H hH).const_mul r) (hi _ (linearTrace_test b))]
    apply integral_congr_ae
    filter_upwards [ds_mem.mono fun _ hy ↦ sphere_subset_closedBall hy] with z hz
    have h := ((hH z hz).differentiableAt one_ne_zero).hasFDerivAt
    have hb := ((linearTrace_test b z hz).differentiableAt one_ne_zero).hasFDerivAt
    erw [kwDir,(((h.sub_const c).const_mul r).add hb).fderiv]
    simp [add_mul,mul_assoc]
  rw [ha,hb] at hp
  unfold initialResidual
  linear_combination hp

/-- **常系数轨道上的余核约束**　设 $`c<a<2c`，$`K,G,H` 于闭盘附近为 $`C^1`，
$`H` 在开盘调和，$`x\in D`。设解 $`s` 的边界密度为 $`j_x/(a-c)`，
面积测度为 $`m_{-x}` 推前的中心测度。若对每个 $`w\in\mathbb C` 有
$`r B_s(w)+2\int_Y Dg_b[V_w]e^{u/2}=0`，
则 $`b=-r(a-c)M(x)/a`。 -/
theorem cokernel_moment (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hx : ‖x‖ < 1) (s : Solution)
    (hB : ∀ z ∈ Y, exp (s.u z / 2) = jac x z / (a-c))
    (hA : ∀ f : Scalar, ContinuousOn f X →
      (∫ z, f z * exp (s.u z) ∂area) =
        ∫ z, initialDensity c a z * f (mob (-x) z) ∂area)
    (r : ℝ) (b : ℂ) (hm : ∀ w, r * initialResidual K G H s w +
      2 * (∫ z, kwDir (linearTrace b) w z * exp (s.u z / 2) ∂ds) = 0) :
    b = (-((a-c)/a)*r) • initialVector c a K G H x := by
  have ha : 0 < a := by linarith
  have hd := sub_pos.mpr hca
  have hx' : 0 < 1 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  have hi (w : ℂ) : inner ℝ b w = -((a-c)/a)*r * initialComponent c a K G H w x := by
    have h := hm (initialField x w)
    rw [initialResidual_eq hca hac hK hG hH hhar hx s hB hA,
      linearTrace_moment c a hx hB] at h
    apply mul_left_cancel₀ (show (-(4*π/(a-c)) * (1-‖x‖^2)) ≠ 0 from
      mul_ne_zero (neg_ne_zero.mpr (by positivity)) hx'.ne')
    rw [← sub_eq_zero]
    convert h using 1
    field_simp
    ring
  apply Complex.ext
  · have h := hi 1
    change (1 * star b : ℂ).re = _ at h
    simpa [initialVector,Complex.real_smul,Complex.star_def] using h
  · have h := hi Complex.I
    change (Complex.I * star b : ℂ).re = _ at h
    simpa [initialVector,Complex.real_smul,Complex.star_def] using h

end GeometricAnalysis.NegativeLiouville
end

