module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWHarmonic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWTangent
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.MeasureTheory.Function.L2Space

set_option doc.verso true

/-!
# 边界峰的共形方向导数矩估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H : Scalar} {z y : ℂ} {L ρ C : ℝ}

/-- **径向参数落在单位开圆盘内**　若 $`y\in Y,\frac12\le\rho<1`，
则 $`|\rho y|<1`。 -/
theorem kw_radius (hy : y ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1) : ‖ρ • y‖ < 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.1] : 0 ≤ ρ),
    mem_sphere_zero_iff_norm.mp hy,mul_one]
  exact hr.2

/-- **边界 Poisson 核的二次加权界**　若 $`y,z\in Y,\frac12\le\rho<1`，
则 $`|z-y|^2J_{\rho y}(z)\le2(1-\rho^2)`。 -/
theorem kw_radius_bound (hy : y ∈ Y) (hz : z ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1) :
    ‖z-y‖ ^ 2 * jac (ρ • y) z ≤ 2 * (1-ρ^2) := by
  have h₁ := mem_sphere_zero_iff_norm.mp hy
  have h₂ := mem_sphere_zero_iff_norm.mp hz
  have h₃ : ‖ρ • y‖ = ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hr.1] : 0 ≤ ρ), h₁,mul_one]
  have he : ‖1-star (ρ • y)*z‖^2 = (1-ρ)^2 + ρ*‖z-y‖^2 := by
    have hi : inner ℝ (1:ℂ) (star y*z) = inner ℝ z y := by simp [Complex.inner]
    rw [norm_sub_sq_real,norm_mul,norm_star,h₃,h₂,norm_one,star_smul,star_trivial,
      smul_mul_assoc,real_inner_smul_right,hi,norm_sub_sq_real,h₁,h₂]
    ring
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (mob_den (kw_radius hy hr)
    (sphere_subset_closedBall hz)))
  have hb : 0 < 1-ρ^2 := by nlinarith [hr.1,hr.2]
  rw [jac,h₃,← mul_div_assoc,div_le_iff₀ hd,he]
  calc
    _ ≤ (2*((1-ρ)^2+ρ*‖z-y‖^2))*(1-ρ^2) := by
      refine mul_le_mul_of_nonneg_right ?_ hb.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.1) (sq_nonneg ‖z-y‖),sq_nonneg (1-ρ)]
    _ = _ := by ring

/-- **圆周弦长控制正弦和余弦差**　对 $`y\in Y,z\in\mathbb C`，
$`|\operatorname{Im}(\bar y z)|,|1-\operatorname{Re}(\bar y z)|\le |z-y|`。 -/
theorem kw_chord (hy : y ∈ Y) (z : ℂ) :
    |(star y*z).im| ≤ ‖z-y‖ ∧ |1-(star y*z).re| ≤ ‖z-y‖ := by
  have h₁ : star y * y = 1 := by
    rw [Complex.star_def,Complex.conj_mul',mem_sphere_zero_iff_norm.mp hy]
    norm_num
  have he : ‖star y*z - 1‖ = ‖z-y‖ := by
    rw [show star y*z-1 = star y*(z-y) by rw [mul_sub,h₁],
      norm_mul,norm_star,mem_sphere_zero_iff_norm.mp hy,one_mul]
  constructor
  · simpa only [Complex.sub_im,Complex.one_im,sub_zero] using
      (Complex.abs_im_le_norm (star y*z-1)).trans_eq he
  · rw [abs_sub_comm]
    simpa only [Complex.sub_re,Complex.one_re] using
      (Complex.abs_re_le_norm (star y*z-1)).trans_eq he

/-- **切向矩的逐点余项**　令 $`T(z)=DH_z[iz]`，设在闭盘 $`|T|\le L`
且 $`T` 的 Lipschitz 常数至多为 $`L`。则对所有 $`y,z\in Y`，
$`|T(y)+DH_z[V_{iy}(z)]/2|\le 2L|z-y|`。 -/
theorem kw_tangent_error (hy : y ∈ Y) (hz : z ∈ Y)
    (ht : ∀ x ∈ X, |kwTang H x| ≤ L)
    (hl : ∀ x ∈ X, ∀ w ∈ X, |kwTang H x - kwTang H w| ≤ L * ‖x-w‖) :
    |kwTang H y + kwDir H (y * Complex.I) z / 2| ≤ 2*L*‖z-y‖ := by
  have hi : (star (y * Complex.I) * z).im = -(star y*z).re := by
    rw [star_mul,show star Complex.I = -Complex.I from Complex.conj_I,mul_assoc]
    simp
  rw [kwDir_boundary H hz,hi]
  calc
    _ = |(kwTang H y - kwTang H z) + (1-(star y*z).re) * kwTang H z| := by
      congr 1; ring
    _ ≤ |kwTang H y - kwTang H z| + |(1-(star y*z).re) * kwTang H z| :=
      abs_add_le _ _
    _ ≤ L*‖z-y‖ + ‖z-y‖*L := by
      rw [abs_mul,abs_sub_comm]
      exact add_le_add (hl z (sphere_subset_closedBall hz) y (sphere_subset_closedBall hy))
        (mul_le_mul (kw_chord hy z).2 (ht z (sphere_subset_closedBall hz)) (abs_nonneg _)
          (norm_nonneg _))
    _ = _ := by ring

/-- **切向矩余项的平方界**　令 $`T(z)=DH_z[iz]`，设在闭盘 $`|T|\le L`
且 $`T` 的 Lipschitz 常数至多为 $`L`。若 $`y,z\in Y,\frac12\le\rho<1`，
记 $`J=J_{\rho y}(z)`，则
$`((T(y)+DH_z[V_{iy}(z)]/2)J)^2\le 8L^2(1-\rho^2)J`。 -/
theorem kw_tangent_sq (hy : y ∈ Y) (hz : z ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1)
    (ht : ∀ x ∈ X, |kwTang H x| ≤ L)
    (hl : ∀ x ∈ X, ∀ w ∈ X, |kwTang H x - kwTang H w| ≤ L * ‖x-w‖) :
    ((kwTang H y + kwDir H (y * Complex.I) z / 2) * jac (ρ • y) z)^2 ≤
      8*L^2*(1-ρ^2)*jac (ρ • y) z := by
  have hj := jac_pos (kw_radius hy hr) (sphere_subset_closedBall hz)
  rw [mul_pow]
  calc
    _ ≤ (2*L*‖z-y‖)^2 * jac (ρ • y) z^2 :=
      mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (kw_tangent_error hy hz ht hl)).1
        (abs_le.mp (kw_tangent_error hy hz ht hl)).2) (sq_nonneg _)
    _ = 4*L^2*jac (ρ • y) z*(‖z-y‖^2 * jac (ρ • y) z) := by ring
    _ ≤ 4*L^2*jac (ρ • y) z*(2*(1-ρ^2)) :=
      mul_le_mul_of_nonneg_left (kw_radius_bound hy hz hr) (by positivity)
    _ = _ := by ring

/-- **法向矩核的平方界**　若 $`y,z\in Y,\frac12\le\rho<1`，
$`T(z)=DH_z[iz]` 在闭盘的 Lipschitz 常数至多为 $`L`，
且 $`T(y)^2\le C(1-\rho^2)`，则记 $`J=J_{\rho y}(z)` 有
$`(DH_z[V_y(z)]J)^2\le(1-\rho^2)^2(16CJ+32L^2)`。 -/
theorem kw_normal_sq (hy : y ∈ Y) (hz : z ∈ Y) (hr : 1/2 ≤ ρ ∧ ρ < 1)
    (hl : ∀ x ∈ X, ∀ w ∈ X, |kwTang H x - kwTang H w| ≤ L * ‖x-w‖)
    (ht : kwTang H y^2 ≤ C*(1-ρ^2)) :
    (kwDir H y z * jac (ρ • y) z)^2 ≤
      (1-ρ^2)^2*(16*C*jac (ρ • y) z + 32*L^2) := by
  let J := jac (ρ • y) z
  let d := ‖z-y‖
  have hj : 0 < J := jac_pos (kw_radius hy hr) (sphere_subset_closedBall hz)
  have he : d^2 * J ≤ 2*(1-ρ^2) := kw_radius_bound hy hz hr
  have ha := abs_le.mp (hl z (sphere_subset_closedBall hz) y (sphere_subset_closedBall hy))
  have ht' : kwTang H z^2 ≤ 2*(C*(1-ρ^2)+L^2*d^2) := by
    have hb : (kwTang H z - kwTang H y)^2 ≤ (L*d)^2 := sq_le_sq' ha.1 ha.2
    nlinarith [sq_nonneg (kwTang H z - 2*kwTang H y)]
  have hi := abs_le.mp (kw_chord hy z).1
  have hi' : (star y*z).im^2 ≤ d^2 := sq_le_sq' hi.1 hi.2
  rw [kwDir_boundary H hz]
  change (2*(star y*z).im*kwTang H z*J)^2 ≤ (1-ρ^2)^2*(16*C*J + 32*L^2)
  calc
    _ = 4*J^2*((star y*z).im^2*kwTang H z^2) := by ring
    _ ≤ 4*J^2*(d^2*(2*(C*(1-ρ^2)+L^2*d^2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hi' ht' (sq_nonneg _) (sq_nonneg _))
        (by positivity)
    _ = 8*(C*(1-ρ^2)*J*(d^2*J) + L^2*(d^2*J)^2) := by ring
    _ ≤ 8*(C*(1-ρ^2)*J*(2*(1-ρ^2)) + L^2*(2*(1-ρ^2))^2) := by
      have hn := (sq_nonneg _).trans ht
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left he (mul_nonneg hn hj.le))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (sq_nonneg _)))
        (by positivity)
    _ = _ := by ring

/-- **Poisson 核加权的边界矩控制**　设 $`|a|<1`，$`f,g` 在圆周连续，
$`C,D\in\mathbb R`，且 $`f^2\le CJ_a+D` 于圆周，则
$`(\int_Y fg\,ds)^2\le (C+D)2\pi\int_Yg^2\,ds`。 -/
theorem kw_weighted_sq {a : ℂ} (ha : ‖a‖ < 1) {f g : Scalar} {D : ℝ}
    (hf : ContinuousOn f Y) (hg : ContinuousOn g Y)
    (h : ∀ z ∈ Y, f z ^ 2 ≤ C * jac a z + D) :
    (∫ z, f z * g z ∂ds)^2 ≤ (C+D)*(2*π)*(∫ z, g z ^ 2 ∂ds) := by
  have hj : (∫ z, jac a z ∂ds) = 2*π := by
    simpa only [mul_one,integral_const,smul_eq_mul,ds_length] using
      mob_arc_continuous ha (f := fun _ ↦ 1) continuousOn_const
  have hn : ∀ u : Scalar, ContinuousOn u Y → MemLp u 2 ds :=
    fun _ hu ↦ (memLp_two_iff_integrable_sq (int_ds hu).aestronglyMeasurable).2
      (int_ds (hu.pow 2))
  refine (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hn f hf)
    (hn g hg)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun z ↦ sq_nonneg _))
  calc
    _ ≤ ∫ z, C * jac a z + D ∂ds := by
      refine integral_mono_ae (int_ds (hf.pow 2))
        (((int_ds (jac_reg ha).trace).const_mul C).add (integrable_const D)) ?_
      filter_upwards [ds_mem] with z hz
      exact h z hz
    _ = _ := by
      erw [integral_add ((int_ds (jac_reg ha).trace).const_mul C) (integrable_const D),
        integral_const_mul,hj,integral_const,smul_eq_mul,ds_length]
      ring

/-- **以常数为中心的平方积分界**　若 $`P` 在圆周连续且
$`\int_Y(P-A)^2\,ds\le1`，则 $`\int_YP^2\,ds\le 2+4\pi A^2`。 -/
theorem kw_profile_sq {P : Scalar} {A : ℝ} (hp : ContinuousOn P Y)
    (hn : (∫ z, (P z - A)^2 ∂ds) ≤ 1) :
    (∫ z, P z^2 ∂ds) ≤ 2+4*π*A^2 := by
  have hi := int_ds ((hp.sub (continuousOn_const (c := A))).pow 2)
  calc
    _ ≤ ∫ z, 2*(P z - A)^2 + 2*A^2 ∂ds := by
      refine integral_mono_ae (int_ds (hp.pow 2))
        ((hi.const_mul 2).add (integrable_const _)) (Eventually.of_forall fun z ↦ ?_)
      change P z^2 ≤ 2*(P z - A)^2 + 2*A^2
      nlinarith [sq_nonneg (P z - 2*A)]
    _ ≤ _ := by
      erw [integral_add (hi.const_mul 2) (integrable_const _),
        integral_const_mul,integral_const,smul_eq_mul,ds_length]
      simp only [Pi.pow_apply,Pi.sub_apply]
      linarith

end GeometricAnalysis.NegativeLiouville
end
