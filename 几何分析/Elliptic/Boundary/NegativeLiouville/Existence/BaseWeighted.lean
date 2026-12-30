module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Base
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Moment
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 常负曲率径向基准解的调和权面积公式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian
variable {t c : ℝ}

/-- **调和权下的基准解通量公式**　设 $`0<t<c^2,\ c>0`，
$`d=\sqrt{c^2-t}`，$`u=-2\log q_{t,c}`。若 $`g` 在闭盘各点附近为
$`C^2` 且在开盘调和，则 $`t\int_D ge^u\,dA=(c/d-1)2\pi g(0)`。 -/
theorem base_weighted_flux (ht : 0 < t) (hc : 0 < c) (hd : t < c^2) {g : Scalar}
    (hg : ∀ z ∈ X, ContDiffAt ℝ 2 g z) (hh : HarmonicOnNhd g (ball 0 1)) :
    t*(∫ z, g z * exp (-2 * log (baseFactor t c z)) ∂area) =
      (c/√(c^2-t)-1)*(2*π*g 0) := by
  obtain ⟨u,hK,hc',hu⟩ := constant_solution ht.le hc hd
  let d := √(c^2-t)
  have hpos : 0 < d := sqrt_pos.mpr (sub_pos.mpr hd)
  have he (z : ℂ) (hz : z ∈ Y) : u.u z = -2 * log d := by
    have h₁ : baseFactor t c z = d := by
      rw [baseFactor,mem_sphere_zero_iff_norm.mp hz]
      unfold d
      ring
    simp only [hu,h₁]
  have htest : Test g := fun z hz ↦ (hg z hz).of_le (by decide)
  have h₁ := disk_transpose (u := fun z ↦ 2 * log d + u.u z)
    (fun z hz ↦ contDiffAt_const.add (u.reg z hz)) hg
  have h₂ : (∫ z, (2 * log d + u.u z) * inner ℝ (∇ g z) z ∂ds) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [he z hz]
    simp
  have h₃ : (∫ z, (2 * log d + u.u z) * Δ g z ∂area) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hm : ∀ᵐ z ∂area, z ∈ ball (0:ℂ) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [hm] with z hz
    rw [show Δ g z = 0 from (hh z hz).2.eq_of_nhds,mul_zero]
    rfl
  rw [h₂,h₃,sub_zero] at h₁
  simp only [TauCeti.gradient_const_add] at h₁
  have hw := u.weak g htest
  have ha : (∫ z, density u.K u.u z * g z ∂area) =
      t*(∫ z, g z * exp (-2*log (baseFactor t c z)) ∂area) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [density,hK,hu,abs_neg,abs_of_pos ht]
    ring
  have hB : (∫ z, (lineDensity u.h u.u z - 1) * g z ∂ds) = (c/d-1)*(2*π*g 0) := by
    have hcl : HarmonicContOnCl g (ball (0:ℂ) 1) := by
      refine ⟨hh,?_⟩
      rw [closure_ball _ one_ne_zero]
      exact htest.cont
    have hi : (∫ z, g z ∂ds) = 2*π*g 0 := by
      simpa [jac] using harmonic_weight (h := g) hcl (fun _ _ ↦ rfl)
        (show ‖(0:ℂ)‖ < 1 by simp)
    rw [← hi,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [lineDensity,hc',he z hz,show -2 * log d / 2 = -log d by ring,
      exp_neg,exp_log hpos,div_eq_mul_inv]
  rw [h₁,ha,hB] at hw
  unfold d at hw
  linarith only [hw]

/-- **常负曲率基准解的调和权面积**　设 $`0<t<c^2,\ c>0`，
$`u=-2\log q_{t,c}`。若 $`g` 在闭盘各点附近为 $`C^2` 且在开盘调和，
则 $`\int_D ge^u\,dA=g(0)\int_D e^u\,dA`。 -/
theorem base_weighted (ht : 0 < t) (hc : 0 < c) (hd : t < c^2) {g : Scalar}
    (hg : ∀ z ∈ X, ContDiffAt ℝ 2 g z) (hh : HarmonicOnNhd g (ball 0 1)) :
    (∫ z, g z * exp (-2 * log (baseFactor t c z)) ∂area) =
      (∫ z, exp (-2 * log (baseFactor t c z)) ∂area) * g 0 := by
  have h₁ := base_weighted_flux ht hc hd (g := fun _ ↦ 1)
    (fun _ _ ↦ contDiffAt_const) (harmonicOnNhd_const 1)
  simp only [one_mul,mul_one] at h₁
  apply (mul_right_inj' ht.ne').mp
  rw [base_weighted_flux ht hc hd hg hh,← mul_assoc t,h₁]
  ring

/-- **常负曲率基准解的总面积**　设 $`0<t<c^2,\ c>0`，
$`u=-2\log q_{t,c}`，则
$`(c+\sqrt{c^2-t})\int_D e^u\,dA=2\pi/\sqrt{c^2-t}`。 -/
theorem base_area (ht : 0 < t) (hc : 0 < c) (hd : t < c^2) :
    (c+√(c^2-t)) * (∫ z, exp (-2 * log (baseFactor t c z)) ∂area) = 2*π/√(c^2-t) := by
  have h₁ := base_weighted_flux ht hc hd (g := fun _ ↦ 1)
    (fun _ _ ↦ contDiffAt_const) (harmonicOnNhd_const 1)
  simp only [one_mul,mul_one] at h₁
  have h₂ := sqrt_pos.mpr (sub_pos.mpr hd)
  apply (mul_right_inj' ht.ne').mp
  rw [mul_left_comm,h₁]
  field_simp
  nlinarith only [sq_sqrt (sub_nonneg.mpr hd.le)]

end GeometricAnalysis.NegativeLiouville
end
