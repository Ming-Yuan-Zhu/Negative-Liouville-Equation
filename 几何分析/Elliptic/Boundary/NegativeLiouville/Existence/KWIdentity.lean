module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWVariation

set_option doc.verso true

/-!
# 圆盘弱解的 Kazdan–Warner 恒等式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **沿共形场的导数连续性**　设 $`f` 在闭盘每一点附近为 $`C^1`。
任取 $`a\in\mathbb C`，$`z\mapsto Df_z[V_a(z)]` 在闭盘连续。 -/
theorem kw_deriv_cont {f : Scalar} (hf : Test f) (a : ℂ) :
    ContinuousOn (fun z ↦ fderiv ℝ f z (kwField a z)) X :=
  ContinuousOn.clm_apply
    (fun _ hz ↦ ((hf _ hz).continuousAt_fderiv (by decide)).continuousWithinAt)
    (by unfold kwField; fun_prop)

/-- **面积源项的共形变分**　设 $`\kappa,u` 在闭盘每点附近为 $`C^1`，令
$`p=\kappa e^u`。则对任意 $`a\in\mathbb C` 有
$`2\int_D p\sigma_a+\int_D D\kappa[V_a]e^u+\int_D p\,Du[V_a]=0`。 -/
theorem kw_density {κ u : Scalar} (hκ : Test κ) (hu : Test u) (a : ℂ) :
    let p := fun z ↦ κ z * exp (u z)
    2 * (∫ z, p z * kwRate a z ∂area) +
      (∫ z, fderiv ℝ κ z (kwField a z) * exp (u z) ∂area) +
      (∫ z, p z * fderiv ℝ u z (kwField a z) ∂area) = 0 := by
  intro p
  have hp : Test p := fun z hz ↦ (hκ z hz).mul (hu z hz).exp
  have hc : Continuous (kwRate a) := by unfold kwRate; fun_prop
  have h₁ := (int_area (hp.cont.mul hc.continuousOn)).const_mul 2
  have h₂ := int_area ((kw_deriv_cont hκ a).mul hu.cont.rexp)
  have h₃ := int_area (hp.cont.mul (kw_deriv_cont hu a))
  erw [← integral_const_mul,← integral_add h₁ h₂,← integral_add (h₁.add h₂) h₃]
  refine Eq.trans ?_ (kw_area hp a)
  apply integral_congr_ae
  filter_upwards [area_mem] with z hz
  have hk := ((hκ z hz).differentiableAt one_ne_zero).hasFDerivAt
  have hv := ((hu z hz).differentiableAt one_ne_zero).hasFDerivAt
  unfold p
  erw [(hk.mul hv.exp).fderiv]
  simp
  ring

/-- **边界源项的共形变分**　设 $`H,u` 在闭盘每点附近为 $`C^1`，令
$`q=He^{u/2}-1`。则对任意 $`a\in\mathbb C` 有
$`2\int_Y q\sigma_a-\int_Y \sigma_a u+2\int_Y DH[V_a]e^{u/2}
+\int_Y q\,Du[V_a]=0`。 -/
theorem kw_line {H u : Scalar} (hH : Test H) (hu : Test u) (a : ℂ) :
    let q := fun z ↦ H z * exp (u z / 2) - 1
    2 * (∫ z, q z * kwRate a z ∂ds) - (∫ z, kwRate a z * u z ∂ds) +
      2 * (∫ z, fderiv ℝ H z (kwField a z) * exp (u z / 2) ∂ds) +
      (∫ z, q z * fderiv ℝ u z (kwField a z) ∂ds) = 0 := by
  intro q
  have hq : Test q := fun z hz ↦
    ((hH z hz).mul ((hu z hz).div_const 2).exp).sub contDiffAt_const
  have hc : Continuous (kwRate a) := by unfold kwRate; fun_prop
  have hd := kw_arc (f := fun z ↦ 2 * q z - u z)
    (fun z hz ↦ (contDiffAt_const.mul (hq z hz)).sub (hu z hz)) a
  have h₁ := (int_ds (hq.trace.mul hc.continuousOn)).const_mul 2
  have h₂ := int_ds (hc.continuousOn.mul hu.trace)
  have h₃ := (int_ds (((kw_deriv_cont hH a).mono sphere_subset_closedBall).mul
    (hu.trace.div_const 2).rexp)).const_mul 2
  have h₄ := int_ds (hq.trace.mul ((kw_deriv_cont hu a).mono sphere_subset_closedBall))
  erw [← integral_const_mul,← integral_const_mul,← integral_sub h₁ h₂,
    ← integral_add (h₁.sub h₂) h₃,← integral_add ((h₁.sub h₂).add h₃) h₄]
  refine Eq.trans ?_ hd
  apply integral_congr_ae
  filter_upwards [ds_mem.mono fun _ hy ↦ sphere_subset_closedBall hy] with z hz
  have hk := ((hH z hz).differentiableAt one_ne_zero).hasFDerivAt
  have hv := ((hu z hz).differentiableAt one_ne_zero).hasFDerivAt
  have hq' := (hk.mul (hv.mul_const (2:ℝ)⁻¹).exp).sub_const 1
  unfold q
  simp only [div_eq_mul_inv]
  erw [((hq'.const_mul 2).sub hv).fderiv]
  simp
  ring

/-- **圆盘负曲率方程的 Kazdan–Warner 恒等式**　给定圆盘 $`C^1` 弱解
$`u`。设 $`\kappa,H` 在闭盘每点附近为 $`C^1`，且 $`\kappa=|K|`
于闭盘、$`H=h` 于边界。任取 $`a\in\mathbb C`，令
$`V_a(z)=\bar a z^2-a`。则
$`\int_D D\kappa[V_a]e^u\,dA=2\int_Y DH[V_a]e^{u/2}\,ds`。 -/
theorem Solution.kazdan_warner (s : Solution) {κ H : Scalar} (hκ : Test κ) (hH : Test H)
    (hK : ∀ x ∈ X, |s.K x| = κ x) (hh : EqOn s.h H Y) (a : ℂ) :
    (∫ z, fderiv ℝ κ z (kwField a z) * exp (s.u z) ∂area) =
      2 * ∫ z, fderiv ℝ H z (kwField a z) * exp (s.u z / 2) ∂ds := by
  let p := fun z ↦ κ z * exp (s.u z)
  let q := fun z ↦ H z * exp (s.u z / 2) - 1
  have hp : Test p := fun z hz ↦ (hκ z hz).mul (s.reg z hz).exp
  have hq : Test q := fun z hz ↦
    ((hH z hz).mul ((s.reg z hz).div_const 2).exp).sub contDiffAt_const
  have hA : EqOn (density s.K s.u) p X := fun z hz ↦
    congrArg (· * exp (s.u z)) (hK z hz)
  have hB : EqOn (fun z ↦ lineDensity s.h s.u z - 1) q Y := fun z hz ↦
    congrArg (fun b ↦ b * exp (s.u z / 2) - 1) (hh hz)
  have hd := s.kw_stationary hp hq hA hB a
  have ht : Test (kwRate a) := fun _ _ ↦ (innerSL ℝ ((2:ℝ) • a)).contDiff.contDiffAt
  have hw := s.weak _ ht
  have heA : (∫ z, density s.K s.u z * kwRate a z ∂area) =
      ∫ z, p z * kwRate a z ∂area :=
    integral_congr_ae (area_mem.mono fun z hz ↦ congrArg (· * kwRate a z) (hA hz))
  have heB : (∫ z, (lineDensity s.h s.u z - 1) * kwRate a z ∂ds) =
      ∫ z, q z * kwRate a z ∂ds :=
    integral_congr_ae (ds_mem.mono fun z hz ↦ congrArg (· * kwRate a z) (hB hz))
  rw [kw_linear_flux s.reg,heA,heB] at hw
  have h₁ := kw_density hκ s.reg a
  have h₂ := kw_line hH s.reg a
  dsimp only [p,q] at hd hw h₁ h₂
  linarith only [hd,hw,h₁,h₂]

/-- **常高斯曲率下的边界变分约束**　给定圆盘 $`C^1` 弱解 $`u`，
$`K\equiv-t` 于闭盘，$`t\in\mathbb R`。若 $`H` 在闭盘每点附近为 $`C^1`，
且 $`H=h` 于边界，则任取 $`a\in\mathbb C`，
$`\int_Y DH[V_a]e^{u/2}\,ds=0`。 -/
theorem Solution.kw_constant (s : Solution) {H : Scalar} (hH : Test H)
    {t : ℝ} (hK : ∀ x ∈ X, s.K x = -t) (hh : EqOn s.h H Y) (a : ℂ) :
    (∫ z, fderiv ℝ H z (kwField a z) * exp (s.u z / 2) ∂ds) = 0 := by
  have he := s.kazdan_warner (κ := fun _ ↦ |t|) (fun _ _ ↦ contDiffAt_const) hH
    (fun z hz ↦ by rw [hK z hz,abs_neg]) hh a
  simpa [eq_comm] using he

end GeometricAnalysis.NegativeLiouville
end
