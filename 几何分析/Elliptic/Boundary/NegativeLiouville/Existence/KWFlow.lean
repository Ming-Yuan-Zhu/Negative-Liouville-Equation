module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusArea
public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusArc
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option doc.verso true

/-!
# 圆盘 Möbius 自同构的无穷小变换
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- 圆盘共形向量场 $`V_a(z)=\overline{a}z^2-a`。 -/
@[expose] def kwField (a z : ℂ) : ℂ := star a * z ^ 2 - a

/-- 共形伸缩率 $`\sigma_a(z)=2\langle a,z\rangle`。 -/
@[expose] def kwRate (a z : ℂ) : ℝ := inner ℝ ((2 : ℝ) • a) z

/-- **自同构参数的局部范围**　任取 $`a\in\mathbb C`，充分接近零的实数
$`t` 满足 $`|ta|<1`。 -/
theorem kw_small (a : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ < 1 := by
  have h : Continuous (fun t : ℝ ↦ ‖t • a‖) := by fun_prop
  exact h.continuousAt.eventually (gt_mem_nhds (by simp))

/-- **自同构的初速度**　对 $`a,z\in\mathbb C`，有
$`\left.\frac{d}{dt}m_{ta}(z)\right|_{t=0}=V_a(z)`。 -/
theorem kw_mob_deriv (a z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ mob (t • a) z) (kwField a z) 0 := by
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_sub z
  have h₂ := (((hasDerivAt_id' (0 : ℝ)).smul_const (star a)).mul_const z).const_sub 1
  have he := h₁.div h₂ (by simp)
  simp only [mob,star_smul,star_trivial]
  convert he using 1
  simp [kwField]
  ring

/-- **伸缩因子的初速度**　对 $`a,z\in\mathbb C`，有
$`\left.\frac{d}{dt}J_{ta}(z)\right|_{t=0}=\sigma_a(z)`。 -/
theorem kw_jac_deriv (a z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ jac (t • a) z) (kwRate a z) 0 := by
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).smul_const a).norm_sq.const_sub 1
  have h₂ := (((hasDerivAt_id' (0 : ℝ)).smul_const (star a)).mul_const z).const_sub 1
  have he := h₁.div h₂.norm_sq (by simp)
  simp only [jac,star_smul,star_trivial]
  convert he using 1
  simp [kwRate,Complex.inner]
  ring

/-- **变换权函数的联合正则性**　设 $`p,q` 在闭盘每点附近均为 $`C^1`，
$`a\in\mathbb C,\ k\in\mathbb N`。则 $`p(z)J_{ta}(z)^k q(m_{ta}(z))`
在 $`\{(t,z)\in\mathbb R\times X:|ta|<1\}` 上为 $`C^1`。 -/
theorem kw_joint {p q : Scalar} (hp : Test p) (hq : Test q) (a : ℂ) (k : ℕ) :
    ContDiffOn ℝ 1 (Function.uncurry
      (fun (t : ℝ) z ↦ p z * (jac (t • a) z ^ k * q (mob (t • a) z))))
      ({t : ℝ | ‖t • a‖ < 1} ×ˢ X) := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  have hb := mob_den ht hz
  have hd : ContDiffAt ℝ 1 (fun x : ℝ × ℂ ↦ 1 - star (x.1 • a) * x.2) (t,z) := by
    simp only [star_smul,star_trivial]
    fun_prop
  have hN : ContDiffAt ℝ 1 (fun x : ℝ × ℂ ↦ x.1 • a) (t,z) := by fun_prop
  have hm : ContDiffAt ℝ 1 (fun x : ℝ × ℂ ↦ mob (x.1 • a) x.2) (t,z) := by
    have ht' : ContDiffAt ℝ 1 (fun x : ℝ × ℂ ↦ x.2 - x.1 • a) (t,z) := by fun_prop
    simp only [mob, div_eq_mul_inv]
    exact ht'.mul (hd.inv hb)
  have hj : ContDiffAt ℝ 1 (fun x : ℝ × ℂ ↦ jac (x.1 • a) x.2) (t,z) :=
    ((contDiffAt_const (c := (1:ℝ))).sub (hN.norm_sq ℝ)).div
      (hd.norm_sq ℝ) (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))
  exact (((hp z hz).comp (t,z) contDiffAt_snd).mul
    ((hj.pow k).mul ((hq _ (mob_X ht hz)).comp (t,z) hm))).contDiffWithinAt

/-- **共形变换下的积分求导**　设有限正测度 $`\mu` 集中于闭圆盘 $`X`，
$`p,q` 在 $`X` 每点附近均为 $`C^1`，$`a\in\mathbb C,\ k\in\mathbb N`。则
$`\left.\frac{d}{dt}\int_X pJ_{ta}^k(q\circ m_{ta})\,d\mu\right|_{0}
=\int_X p(k\sigma_a q+Dq[V_a])\,d\mu`。 -/
theorem kw_integral_deriv {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : ∀ᵐ z ∂μ, z ∈ X)
    {p q : Scalar} (hp : Test p) (hq : Test q) (a : ℂ) (k : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ∫ z, p z * (jac (t • a) z ^ k * q (mob (t • a) z)) ∂μ)
      (∫ z, p z * (k * kwRate a z * q z + fderiv ℝ q z (kwField a z)) ∂μ) 0 := by
  let F := fun (t : ℝ) z ↦ p z * (jac (t • a) z ^ k * q (mob (t • a) z))
  let U := {t : ℝ | ‖t • a‖ < 1}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hr := Measure.restrict_eq_self_of_ae_mem hμ
  have hf : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ X) := kw_joint hp hq a k
  have he := hasFDerivAt_integral_of_contDiffOn (x₀ := (0:ℝ)) (f := F) (u := U)
    (kw_small a) (isCompact_closedBall (0 : ℂ) 1) (measure_ne_top μ X) Subset.rfl hf
  have hf' : ContDiffOn ℝ (0+1) (Function.uncurry F) (U ×ˢ X) := by simpa using hf
  have hc : ContinuousOn (fun z ↦ fderiv ℝ (fun t ↦ F t z) 0) X :=
    (ContDiffOn.fderiv_left (f := F) (n := 0) (s := X) hu hf').continuousOn.comp
      (show Continuous (fun z : ℂ ↦ ((0:ℝ),z)) by fun_prop).continuousOn
      (fun _ hz ↦ ⟨(kw_small a).self_of_nhds,hz⟩)
  have hi := hc.integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
  unfold IntegrableOn at hi
  rw [hr] at hi he
  have h := he.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [hμ] with z hz
  have hD : DifferentiableAt ℝ q (mob ((0:ℝ) • a) z) := by
    simpa [mob] using (hq _ hz).differentiableAt one_ne_zero
  have hq' := hD.hasFDerivAt.comp_hasDerivAt 0 (kw_mob_deriv a z)
  have hp' := (((kw_jac_deriv a z).fun_pow k).mul hq').const_mul (p z)
  have hf'' : HasDerivAt (fun t ↦ F t z)
      (p z * (k * kwRate a z * q z + fderiv ℝ q z (kwField a z))) 0 := by
    simpa [Function.comp_def, F, mob, jac] using hp'
  exact hf''.unique hf''.differentiableAt.hasFDerivAt.hasDerivAt

end GeometricAnalysis.NegativeLiouville
end
