module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneral
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PulledEquation
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option doc.verso true

/-!
# 超临界峰极限的调和权面积边长比
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian
variable {F : ℂ → ℂ} {q : ℂ} {κ b c : ℝ} {v g W : Scalar}

/-- **常边值势与调和权的格林恒等式**　若 $`g,W` 在闭盘每点附近为 $`C^2`，
$`g` 在开盘调和，且 $`W` 在圆周上几乎处处等于常数 $`c`，则
$`\int_D g\Delta W\,dA=\int_Y g\partial_\nu W\,ds`。 -/
theorem kw_weight_green (hW : ∀ z ∈ X, ContDiffAt ℝ 2 W z)
    (hc : ∀ᵐ z ∂ds, W z = c)
    (hg : ∀ z ∈ X, ContDiffAt ℝ 2 g z) (hh : HarmonicOnNhd g (ball (0:ℂ) 1)) :
    (∫ z, g z * Δ W z ∂area) = ∫ z, g z * fderiv ℝ W z z ∂ds := by
  have hw : Test (fun z ↦ -c + W z) := fun z hz ↦
    contDiffAt_const.add ((hW z hz).of_le (by decide))
  have ht : Test g := fun z hz ↦ (hg z hz).of_le (by decide)
  have hd : ∀ᵐ z ∂area, z ∈ ball (0:ℂ) 1 := ae_restrict_mem measurableSet_ball
  have h₁ := disk_transpose hw hg
  have h₂ := disk_transpose ht hW
  have ha : (∫ z, (-c+W z)*Δ g z ∂area) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hd] with z hz
    rw [show Δ g z = 0 from (hh z hz).2.eq_of_nhds,mul_zero]
    rfl
  have hb : (∫ z, (-c+W z)*inner ℝ (∇ g z) z ∂ds) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hc] with z hz
    rw [hz,neg_add_cancel,zero_mul]
    rfl
  rw [ha,hb,sub_zero] at h₁
  simp only [TauCeti.gradient_const_add] at h₁
  simp only [inner_gradient_left (f := W)] at h₂
  exact (sub_eq_zero.mp (h₂.symm.trans ((integral_congr_ae (μ := area)
    (.of_forall fun z ↦ real_inner_comm (∇ W z) (∇ g z))).trans h₁))).symm

/-- **有限边长展开的调和权面积边长比**　设 $`e^v|dz|^2` 具有系数
$`\kappa,b`、边界模 $`c` 的去点展开 $`F`，且 $`e^{v/2}\in L^1(Y)`。
若实函数 $`g` 在闭盘各点附近为 $`C^2`、在开盘调和，则
$`(b+\sqrt{b^2-\kappa})\int_D ge^v\,dA=\int_Y ge^{v/2}\,ds`。 -/
theorem Developing.kw_weighted_ratio (d : Developing q κ b c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds)
    (hg : ∀ z ∈ X, ContDiffAt ℝ 2 g z) (hh : HarmonicOnNhd g (ball (0:ℂ) 1)) :
    (b+√(b^2-κ))*(∫ z, g z * exp (v z) ∂area) = ∫ z, g z * exp (v z / 2) ∂ds := by
  obtain ⟨G,hG,hb,_,he⟩ := d.extend hl
  let W := kwPotential G
  have hW : ∀ x ∈ X, ContDiffAt ℝ 2 W x :=
    fun x hx ↦ (kw_potential_laplacian (hG x hx) (hb x hx)).1
  have hc : ∀ᵐ z ∂ds, W z = -log (1-c^2) := by
    filter_upwards [ds_mem,ds_ae_ne q] with z hz hn
    unfold W kwPotential
    rw [(he z (sphere_subset_closedBall hz) hn).eq_of_nhds,d.circle z hz hn]
  have hw := kw_weight_green hW hc hg hh
  have hy : (∫ z, g z * fderiv ℝ W z z ∂ds) =
      √κ*c*(∫ z, g z * exp (v z / 2) ∂ds) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem,ds_ae_ne q] with z hz hn
    have hw' : W =ᶠ[𝓝 z] kwPotential F := by
      filter_upwards [he z (sphere_subset_closedBall hz) hn] with x hx
      simp only [W,kwPotential,hx]
    rw [hw'.fderiv_eq,d.kw_normal hz hn,mul_left_comm]
  have hx : (∫ z, g z * Δ W z ∂area) = κ*(∫ z, g z * exp (v z) ∂area) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [area_mem,ae_restrict_of_ae (volume.ae_ne q)] with z hz hn
    rw [(kw_potential_laplacian (hG z hz) (hb z hz)).2,
      (he z hz hn).deriv_eq,(he z hz hn).eq_of_nhds,mul_left_comm κ,d.metric z hz hn]
  rw [hy,hx] at hw
  have hk := d.pos
  have hc := d.radius
  have hs : √(b^2-κ) = √κ*(1-c^2)/(2*c) := by
    have h₀ : 0 < 1-c^2 := by nlinarith [d.small]
    have h₁ : b^2-κ = (√κ*(1-c^2)/(2*c))^2 := by
      rw [d.curvature,div_pow,div_pow,mul_pow,mul_pow (√κ),sq_sqrt hk.le]
      field_simp
      ring
    rw [h₁,sqrt_sq (by positivity)]
  have h₁ : √κ*c*(b+√(b^2-κ)) = κ := by
    rw [hs,d.curvature]
    field_simp
    nlinarith [sq_sqrt hk.le]
  apply (mul_right_inj' (show √κ*c ≠ 0 by positivity)).mp
  rw [← mul_assoc,h₁,hw]

/-- **自同构拉回的共形场分量调和**　对 $`|a|<1`、$`y\in\mathbb C`、
实连续线性泛函 $`L:\mathbb C\to\mathbb R`，函数
$`z\mapsto L(V_y(m_a(z)))` 在闭盘各点附近为 $`C^2` 且在开盘调和。 -/
theorem kw_weight_harmonic {a : ℂ} (ha : ‖a‖ < 1) (y : ℂ) (L : ℂ →L[ℝ] ℝ) :
    (∀ z ∈ X, ContDiffAt ℝ 2 (fun w ↦ L (kwField y (mob a w))) z) ∧
    HarmonicOnNhd (fun w ↦ L (kwField y (mob a w))) (ball (0:ℂ) 1) := by
  have hh (z : ℂ) (hz : z ∈ X) :
      HarmonicAt (fun w ↦ L (kwField y (mob a w))) z := by
    have hf : AnalyticAt ℂ (fun w ↦ kwField y (mob a w)) z := by
      unfold kwField mob
      fun_prop (disch := exact mob_den ha hz)
    exact hf.harmonicAt.comp_CLM L
  exact ⟨fun z hz ↦ (hh z hz).1,fun z hz ↦ hh z (ball_subset_closedBall hz)⟩

/-- **超临界峰极限的调和权矩恒等式**　对系数在闭盘及圆周 $`C^1` 收敛到
$`K<0,h>0` 的弱解列，设 $`p\in S_1`，在 $`p` 有去点峰极限 $`v`。
若实函数 $`g` 在闭盘各点附近为 $`C^2`、在开盘调和，则
$`\Phi(p)\int_D ge^v\,dA=\int_Y ge^{v/2}\,ds`，
其中 $`\Phi(p)=h(p)+\sqrt{h(p)^2+K(p)}`。 -/
theorem PeakLimit.kw_weighted_ratio {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {y : ℕ → ℂ}
    (hl : PeakLimit s y p K h v) (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hg : ∀ z ∈ X, ContDiffAt ℝ 2 g z) (hh : HarmonicOnNhd g (ball (0:ℂ) 1)) :
    Phi K h p * (∫ z, g z * exp (v z) ∂area) = ∫ z, g z * exp (v z / 2) ∂ds := by
  obtain ⟨r,L,hr,hL⟩ := supercritical_local_bound cv hp
  have hk := cv.neg p hp.1.1
  have hs : √|K p| < h p := by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp.2.2
  obtain ⟨_,_,d⟩ := hl.development hp.2.1 hk hs
  have hi := (hl.length_of_local hr (C := L) (hL.mono fun _ h ↦ h.2)).1
  have he := d.kw_weighted_ratio hi hg hh
  rw [abs_of_neg hk,sub_neg_eq_add] at he
  exact he

/-- **超临界峰极限的自同构共形场矩恒等式**　对系数在闭盘及圆周 $`C^1` 收敛到
$`K<0,h>0` 的弱解列，设 $`p\in S_1`，在 $`p` 有去点峰极限 $`v`。
对 $`|a|<1`、$`w\in\mathbb C`、实连续线性泛函 $`L:\mathbb C\to\mathbb R` 有
$`\Phi(p)\int_D L(V_w(m_a(z)))e^v\,dA=\int_Y L(V_w(m_a(z)))e^{v/2}\,ds`。 -/
theorem PeakLimit.kw_weighted_field {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {y : ℕ → ℂ}
    (hl : PeakLimit s y p K h v) (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    {a : ℂ} (ha : ‖a‖ < 1) (w : ℂ) (L : ℂ →L[ℝ] ℝ) :
    Phi K h p * (∫ z, L (kwField w (mob a z)) * exp (v z) ∂area) =
      ∫ z, L (kwField w (mob a z)) * exp (v z / 2) ∂ds :=
  hl.kw_weighted_ratio cv hp (kw_weight_harmonic ha w L).1 (kw_weight_harmonic ha w L).2

end GeometricAnalysis.NegativeLiouville
end
