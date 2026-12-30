module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitInterior
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Stress
public import «几何分析».DiskAnalysis.ComplexDerivatives

set_option doc.verso true

/-!
# 开盘内反指数函数的应力系数
-/

public noncomputable section
open Metric Filter Real Set InnerProductSpace
open scoped Topology ContDiff Laplacian Gradient ComplexConjugate
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

abbrev liftReal := ConformalCalculus.liftReal

@[expose] def stressCoeff (w : ℂ → ℂ) (z : ℂ) := dz (dz w) z / w z

/-- **实函数的复导数与梯度**　若 $`f:\mathbb C\to\mathbb R` 在 $`z` 实可微，则
$`\partial_z f(z)=\overline{\nabla f(z)}/2`，其中梯度视为复数。 -/
theorem dz_liftReal {f : Scalar} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (liftReal f) z = conj (∇ f z) / 2 := by
  have he : fderiv ℝ (liftReal f) z = Complex.ofRealCLM.comp (fderiv ℝ f z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have ha : fderiv ℝ f z 1 = (∇ f z).re := by
    rw [← inner_gradient_left]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  have hb : fderiv ℝ f z Complex.I = (∇ f z).im := by
    rw [← inner_gradient_left]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  rw [dz, TauCeti.wirtingerDeriv_apply, he]
  simp only [smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ha, hb]
  rw [show conj (∇ f z) = (↑(∇ f z).re : ℂ) - Complex.I * ↑(∇ f z).im by
    apply Complex.ext <;> simp]
  ring

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **常负曲率的混合导数恒等式**　若 $`v` 在 $`z` 附近 $`C^2`，
$`\Delta v(z)=2\kappa e^{v(z)}`，则 $`w=e^{-v/2}` 在 $`z` 满足
$`ww_{z\bar z}=w_z\overline{w_z}-\kappa/4`。 -/
theorem invFactor_mixed_eq {z : ℂ} {κ : ℝ}
    (hv : ContDiffAt ℝ 2 v z ∧ Δ v z = 2 * κ * exp (v z)) :
    let w := liftReal (invFactor v)
    w z * dbar (dz w) z = dz w z * conj (dz w z) - (↑κ : ℂ)/4 := by
  have h := invFactor_equation (κ := κ) hv.1 (by rw [hv.2]; ring)
  have hf : ContDiffAt ℝ 2 (invFactor v) z := (hv.1.neg.div_const 2).exp
  have hm : dbar (dz (liftReal (invFactor v))) z = ↑(Δ (invFactor v) z) / 4 :=
    dbar_dz_real hf
  dsimp only
  rw [hm, Complex.mul_conj', dz_liftReal (hf.differentiableAt (by simp)), norm_div,
    Complex.norm_conj, Complex.norm_ofNat]
  change (↑(invFactor v z) : ℂ) * _ = _
  have hc := congrArg Complex.ofReal h
  push_cast at hc ⊢
  linear_combination hc / 4

/-- **峰极限反指数的混合导数恒等式**　设 $`v` 是弱解列 $`s_n` 在 $`y_n\to p` 处的
边界峰极限，转置弱式系数为 $`|K(p)|,h(p)`，令 $`w=e^{-v/2}`。则对
$`z\in D=B_1(0)` 有 $`ww_{z\bar z}=w_z\overline{w_z}-|K(p)|/4`。 -/
theorem PeakLimit.invFactor_mixed (hl : PeakLimit s y p K h v)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    let w := liftReal (invFactor v)
    w z * dbar (dz w) z = dz w z * conj (dz w z) - (↑|K p| : ℂ)/4 := by
  exact invFactor_mixed_eq (hl.interior z hz)

/-- **混合导数恒等式推出应力系数全纯**　设 $`\Omega\subseteq\mathbb C` 为开集，
$`w:\mathbb C\to\mathbb C` 在 $`\Omega` 内实光滑且处处非零，$`\kappa\in\mathbb C`
为常数。若 $`ww_{z\bar z}=w_z w_{\bar z}-\kappa` 在 $`\Omega` 上成立，
则 $`w_{zz}/w` 在 $`\Omega` 上全纯。 -/
theorem stressCoeff_holomorphic {Ω : Set ℂ} {w : ℂ → ℂ} {κ : ℂ} (ho : IsOpen Ω)
    (hs : ∀ z ∈ Ω, ContDiffAt ℝ ∞ w z) (hn : ∀ z ∈ Ω, w z ≠ 0)
    (he : ∀ z ∈ Ω, w z * dbar (dz w) z = dz w z * dbar w z - κ) :
    DifferentiableOn ℂ (stressCoeff w) Ω := by
  intro z hz
  have hw := hs z hz
  have hw' := hw.differentiableAt (by simp)
  have hd := (dz_smooth hw).differentiableAt (by simp)
  have hb := (dbar_smooth hw).differentiableAt (by simp)
  have hm := (dbar_smooth (dz_smooth hw)).differentiableAt (by simp)
  have hQ : DifferentiableAt ℝ (stressCoeff w) z := by
    unfold stressCoeff
    simp only [div_eq_mul_inv]
    exact ((dz_smooth (dz_smooth hw)).differentiableAt (by simp)).mul (hw'.inv (hn z hz))
  apply DifferentiableAt.differentiableWithinAt
  apply holomorphicAt_of_dbar hQ
  have ha : (fun x ↦ w x * dbar (dz w) x) =ᶠ[𝓝 z]
      (fun x ↦ dz w x * dbar w x - κ) := (ho.eventually_mem hz).mono he
  have he' := dz_congr ha
  rw [dz_mul hw' hm, dz_sub (hd.fun_mul hb) (differentiableAt_const κ),
    dz_mul hd hb, dz_const, dbar_dz (hw.of_le (by simp)),
    ← dbar_dz ((dz_smooth hw).of_le (by simp))] at he'
  have hprod (x : ℂ) (hx : x ∈ Ω) : stressCoeff w x * w x = dz (dz w) x :=
    div_mul_cancel₀ _ (hn x hx)
  have hu : (fun x ↦ stressCoeff w x * w x) =ᶠ[𝓝 z] dz (dz w) :=
    (ho.eventually_mem hz).mono hprod
  have hu' := dbar_congr hu
  rw [dbar_mul hQ hw'] at hu'
  apply mul_right_cancel₀ (hn z hz)
  apply mul_right_cancel₀ (hn z hz)
  linear_combination he' + w z * hu' - dbar w z * hprod z hz

/-- **峰极限反指数的应力系数全纯**　设 $`v` 是弱解列 $`s_n` 在
$`y_n\to p` 处的边界峰极限，转置弱式系数为 $`|K(p)|,h(p)`。
令 $`w=e^{-v/2}`，则 $`w_{zz}/w` 在开盘 $`D=B_1(0)` 内全纯。 -/
theorem PeakLimit.stress_holomorphic (hl : PeakLimit s y p K h v) :
    DifferentiableOn ℂ (stressCoeff (liftReal (invFactor v))) (ball (0 : ℂ) 1) := by
  refine stressCoeff_holomorphic (κ := (↑|K p| : ℂ)/4) isOpen_ball ?_ ?_ ?_
  · exact fun z hz ↦ ConformalCalculus.liftReal_smooth
      (((hl.interior_smooth z hz).1.neg.div_const 2).exp)
  · exact fun _ _ ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  · intro z hz
    rw [ConformalCalculus.dbar_liftReal]
    exact hl.invFactor_mixed z hz

end GeometricAnalysis.NegativeLiouville
end
