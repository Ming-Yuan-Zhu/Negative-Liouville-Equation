module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitIndex
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Capacity
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 去点圆盘上的 Jacobi 函数与稳定性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **去点圆盘上的有界正 Jacobi 函数**　取 $`q\in\mathbb C,\kappa,\rho,L\in\mathbb R`，
$`v,g:\mathbb C\to\mathbb R`。在 $`X\setminus\{q\}` 各点附近 $`g` 为 $`C^1` 且
$`1\le g\le L`。对每个闭支集避开 $`q` 的测试函数 $`f`，
$`\int_D\nabla g\cdot\nabla f+2\kappa\int_D e^vgf=\rho\int_Y e^{v/2}gf`。 -/
structure Jacobi (q : ℂ) (κ ρ L : ℝ) (v g : Scalar) : Prop where
  reg : ∀ x ∈ X, x ≠ q → ContDiffAt ℝ 1 g x
  bound : ∀ x ∈ X, x ≠ q → 1 ≤ g x ∧ g x ≤ L
  weak : ∀ f : Scalar, Test f → q ∉ tsupport f →
    (∫ x, inner ℝ (∇ g x) (∇ f x) ∂area) +
      2*κ * (∫ x, exp (v x) * g x * f x ∂area) =
      ρ * (∫ x, exp (v x/2) * g x * f x ∂ds)

variable {q : ℂ} {κ ρ L H : ℝ} {v g η : Scalar}

/-- **Jacobi 测试的梯度恒等式**　若 $`g,\eta` 在 $`x\in\mathbb C` 可微，则
$`|\nabla(g\eta)|^2=\nabla g\cdot\nabla(g\eta^2)+g^2|\nabla\eta|^2` 于 $`x` 成立。 -/
theorem jacobi_product {x : ℂ} (hg : DifferentiableAt ℝ g x) (he : DifferentiableAt ℝ η x) :
    ‖∇ (g * η) x‖^2 = inner ℝ (∇ g x) (∇ ((g * η) * η) x) + g x^2 * ‖∇ η x‖^2 := by
  have h₁ := (hg.hasFDerivAt.mul he.hasFDerivAt).fderiv
  have h₂ := ((hg.mul he).hasFDerivAt.mul he.hasFDerivAt).fderiv
  simp only [gradient,h₂,h₁,Pi.mul_apply,map_add,map_smulₛₗ,conj_trivial,
    norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm]
  ring


/-- **去点测试的乘积**　若 $`g` 在 $`X\setminus\{q\}` 各点附近为 $`C^1`，
$`\eta` 是闭支集避开 $`q` 的测试函数，则 $`g\eta` 为测试函数且
$`\operatorname{supp}(g\eta)\subset\operatorname{supp}\eta`（闭支集）。 -/
theorem away_mul (hg : ∀ x ∈ X, x ≠ q → ContDiffAt ℝ 1 g x)
    (he : Test η) (hz : q ∉ tsupport η) : Test (g * η) ∧ tsupport (g * η) ⊆ tsupport η := by
  refine ⟨?_,tsupport_mul_subset_right⟩
  intro x hx
  by_cases h : x = q
  · subst x
    have hq : q ∉ tsupport (g * η) := fun h ↦ hz (tsupport_mul_subset_right h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hq)
  exact (hg x hx h).mul (he x hx)

/-- **去点权的局部化连续性**　若 $`f` 在 $`X\setminus\{q\}` 上连续，
$`\eta` 为闭支集避开 $`q` 的测试函数，则 $`f\eta^2` 在 $`X` 上连续。 -/
theorem away_cont {f : Scalar} (hf : ContinuousOn f (X \ {q}))
    (he : Test η) (hz : q ∉ tsupport η) :
    ContinuousOn (fun x ↦ f x * η x^2) X := by
  intro x hx
  by_cases h : x = q
  · subst x
    have heq : (fun z ↦ f z * η z^2) =ᶠ[𝓝 q] Function.const ℂ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with z h
      simp [show η z = 0 from h]
    exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
  have hn : ({q} : Set ℂ)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds h
  exact ((hf x ⟨hx,h⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))).mul ((he.cont x hx).pow 2)

/-- **有界 Jacobi 函数的截断误差**　设 $`g` 为上述去点圆盘上的 Jacobi 函数，
$`\eta` 是闭支集避开 $`q` 的测试函数。则
$`\int_D|\nabla(g\eta)|^2+2\kappa\int_D e^v(g\eta)^2
\le\rho\int_Ye^{v/2}(g\eta)^2+L^2\int_D|\nabla\eta|^2`。 -/
theorem Jacobi.error (hg : Jacobi q κ ρ L v g) (he : Test η) (hz : q ∉ tsupport η) :
    (∫ x, ‖∇ (g * η) x‖^2 ∂area) + 2*κ*(∫ x, exp (v x) * (g * η) x^2 ∂area) ≤
    ρ*(∫ x, exp (v x/2) * (g * η) x^2 ∂ds) + L^2*(∫ x, ‖∇ η x‖^2 ∂area) := by
  obtain ⟨hf,hs⟩ := away_mul hg.reg he hz
  have hf' : Test ((g * η) * η) := fun x hx ↦ (hf x hx).mul (he x hx)
  have hw := hg.weak _ hf' (fun h ↦ hz (tsupport_mul_subset_right h))
  have hq := notMem_tsupport_iff_eventuallyEq.mp hz
  let A : Scalar := fun x ↦ inner ℝ (∇ g x) (∇ ((g * η) * η) x)
  have hi : Integrable A area := by
    apply int_area
    intro x hx
    by_cases h : x = q
    · subst x
      have heq : A =ᶠ[𝓝 q] Function.const ℂ 0 := by
        filter_upwards [eventually_eventually_nhds.mpr hq] with z h
        have e : (g * η) * η =ᶠ[𝓝 z] Function.const ℂ 0 := by
          filter_upwards [h] with w hw'
          simp [show η w = 0 from hw']
        unfold A
        rw [e.gradient_eq,gradient_const,inner_zero_right]
        rfl
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
    have hc : ContinuousAt (∇ g) x := (toDual ℝ ℂ).symm.continuous.continuousAt.comp
      ((hg.reg _ hx h).continuousAt_fderiv (by decide))
    exact hc.continuousWithinAt.inner (hf'.grad x hx)
  have hle : (∫ x, ‖∇ (g * η) x‖^2 ∂area) ≤
      (∫ x, A x ∂area) + L^2*(∫ x, ‖∇ η x‖^2 ∂area) := by
    rw [← integral_const_mul,← integral_add hi
      ((int_area (f := fun x ↦ ‖∇ η x‖^2) (he.grad.norm.pow 2)).const_mul _)]
    apply integral_mono_ae (int_area (hf.grad.norm.pow 2)) (hi.add
      ((int_area (he.grad.norm.pow 2)).const_mul _))
    filter_upwards [area_mem] with x hx
    by_cases h : x = q
    · subst x
      have e₁ := (notMem_tsupport_iff_eventuallyEq.mp (show q ∉ tsupport (g * η)
        from fun h ↦ hz (hs h))).gradient_eq
      have e₂ := (notMem_tsupport_iff_eventuallyEq.mp (show q ∉ tsupport ((g * η) * η)
        from fun h ↦ hz (tsupport_mul_subset_right h))).gradient_eq
      change ‖∇ (g * η) q‖^2 ≤ A q + L^2*‖∇ η q‖^2
      unfold A
      rw [e₁,e₂,hq.gradient_eq]
      simp
    change ‖∇ (g * η) x‖^2 ≤ A x + L^2*‖∇ η x‖^2
    rw [jacobi_product ((hg.reg x hx h).differentiableAt one_ne_zero)
      ((he x hx).differentiableAt one_ne_zero)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (hg.bound x hx h).1) (hg.bound x hx h).2 2) (sq_nonneg _))
  have heq (c : Scalar) : (fun x ↦ c x * g x * ((g * η) * η) x) =
      (fun x ↦ c x * (g * η) x^2) := by
    ext x
    simp only [Pi.mul_apply]
    ring
  rw [heq (fun x ↦ exp (v x)),heq (fun x ↦ exp (v x/2))] at hw
  unfold A at hle
  linarith only [hle,hw]

/-- **稳定区域内的两种加权质量界**　设 $`g` 为去点圆盘上的 Jacobi 函数，
$`\kappa>0,0\le\rho<H`。若测试函数 $`\eta` 的闭支集避开 $`q` 且
$`Q_{\kappa,H,v}(g\eta)\ge0`，记 $`E=L^2\int_D|\nabla\eta|^2`，则
$`\int_D e^v(g\eta)^2\le(\rho E/(H-\rho)+E)/(2\kappa)`，
$`\int_Y e^{v/2}(g\eta)^2\le E/(H-\rho)`。 -/
theorem Jacobi.masses (hg : Jacobi q κ ρ L v g) (hk : 0 < κ)
    (hr : 0 ≤ ρ) (hh : ρ < H) (he : Test η) (hz : q ∉ tsupport η)
    (hs : 0 ≤ frozenQ κ H v (g * η)) :
    let E := L^2 * ∫ x, ‖∇ η x‖ ^ 2 ∂area
    (∫ x, exp (v x) * (g * η) x^2 ∂area) ≤ (ρ * (E / (H-ρ)) + E)/(2*κ) ∧
    (∫ x, exp (v x/2) * (g * η) x^2 ∂ds) ≤ E / (H-ρ) := by
  intro E
  have h := hg.error he hz
  have heq (μ : Measure ℂ) (a : ℝ) (f : Scalar) :
      (∫ x, a * f x * (g * η) x^2 ∂μ) = a * ∫ x, f x * (g * η) x^2 ∂μ := by
    simp only [mul_assoc,integral_const_mul]
  unfold frozenQ at hs
  rw [heq area (2*κ) (fun x ↦ exp (v x)), heq ds H (fun x ↦ exp (v x/2))] at hs
  have hb : (∫ x, exp (v x/2) * (g * η) x^2 ∂ds) ≤ E / (H-ρ) := by
    rw [le_div_iff₀ (sub_pos.mpr hh)]
    unfold E
    linarith only [h,hs]
  refine ⟨(le_div_iff₀ (by positivity : 0 < 2*κ)).mpr ?_,hb⟩
  have hn : 0 ≤ ∫ x, ‖∇ (g * η) x‖ ^ 2 ∂area := integral_nonneg fun _ ↦ sq_nonneg _
  unfold E at *
  linarith only [hn,h,mul_le_mul_of_nonneg_left hb hr]


end GeometricAnalysis.NegativeLiouville
end
