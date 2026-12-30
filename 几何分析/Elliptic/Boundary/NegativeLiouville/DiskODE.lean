module

public import TauCeti.Analysis.ODE.Complex.LinearEquation

set_option doc.verso true

/-!
# 单位圆盘上的二阶复线性方程
-/

public noncomputable section
open Metric
namespace GeometricAnalysis.NegativeLiouville

variable {S : ℂ → ℂ}

/-- **圆盘上任意初值的解析解**

设 $`D=B_1(0)\subset\mathbb C`，$`S:\mathbb C\to\mathbb C` 在 $`D` 内全纯。
对任意 $`a,b\in\mathbb C`，存在 $`g:\mathbb C\to\mathbb C` 在 $`D` 内复解析，
满足 $`g(0)=a`，$`g'(0)=b`，且每个 $`z\in D` 都有 $`g''(z)=S(z)g(z)`。 -/
theorem disk_ode_data (hS : DifferentiableOn ℂ S (ball (0:ℂ) 1)) (a b : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (0:ℂ) 1) ∧ g 0 = a ∧ deriv g 0 = b ∧
      ∀ z ∈ ball (0:ℂ) 1, deriv (deriv g) z = S z * g z := by
  let p : Fin 3 → ℂ → ℂ := ![-S, fun _ ↦ 0, fun _ ↦ 1]
  have hp : ∀ i, DifferentiableOn ℂ (p i) (ball (0:ℂ) 1) := by
    intro i
    fin_cases i
    · exact hS.neg
    · exact differentiableOn_const _
    · exact differentiableOn_const _
  have hne : ∀ z ∈ ball (0:ℂ) 1, p (Fin.last 2) z ≠ 0 := fun _ _ ↦ one_ne_zero
  obtain ⟨g,hg,he,hi,_⟩ := TauCeti.exists_analyticOnNhd_ball_sum_iteratedDeriv_eq_zero
    (m := 2) (p := p) hp hne ![a,b]
  refine ⟨g,hg,?_,?_,?_⟩
  · simpa using hi 0
  · simpa using hi 1
  intro z hz
  have h := he z hz
  apply Eq.symm
  apply eq_of_neg_add_eq_zero
  simpa [p,Fin.sum_univ_three,iteratedDeriv_succ] using h

/-- **圆盘上归一化的二阶复线性方程**

设 $`D=B_1(0)\subset\mathbb C`，$`S:\mathbb C\to\mathbb C` 在 $`D` 内全纯。
对任意 $`b\in\mathbb C`，存在 $`g:\mathbb C\to\mathbb C` 在 $`D` 内复解析，
满足 $`g(0)=1`，$`g'(0)=b`，且每个 $`z\in D` 都有 $`g''(z)=S(z)g(z)`。 -/
theorem disk_ode (hS : DifferentiableOn ℂ S (ball (0:ℂ) 1)) (b : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (0:ℂ) 1) ∧ g 0 = 1 ∧ deriv g 0 = b ∧
      ∀ z ∈ ball (0:ℂ) 1, deriv (deriv g) z = S z * g z :=
  disk_ode_data hS 1 b

end GeometricAnalysis.NegativeLiouville
end
