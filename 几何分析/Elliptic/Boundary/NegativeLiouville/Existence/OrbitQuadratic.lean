module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.InteriorStress
import «几何分析».DiskAnalysis.ComplexDerivatives

set_option doc.verso true

/-!
# 零应力反指数的闭盘二次函数表示
-/

public noncomputable section

open Metric Real Set InnerProductSpace
open scoped Topology ContDiff Laplacian Gradient ComplexConjugate
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

variable {q : Scalar}

/-- **零应力的中心展开式**　设 $`q:\mathbb C\to\mathbb R` 在闭单位圆盘连续，
在开盘内严格正且光滑，且 $`q_{zz}/q=0` 于开盘。则对 $`|z|\le 1` 有
$`q(z)=\tfrac14\Delta q(0)|z|^2+\langle\nabla q(0),z\rangle+q(0)`。 -/
theorem stress_quadratic_expansion (hc : ContinuousOn q X)
    (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < q z)
    (hs : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ q z)
    (ht : ∀ z ∈ ball (0:ℂ) 1, stressCoeff (liftReal q) z = 0) :
    ∀ z ∈ X, q z = Δ q 0 / 4 * ‖z‖^2 + inner ℝ (∇ q 0) z + q 0 := by
  have h₀ := hs 0 (mem_ball_self one_pos)
  have hsm : ContDiffOn ℝ ∞ (liftReal q) (ball 0 1) :=
    fun z hz ↦ (ConformalCalculus.liftReal_smooth (hs z hz)).contDiffWithinAt
  have hzz (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (dz^[2] (liftReal q)) z = 0 := by
    have hn : liftReal q z ≠ 0 := Complex.ofReal_ne_zero.mpr (hp z hz).ne'
    exact (div_eq_zero_iff.mp (ht z hz)).resolve_right hn
  have hreal (z : ℂ) (_ : z ∈ ball (0:ℂ) 1) : conj (liftReal q z) = liftReal q z :=
    Complex.conj_ofReal _
  have hcl : ContinuousOn (liftReal q) X := Complex.continuous_ofReal.comp_continuousOn hc
  have he : EqOn (liftReal q) (biPoly (biTaylor 2 (liftReal q))) X :=
    (ConformalCalculus.biTaylor_on isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self one_pos) hsm hreal hzz).of_subset_closure hcl
        (biPoly_smooth _).continuous.continuousOn ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
  intro z hz
  have hz' : liftReal q z = liftReal q 0 + dbar (liftReal q) 0 * conj z +
      (dz (liftReal q) 0 * z + dbar (dz (liftReal q)) 0 * z * conj z) := by
    simpa [biPoly,biTaylor,Fin.sum_univ_two,jet] using he hz
  have hm : dbar (dz (liftReal q)) 0 = ↑(Δ q 0) / 4 := dbar_dz_real (h₀.of_le (by simp))
  rw [hm,ConformalCalculus.dbar_liftReal,dz_liftReal (h₀.differentiableAt (by simp))] at hz'
  have he₂ : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  change (liftReal q z).re = _
  rw [hz', Complex.sq_norm, Complex.normSq_apply, Complex.inner]
  simp [he₂,liftReal,ConformalCalculus.liftReal]
  ring

/-- **零应力函数的二次表示**　设 $`q:\mathbb C\to\mathbb R` 在闭单位圆盘连续，
在开盘内严格正且光滑，且 $`q_{zz}/q=0` 于开盘。则存在 $`A,C\in\mathbb R,b\in\mathbb C`，
使对所有 $`|z|\le 1` 有 $`q(z)=A|z|^2+\langle b,z\rangle+C`。 -/
theorem quadratic_of_stress (hc : ContinuousOn q X)
    (hp : ∀ z ∈ ball (0:ℂ) 1, 0 < q z)
    (hs : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ q z)
    (ht : ∀ z ∈ ball (0:ℂ) 1, stressCoeff (liftReal q) z = 0) :
    ∃ A C : ℝ, ∃ b : ℂ, ∀ z ∈ X, q z = A * ‖z‖^2 + inner ℝ b z + C :=
  ⟨Δ q 0 / 4, q 0, ∇ q 0, stress_quadratic_expansion hc hp hs ht⟩

end GeometricAnalysis.NegativeLiouville
end

