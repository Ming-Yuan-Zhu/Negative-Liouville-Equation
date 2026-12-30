module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitVanish
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitLinearQuadratic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitLinearStress
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitJacobi
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 基准解的经典线性化核
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.ComplexDerivatives
variable {ψ : Scalar} {a c : ℝ}

/-- **径向基准解的线性化核**　若 $`c<a<2c`，$`q=q_{2ac-a^2,c}`，
实函数 $`\psi` 在闭盘各点附近为 $`C^1` 且在开盘光滑，则
$`\Delta\psi=2(2ac-a^2)\psi/q^2` 于开盘、$`\partial_\nu\psi=c\psi/q` 于圆周
当且仅当存在 $`b\in\mathbb C` 使 $`\psi(z)=\langle b,z\rangle/q(z)` 于闭盘。 -/
theorem orbit_jacobi_kernel (hca : c < a) (hac : a < 2*c)
    (hψ : Test ψ) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z) :
    let q := baseFactor (2*a*c-a^2) c
    ((∀ z ∈ ball (0:ℂ) 1, Δ ψ z = 2*(2*a*c-a^2)*ψ z / (q z)^2) ∧
      (∀ z ∈ Y, fderiv ℝ ψ z z = c*ψ z / q z)) ↔
    ∃ b : ℂ, ∀ z ∈ X, ψ z = inner ℝ b z / q z := by
  intro q
  obtain ⟨hc,ht,hd,_,_⟩ := initial_parameters hca hac
  have hq : Test q := fun z _ ↦ (baseFactor_jet _ _ z).1.of_le (by simp)
  have hp (z : ℂ) (hz : z ∈ X) : 0 < q z :=
    (baseFactor_pos ht.le hc hd hz).1.trans_le (baseFactor_pos ht.le hc hd hz).2
  constructor
  · intro h
    let w := q * ψ
    have hw : Test w := fun z hz ↦ (hq _ hz).mul (hψ _ hz)
    have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ ∞ w z :=
      (baseFactor_jet _ _ z).1.mul (hi _ hz)
    obtain ⟨he,hb⟩ := (orbit_jacobi_iff hca hac hψ hi).mp h
    have hu := orbit_weighted_stress_zero hw hq hp hs hb
      (orbit_linear_stress hca hac hs he)
    have hv (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : dz (dz (liftReal w)) z = 0 :=
      (div_eq_zero_iff.mp (hu z hz)).resolve_right
        (Complex.ofReal_ne_zero.mpr (hp z (ball_subset_closedBall hz)).ne')
    obtain ⟨b,hb'⟩ := orbit_linear_quadratic hca hac hw hs hv hb (he 0 (mem_ball_self one_pos))
    refine ⟨b,fun z hz ↦ (eq_div_iff (hp z hz).ne').mpr ?_⟩
    rw [mul_comm]
    exact hb' z hz
  rintro ⟨b,hb⟩
  let v := fun z ↦ inner ℝ b z / q z
  have he : EqOn ψ v X := fun z hz ↦ hb z hz
  obtain ⟨hv,_,hD,hY⟩ := orbit_jacobi_mode hca hac b
  constructor
  · intro z hz
    have hn : ψ =ᶠ[𝓝 z] v := (isOpen_ball.eventually_mem hz).mono fun _ hx ↦
      he (ball_subset_closedBall hx)
    rw [(laplacian_congr_nhds hn).self_of_nhds,hn.self_of_nhds]
    exact hD z hz
  intro z hz
  have hx := sphere_subset_closedBall hz
  have hu := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one z hx
  have hm := fderivWithin_congr' (𝕜 := ℝ) he hx
  rw [((hψ z hx).differentiableAt one_ne_zero).fderivWithin hu,
    ((hv z hx).differentiableAt one_ne_zero).fderivWithin hu] at hm
  rw [hm,he hx]
  exact hY z hz

end GeometricAnalysis.NegativeLiouville
end

