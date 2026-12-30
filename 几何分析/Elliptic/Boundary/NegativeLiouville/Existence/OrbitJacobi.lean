module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Base
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.InitialIntegral
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 常系数基准解的 Jacobi 方程与逆因子变分
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c t : ℝ} {q ψ : Scalar} {z : ℂ}

/-- **逆因子变分的内部恒等式**　若 $`q,\psi` 在 $`z\in\mathbb C` 处为 $`C^2` 且
$`q\Delta q-|\nabla q|^2=-t` 于 $`z`，则 $`w=q\psi` 在该点满足
$`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=q^2\Delta\psi-2t\psi`。 -/
theorem orbit_jacobi_interior (hq : ContDiffAt ℝ 2 q z) (hψ : ContDiffAt ℝ 2 ψ z)
    (he : q z * Δ q z - ‖∇ q z‖^2 = -t) :
    (q*ψ) z * Δ q z + q z * Δ (q*ψ) z - 2 * ⟪∇ q z,∇ (q*ψ) z⟫_ℝ =
      (q z)^2 * Δ ψ z - 2*t*ψ z := by
  rw [show q*ψ = fun y ↦ q y * ψ y from rfl,hq.laplacian_fun_mul hψ,
    TauCeti.gradient_fun_mul (hq.differentiableAt (by decide)) (hψ.differentiableAt (by decide)),
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  linarith only [congrArg (fun x ↦ x * ψ z) he]

/-- **逆因子变分的外法向恒等式**　若 $`q,\psi` 在 $`z\in\mathbb C` 处实可微且
$`q(z)-Dq(z)[z]=c`，则 $`w=q\psi` 满足
$`w(z)-Dw(z)[z]=c\psi(z)-q(z)D\psi(z)[z]`。 -/
theorem orbit_jacobi_normal (hq : DifferentiableAt ℝ q z) (hψ : DifferentiableAt ℝ ψ z)
    (he : q z - fderiv ℝ q z z = c) :
    (q*ψ) z - fderiv ℝ (q*ψ) z z = c*ψ z - q z*fderiv ℝ ψ z z := by
  rw [show q*ψ = fun y ↦ q y * ψ y from rfl,fderiv_fun_mul hq hψ,← he]
  change q z * ψ z - (q z * fderiv ℝ ψ z z + ψ z * fderiv ℝ q z z) = _
  ring

/-- **常系数径向解的 Jacobi 方程等价变换**　设 $`c<a<2c`，
$`t=2ac-a^2,\;q=q_{t,c}`。若 $`\psi` 在闭盘各点附近为 $`C^1` 且在开盘光滑，
则 $`\Delta\psi=2t\psi/q^2` 于盘内、$`\partial_\nu\psi=c\psi/q` 于圆周，当且仅当
$`w=q\psi` 满足 $`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0`
于盘内、$`w-\partial_\nu w=0` 于圆周。 -/
theorem orbit_jacobi_iff (hca : c < a) (hac : a < 2*c)
    (hψ : Test ψ) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z) :
    let q := baseFactor (2*a*c-a^2) c
    let w := q*ψ
    ((∀ z ∈ ball (0:ℂ) 1, Δ ψ z = 2*(2*a*c-a^2)*ψ z / (q z)^2) ∧
      (∀ z ∈ Y, fderiv ℝ ψ z z = c*ψ z / q z)) ↔
    ((∀ z ∈ ball (0:ℂ) 1, w z * Δ q z + q z * Δ w z - 2 * ⟪∇ q z,∇ w z⟫_ℝ = 0) ∧
      (∀ z ∈ Y, w z - fderiv ℝ w z z = 0)) := by
  intro q w
  obtain ⟨hc,ht,hd,_,_⟩ := initial_parameters hca hac
  have hp (z : ℂ) (hz : z ∈ X) : 0 < q z :=
    (baseFactor_pos ht.le hc hd hz).1.trans_le (baseFactor_pos ht.le hc hd hz).2
  have hq (z : ℂ) : ContDiffAt ℝ 2 q z := (baseFactor_jet _ _ z).1.of_le (by simp)
  refine and_congr (forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_)
    (forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_)
  · have he : q z * Δ q z - ‖∇ q z‖^2 = -(2*a*c-a^2) := by
      unfold q
      rw [(baseFactor_jet _ _ z).2.1,(baseFactor_jet _ _ z).2.2,norm_smul,
        mul_pow,Real.norm_eq_abs,sq_abs,baseFactor]
      nlinarith only [sq_sqrt (sub_nonneg.mpr hd.le)]
    unfold w
    rw [orbit_jacobi_interior (hq z) ((hi z hz).of_le (by simp)) he,
      eq_div_iff (pow_ne_zero 2 (hp z (ball_subset_closedBall hz)).ne'),
      sub_eq_zero,mul_comm (Δ ψ z)]
  · have he : q z - fderiv ℝ q z z = c := by
      unfold q
      rw [← inner_gradient_left,(baseFactor_jet _ _ z).2.1,real_inner_smul_left,
        real_inner_self_eq_norm_sq,baseFactor,mem_sphere_zero_iff_norm.mp hz]
      ring
    have hx := sphere_subset_closedBall hz
    unfold w
    rw [orbit_jacobi_normal ((hq z).differentiableAt (by decide))
      ((hψ z hx).differentiableAt one_ne_zero) he,
      eq_div_iff (hp z hx).ne',sub_eq_zero,mul_comm (fderiv ℝ ψ z z),eq_comm]

/-- **基准解的线性化平移方向**　设 $`c<a<2c`，$`t=2ac-a^2,\;q=q_{t,c}`。
对每个 $`b\in\mathbb C`，$`\psi_b(z)=\langle b,z\rangle/q(z)` 在闭盘各点附近为
$`C^1`，在开盘光滑，满足 $`\Delta\psi_b=2t\psi_b/q^2` 于盘内以及
$`\partial_\nu\psi_b=c\psi_b/q` 于圆周。 -/
theorem orbit_jacobi_mode (hca : c < a) (hac : a < 2*c) (b : ℂ) :
    let q := baseFactor (2*a*c-a^2) c
    let ψ := fun z ↦ ⟪b,z⟫_ℝ / q z
    Test ψ ∧ (∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z) ∧
      (∀ z ∈ ball (0:ℂ) 1, Δ ψ z = 2*(2*a*c-a^2)*ψ z / (q z)^2) ∧
      (∀ z ∈ Y, fderiv ℝ ψ z z = c*ψ z / q z) := by
  intro q ψ
  obtain ⟨hc,ht,hd,_,_⟩ := initial_parameters hca hac
  have hp (z : ℂ) (hz : z ∈ X) : 0 < q z :=
    (baseFactor_pos ht.le hc hd hz).1.trans_le (baseFactor_pos ht.le hc hd hz).2
  have hq (z : ℂ) : ContDiffAt ℝ ∞ q z := (baseFactor_jet _ _ z).1
  let L := innerSL ℝ b
  have hψ (z : ℂ) (hz : z ∈ X) : ContDiffAt ℝ ∞ ψ z :=
    L.contDiff.contDiffAt.div (hq z) (hp z hz).ne'
  have hr : Test ψ := fun z hz ↦ (hψ z hz).of_le (by simp)
  have hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z :=
    fun z hz ↦ hψ z (ball_subset_closedBall hz)
  refine ⟨hr,hi,(orbit_jacobi_iff hca hac hr hi).mpr ?_⟩
  have hw (z : ℂ) (hz : z ∈ X) : q*ψ =ᶠ[𝓝 z] (L : ℂ → ℝ) := by
    filter_upwards [((hq z).continuousAt.eventually_ne (hp z hz).ne')] with y hy
    change q y * (⟪b,y⟫_ℝ / q y) = ⟪b,y⟫_ℝ
    exact mul_div_cancel₀ _ hy
  change (∀ z ∈ ball (0:ℂ) 1, (q*ψ) z * Δ q z + q z * Δ (q*ψ) z -
    2 * ⟪∇ q z,∇ (q*ψ) z⟫_ℝ = 0) ∧ (∀ z ∈ Y, (q*ψ) z - fderiv ℝ (q*ψ) z z = 0)
  constructor
  · intro z hz
    have he := hw z (ball_subset_closedBall hz)
    have hg : ∇ (q*ψ) z = b := by
      rw [← show ∇ (L : ℂ → ℝ) z = b from TauCeti.gradient_inner_const_left _ _]
      simp only [gradient,he.fderiv_eq]
    rw [he.eq_of_nhds,(laplacian_congr_nhds he).eq_of_nhds,L.laplacian,hg]
    unfold q
    rw [(baseFactor_jet _ _ z).2.1,(baseFactor_jet _ _ z).2.2,
      real_inner_smul_left,real_inner_comm b z,Pi.zero_apply]
    change ⟪b,z⟫_ℝ * _ + _ - _ = _
    ring
  · intro z hz
    have he := hw z (sphere_subset_closedBall hz)
    rw [he.eq_of_nhds,he.fderiv_eq,L.fderiv,sub_self]

end GeometricAnalysis.NegativeLiouville
end
