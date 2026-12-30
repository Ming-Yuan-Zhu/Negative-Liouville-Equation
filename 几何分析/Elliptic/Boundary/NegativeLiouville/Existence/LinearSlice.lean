module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitClassification
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitJacobi
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitLinearQuadratic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitLinearStress

set_option doc.verso true

/-!
# 常数据解全轨道上的 Jacobi 场与四点归一化
-/

public noncomputable section
open Metric Real Set InnerProductSpace Filter
open scoped Topology ContDiff Laplacian Gradient
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

variable {a c : ℝ} {ψ : Scalar}

/-- **常数据轨道上 Jacobi 场的二次表示**　设 $`c<a<2c`，$`s` 是
$`K=a^2-2ac`、$`h|_Y=c` 的原弱解。设实函数 $`\psi` 在闭盘各点附近为
$`C^1`，在开盘上光滑，且在开盘满足 $`\Delta\psi=2(2ac-a^2)e^{u_s}\psi`，
在圆周满足 $`\partial_\nu\psi=c e^{u_s/2}\psi`。记 $`q=e^{-u_s/2}`，
则存在 $`A\in\mathbb R,b\in\mathbb C` 使
$`q(z)\psi(z)=A|z|^2+\langle b,z\rangle+A` 于闭盘成立，且
$`A(\Delta q(0)+4q(0))=2\langle\nabla q(0),b\rangle`。 -/
theorem Solution.jacobi_quadratic (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y)
    (hψ : Test ψ) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z)
    (he : ∀ z ∈ ball (0:ℂ) 1, Δ ψ z = 2 * (((2*a*c-a^2)*exp (s.u z))*ψ z))
    (hb : ∀ z ∈ Y, fderiv ℝ ψ z z = (c*exp (s.u z / 2))*ψ z) :
    let q := invFactor s.u
    ∃ A : ℝ, ∃ b : ℂ, (∀ z ∈ X, (q*ψ) z = A*‖z‖^2 + inner ℝ b z + A) ∧
      A * (Δ q 0 + 4*q 0) = 2 * inner ℝ (∇ q 0) b := by
  intro q
  let w := q*ψ
  let t := 2*a*c-a^2
  have ht : 0 < t := (initial_parameters hca hac).2.1
  obtain ⟨hu,_⟩ := s.classical (by rw [hk];exact contDiffOn_const)
    (by intro z hz; rw [hk];unfold t at ht;linarith) (fun _ _ ↦ contDiffAt_const) hh
  obtain ⟨hq,hqi,hqb,hqs⟩ := s.orbit_stress hca hac hk hh
  have hp : ∀ z ∈ X, 0 < q z := fun _ _ ↦ exp_pos _
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : (q z:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hp z (ball_subset_closedBall hz)).ne'
  have hzz (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : dz (dz (liftReal q)) z = 0 :=
    (div_eq_zero_iff.mp (orbit_stress_zero hq hp hqi hqb hqs z hz)).resolve_right (hn z hz)
  have hw : Test w := fun z hz ↦ (hq z hz).mul (hψ z hz)
  have hwi (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ ∞ w z :=
    (hqi z hz).mul (hi z hz)
  have hwe (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
      w z * Δ q z + q z * Δ w z - 2 * inner ℝ (∇ q z) (∇ w z) = 0 := by
    obtain ⟨hr,hΔ⟩ := hu z hz
    rw [hk] at hΔ
    have hq' : q z * Δ q z - ‖∇ q z‖^2 = -t := by
      have hf := invFactor_equation (κ := t) (hr.of_le (by simp)) (by rw [hΔ];unfold t;ring)
      change q z * Δ q z = ‖∇ q z‖^2 - t at hf
      rw [hf];ring
    have hex : (q z)^2 * exp (s.u z) = 1 := by
      unfold q invFactor
      rw [sq,← exp_add,← exp_add,show -s.u z / 2 + -s.u z / 2 + s.u z = 0 by ring,exp_zero]
    unfold w
    rw [orbit_jacobi_interior ((hqi z hz).of_le (by simp))
      ((hi z hz).of_le (by simp)) hq',he z hz]
    unfold t
    linear_combination 2 * (2*a*c-a^2) * ψ z * hex
  have hwb (z : ℂ) (hz : z ∈ Y) : w z - fderiv ℝ w z z = 0 := by
    have hx := sphere_subset_closedBall hz
    unfold w
    rw [orbit_jacobi_normal ((hq z hx).differentiableAt one_ne_zero)
      ((hψ z hx).differentiableAt one_ne_zero) (hqb z hz),hb z hz,invFactor,neg_div,exp_neg]
    field_simp
    ring
  have hs := linear_stress_holomorphic isOpen_ball hqi hwi
    (fun z hz ↦ (hp z (ball_subset_closedBall hz)).ne') hzz hwe
  have hs' := orbit_weighted_stress_zero hw hq hp hwi hwb hs
  obtain ⟨A,C,b,hf⟩ := quadratic_of_dz_dz hw.cont hwi (fun z hz ↦
    (div_eq_zero_iff.mp (hs' z hz)).resolve_right (hn z hz))
  obtain ⟨hg,hl⟩ := orbit_quadratic_jet hw hf
  have hy : (1:ℂ) ∈ Y := mem_sphere_zero_iff_norm.mpr norm_one
  have hx := sphere_subset_closedBall hy
  have h₁ := hwb 1 hy
  rw [← inner_gradient_left,hf 1 hx,hg 1 hx,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_one] at h₁
  have hCA : C = A := by linarith
  subst C
  refine ⟨A,b,hf,?_⟩
  have h₀ : (0:ℂ) ∈ X := mem_closedBall_self zero_le_one
  have hd := hwe 0 (mem_ball_self zero_lt_one)
  rw [hf 0 h₀,hg 0 h₀,hl,norm_zero,inner_zero_right,smul_zero,zero_add] at hd
  linarith only [hd]

/-- **常数据解全轨道上的四点归一化消去 Jacobi 核**　设 $`c<a<2c`，$`s` 是
$`K=a^2-2ac`、$`h|_Y=c` 的原弱解。设实函数 $`\psi` 在闭盘各点附近为
$`C^1`，在开盘光滑，且 $`\Delta\psi=2(2ac-a^2)e^{u_s}\psi` 于开盘、
$`\partial_\nu\psi=c e^{u_s/2}\psi` 于圆周成立。若
$`w=e^{-u_s/2}\psi` 满足 $`w(1)=w(-1),w(i)=w(-i)`，则 $`\psi=0` 于闭盘。 -/
theorem Solution.jacobi_slice (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y)
    (hψ : Test ψ) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ ψ z)
    (he : ∀ z ∈ ball (0:ℂ) 1, Δ ψ z = 2 * (((2*a*c-a^2)*exp (s.u z))*ψ z))
    (hb : ∀ z ∈ Y, fderiv ℝ ψ z z = (c*exp (s.u z / 2))*ψ z)
    (h₁ : (invFactor s.u * ψ) 1 = (invFactor s.u * ψ) (-1))
    (hI : (invFactor s.u * ψ) Complex.I = (invFactor s.u * ψ) (-Complex.I)) :
    ∀ z ∈ X, ψ z = 0 := by
  obtain ⟨A,b,hw,hA⟩ := s.jacobi_quadratic hca hac hk hh hψ hi he hb
  have h₀ : (0:ℂ) ∈ X := mem_closedBall_self zero_le_one
  have hz : b = 0 := by
    rw [hw 1 (mem_closedBall_zero_iff.mpr (by simp)),
      hw (-1) (mem_closedBall_zero_iff.mpr (by simp)),norm_neg,inner_neg_right] at h₁
    rw [hw Complex.I (mem_closedBall_zero_iff.mpr (by simp)),
      hw (-Complex.I) (mem_closedBall_zero_iff.mpr (by simp)),norm_neg,inner_neg_right] at hI
    have hr : inner ℝ b 1 = 0 := by linarith only [h₁]
    have hj : inner ℝ b Complex.I = 0 := by linarith only [hI]
    apply Complex.ext
    · simpa [real_inner_eq_re_inner ℂ,RCLike.inner_apply] using hr
    · simpa [real_inner_eq_re_inner ℂ,RCLike.inner_apply] using hj
  subst b
  obtain ⟨ht,hi',hb',hs⟩ := s.orbit_stress hca hac hk hh
  have hp : ∀ z ∈ X, 0 < invFactor s.u z := fun _ _ ↦ exp_pos _
  have hzz := orbit_stress_zero ht hp hi' hb' hs
  obtain ⟨B,C,d,hq⟩ := quadratic_of_stress ht.cont
    (fun z hz ↦ hp z (ball_subset_closedBall hz)) hi' hzz
  obtain ⟨_,hBC,_⟩ := orbit_quadratic_coefficients s hca hac hk hh hq
  rw [inner_zero_right,(orbit_quadratic_jet ht hq).2,hq 0 h₀,norm_zero,inner_zero_right] at hA
  have ha : A = 0 :=
    (mul_eq_zero.mp (show A * (B+C) = 0 by linarith only [hA])).resolve_right hBC.ne'
  intro z hz
  have hv := hw z hz
  rw [Pi.mul_apply,ha,zero_mul,inner_zero_left,zero_add,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left (hp z hz).ne'

end GeometricAnalysis.NegativeLiouville
end

