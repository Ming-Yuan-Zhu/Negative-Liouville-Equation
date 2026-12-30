module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearSlice

set_option doc.verso true

/-!
# 常数据解沿 Möbius 轨道的 Jacobi 场
-/

public noncomputable section
open Metric Real Set InnerProductSpace Filter
open scoped Topology ContDiff Laplacian Gradient
namespace GeometricAnalysis.NegativeLiouville

variable {a c A C : ℝ} {d : ℂ} {q u : Scalar}

/-- **二次逆因子的盘内拉普拉斯**　若 $`q` 在闭盘每点附近为 $`C^1` 且
$`q(z)=A|z|^2+\langle d,z\rangle+C` 在闭盘上成立，$`A,C\in\mathbb R,d\in\mathbb C`，
则 $`\Delta q(z)=4A` 于整个开盘。 -/
theorem orbit_quadratic_laplacian (ht : Test q)
    (hq : ∀ z ∈ X, q z = A*‖z‖^2 + inner ℝ d z + C)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : Δ q z = 4*A := by
  have hg := (orbit_quadratic_jet ht hq).1
  rw [show 4*A = 2*(2*A) by ring]
  apply scalar_hessian_trace
  apply (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (2*A)).add_const d).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  exact hg y (ball_subset_closedBall hy)

/-- **圆盘共形场的实内积表达**　任取 $`b,z\in\mathbb C`，有
$`V_b(z)=2\langle b,z\rangle z-(|z|^2+1)b`。 -/
theorem kw_field_inner (b z : ℂ) :
    kwField b z = (2 * inner ℝ b z) • z - (‖z‖^2+1 : ℝ) • b := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  apply Complex.ext <;>
    simp [kwField,Complex.real_smul,
      real_inner_eq_re_inner ℂ,RCLike.inner_apply,sq] <;> ring

/-- **共形变分的二次分子**　设 $`u` 在闭盘每点附近为 $`C^1`，且
$`q(z)=e^{-u(z)/2}=A|z|^2+\langle d,z\rangle+C` 在闭盘成立，
$`A,C\in\mathbb R,d\in\mathbb C`。则对一切 $`b\in\mathbb C,z\in X` 有
$`q(z)(Du(z)[V_b(z)]+2\sigma_b(z))=
2\langle d,b\rangle(|z|^2+1)+4(A+C)\langle b,z\rangle`。 -/
theorem kw_invFactor_quadratic (hu : Test u)
    (hq : ∀ z ∈ X, invFactor u z = A*‖z‖^2 + inner ℝ d z + C)
    (b z : ℂ) (hz : z ∈ X) :
    invFactor u z * (kwDir u b z + 2*kwRate b z) =
      (2*inner ℝ d b)*‖z‖^2 + inner ℝ ((4*(A+C)) • b) z + 2*inner ℝ d b := by
  have ht : Test (invFactor u) := fun y hy ↦ ((hu y hy).neg.div_const 2).exp
  have hd := (((hu z hz).differentiableAt one_ne_zero).hasFDerivAt.neg.const_mul (1/2)).exp.fderiv
  rw [← show invFactor u = fun x ↦ exp ((1/2 : ℝ) * (-u) x) by
    ext x; simp only [invFactor,Pi.neg_apply]; ring_nf] at hd
  have he : invFactor u z * kwDir u b z = -2 * inner ℝ (∇ (invFactor u) z) (kwField b z) := by
    rw [inner_gradient_left,hd,kwDir]
    change exp (-u z/2) * fderiv ℝ u z (kwField b z) =
      -2 * (exp ((1/2:ℝ)* -u z) * (1/2 * -fderiv ℝ u z (kwField b z)))
    rw [show (1/2:ℝ)* -u z = -u z/2 by ring]
    ring
  rw [mul_add,he,(orbit_quadratic_jet ht hq).1 z hz,hq z hz,kw_field_inner,kwRate]
  simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm z b]
  ring

/-- **二次分子的线性化恒等式**　设 $`A,C\in\mathbb R,b,d\in\mathbb C`，
$`q,w` 在闭盘每点附近为 $`C^1`，且在闭盘满足
$`q=A|z|^2+\langle d,z\rangle+C`，
$`w=2\langle d,b\rangle(|z|^2+1)+4(A+C)\langle b,z\rangle`。
则在开盘满足 $`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0`，
且在圆周满足 $`w-\partial_\nu w=0`。 -/
theorem kw_quadratic_jacobi_eq {w : Scalar} (b : ℂ) (ht : Test q) (ht' : Test w)
    (hq : ∀ z ∈ X, q z = A*‖z‖^2 + inner ℝ d z + C)
    (hw : ∀ z ∈ X, w z =
      (2*inner ℝ d b)*‖z‖^2 + inner ℝ ((4*(A+C)) • b) z + 2*inner ℝ d b) :
    (∀ z ∈ ball (0:ℂ) 1, w z * Δ q z + q z * Δ w z - 2*inner ℝ (∇ q z) (∇ w z) = 0) ∧
      ∀ z ∈ Y, w z - fderiv ℝ w z z = 0 := by
  have hgw := (orbit_quadratic_jet ht' hw).1
  constructor
  · intro z hz
    have hx := ball_subset_closedBall hz
    rw [orbit_quadratic_laplacian ht hq z hz, orbit_quadratic_laplacian ht' hw z hz,
      (orbit_quadratic_jet ht hq).1 z hx,hgw z hx,hq z hx,hw z hx]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm z b]
    ring
  intro z hz
  have hx := sphere_subset_closedBall hz
  rw [← inner_gradient_left,hgw z hx,hw z hx,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp hz]
  ring

/-- **常数据原解的 Möbius 变分满足 Jacobi 方程**　设 $`c<a<2c`，$`s` 是
$`K=a^2-2ac`、$`h|_Y=c` 的圆盘弱解。对每个 $`b\in\mathbb C`，
存在闭盘各点附近为 $`C^1`、开盘光滑的实函数 $`Z`，在闭盘上
$`Z=Du_s[V_b]+2\sigma_b`，在开盘上
$`\Delta Z=2(2ac-a^2)e^{u_s}Z`，在圆周上
$`\partial_\nu Z=c e^{u_s/2}Z`。 -/
theorem Solution.kw_jacobi (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y) (b : ℂ) :
    ∃ Z : Scalar, Test Z ∧
      (∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z ∧
        Δ Z z = 2*(((2*a*c-a^2)*exp (s.u z))*Z z)) ∧
      (∀ z ∈ Y, fderiv ℝ Z z z = (c*exp (s.u z / 2))*Z z) ∧
      ∀ z ∈ X, Z z = kwDir s.u b z + 2*kwRate b z := by
  let q := invFactor s.u
  let t := 2*a*c-a^2
  have hp (z : ℂ) : 0 < q z := exp_pos _
  obtain ⟨ht,hi,hb,hs⟩ := s.orbit_stress hca hac hk hh
  have hzz := orbit_stress_zero ht (fun z _ ↦ hp z) hi hb hs
  obtain ⟨A,C,d,hq⟩ := quadratic_of_stress ht.cont (fun z _ ↦ hp z) hi hzz
  let w := fun z : ℂ ↦ (2*inner ℝ d b)*‖z‖^2 +
    inner ℝ ((4*(A+C)) • b) z + 2*inner ℝ d b
  let Z := fun z ↦ w z / q z
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).add
      (innerSL ℝ ((4*(A+C)) • b)).contDiff).add contDiff_const
  have hZ : Test Z := fun z hz ↦
    (hw.contDiffAt.of_le (by simp)).div (ht z hz) (hp z).ne'
  have hmul : q*Z = w := funext fun z ↦ mul_div_cancel₀ _ (hp z).ne'
  have hw' : Test w := fun _ _ ↦ hw.contDiffAt.of_le (by simp)
  obtain ⟨hD,hY⟩ := kw_quadratic_jacobi_eq b ht hw' hq (fun _ _ ↦ rfl)
  rw [← hmul] at hD hY
  refine ⟨Z,hZ,?_,?_,?_⟩
  · intro z hz
    have hZi : ContDiffAt ℝ ∞ Z z := hw.contDiffAt.div (hi z hz) (hp z).ne'
    refine ⟨hZi,?_⟩
    have hpos : 0 < t := (initial_parameters hca hac).2.1
    obtain ⟨hu,_⟩ := s.classical (by rw [hk];exact contDiffOn_const)
      (by intro y hy; rw [hk];unfold t at hpos;linarith) (fun _ _ ↦ contDiffAt_const) hh
    obtain ⟨hr,hΔ⟩ := hu z hz
    rw [hk] at hΔ
    have hq' : q z * Δ q z - ‖∇ q z‖^2 = -t := by
      have hf := invFactor_equation (κ := t) (hr.of_le (by simp)) (by rw [hΔ];unfold t;ring)
      change q z * Δ q z = ‖∇ q z‖^2 - t at hf
      rw [hf];ring
    have hex : (q z)^2 * exp (s.u z) = 1 := by
      unfold q invFactor
      rw [sq,← exp_add,← exp_add,show -s.u z / 2 + -s.u z / 2 + s.u z = 0 by ring,exp_zero]
    have he := hD z hz
    rw [orbit_jacobi_interior ((hi z hz).of_le (by simp)) (hZi.of_le (by simp)) hq'] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 (hp z).ne')
    unfold t at he
    linear_combination he - 2 * (2*a*c-a^2) * Z z * hex
  · intro z hz
    have hx := sphere_subset_closedBall hz
    have he := hY z hz
    rw [orbit_jacobi_normal ((ht z hx).differentiableAt one_ne_zero)
      ((hZ z hx).differentiableAt one_ne_zero) (hb z hz),invFactor,neg_div,exp_neg] at he
    field_simp at he
    linarith only [he]
  intro z hz
  apply mul_left_cancel₀ (hp z).ne'
  rw [kw_invFactor_quadratic s.reg hq b z hz]
  exact congrFun hmul z

end GeometricAnalysis.NegativeLiouville
end

