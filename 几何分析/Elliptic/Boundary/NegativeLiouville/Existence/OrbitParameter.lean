module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Base
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularInverse
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Stress
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 常曲率二次逆因子的自同构参数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c A C : ℝ} {b : ℂ}

/-- **闭盘上二次逆因子的微分**　设 $`q\in C^1(X)` 且
$`q(z)=A|z|^2+\langle b,z\rangle+C` 在闭盘成立，其中 $`A,C\in\mathbb R,b\in\mathbb C`。
则 $`\nabla q(z)=2Az+b` 对所有 $`z\in X` 成立，且 $`\Delta q(0)=4A`。 -/
theorem orbit_quadratic_jet {q : Scalar} (hd : Test q)
    (hq : ∀ z ∈ X, q z = A*‖z‖^2 + ⟪b,z⟫_ℝ + C) :
    (∀ z ∈ X, ∇ q z = (2*A) • z + b) ∧ Δ q 0 = 4*A := by
  have hg (z : ℂ) (hz : z ∈ X) : ∇ q z = (2*A) • z + b := by
    let f := fun y : ℂ ↦ (2*A)/2 * ‖y‖^2 + C
    let g := fun y : ℂ ↦ ⟪b,y⟫_ℝ
    have he : EqOn q (f + g) X := by
      intro y hy
      rw [hq y hy,Pi.add_apply]
      unfold f g
      ring
    have hf : HasGradientAt f ((2*A) • z) z := TauCeti.hasGradientAt_mul_norm_sq_add _ _ _
    have hb : HasGradientAt g b z := TauCeti.hasGradientAt_inner_const_left b z
    have hu := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one z hz
    have h₁ := fderivWithin_congr' (𝕜 := ℝ) he hz
    rw [((hd z hz).differentiableAt one_ne_zero).fderivWithin hu,
      (hf.differentiableAt.add hb.differentiableAt).fderivWithin hu] at h₁
    rw [← hf.gradient,← hb.gradient,← TauCeti.gradient_add hf.differentiableAt hb.differentiableAt]
    simp only [gradient,h₁]
  refine ⟨hg,?_⟩
  rw [show 4*A = 2*(2*A) by ring]
  apply scalar_hessian_trace
  apply (((hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).const_smul (2*A)).add_const b).congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
  exact hg z hz

/-- **圆盘逆因子的外法向方程**　设 $`v` 在 $`z` 处实可微，且
$`Dv(z)[z]+2=2c e^{v(z)/2}`。则 $`q=e^{-v/2}` 满足
$`q(z)-\langle\nabla q(z),z\rangle=c`。 -/
theorem orbit_invFactor_normal {v : Scalar} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (he : fderiv ℝ v z z + 2 = 2*c*exp (v z / 2)) :
    invFactor v z - ⟪∇ (invFactor v) z,z⟫_ℝ = c := by
  have hd := (hv.hasFDerivAt.neg.const_mul (1/2)).exp.fderiv
  rw [← show invFactor v = fun x ↦ exp ((1/2 : ℝ) * (-v) x) by
    ext x; simp only [invFactor, Pi.neg_apply]; ring_nf] at hd
  rw [inner_gradient_left,hd]
  change exp (-v z/2) - exp ((1/2:ℝ) * -v z) * (1/2 * -fderiv ℝ v z z) = c
  rw [show (1/2:ℝ) * -v z = -(v z/2) by ring,neg_div,exp_neg]
  field_simp
  linarith

/-- **二次逆因子的曲率约束**　设 $`c<a<2c`，原解 $`s` 满足
$`K=a^2-2ac` 和 $`h=c` 于圆周，且闭盘上
$`e^{-u_s(z)/2}=A|z|^2+\langle b,z\rangle+C`。则 $`C-A=c`，
$`A+C>0` 且 $`(A+C)^2-|b|^2=(a-c)^2`。 -/
theorem orbit_quadratic_coefficients (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y)
    (hq : ∀ z ∈ X, invFactor s.u z = A*‖z‖^2 + ⟪b,z⟫_ℝ + C) :
    C-A = c ∧ 0 < A+C ∧ (A+C)^2-‖b‖^2 = (a-c)^2 := by
  have hn : a^2-2*a*c ≤ 0 := by nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hac)]
  obtain ⟨hi,hb⟩ := s.classical (by rw [hk]; exact contDiffOn_const)
    (by rw [hk]; exact fun _ _ ↦ hn) (fun _ _ ↦ contDiffAt_const) hh
  have hr : Test (invFactor s.u) := fun z hz ↦ ((s.reg z hz).neg.div_const 2).exp
  obtain ⟨hg,hl⟩ := orbit_quadratic_jet hr hq
  have hy : (1:ℂ) ∈ Y := mem_sphere_zero_iff_norm.mpr norm_one
  have hx := sphere_subset_closedBall hy
  have he := hb 1 hy
  rw [hh hy] at he
  have hd := orbit_invFactor_normal ((s.reg 1 hx).differentiableAt one_ne_zero) he
  rw [hq 1 hx,hg 1 hx,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_one] at hd
  have hCA : C-A = c := by linarith
  refine ⟨hCA,?_,?_⟩
  · have h₁ := hq 1 hx
    have h₂ := hq (-1) (mem_closedBall_zero_iff.mpr (by simp))
    rw [norm_neg,norm_one,inner_neg_right] at h₂
    rw [norm_one] at h₁
    linarith [show 0 < invFactor s.u 1 from exp_pos _, show 0 < invFactor s.u (-1) from exp_pos _]
  · have h₀ : (0:ℂ) ∈ X := mem_closedBall_self zero_le_one
    obtain ⟨hu,hf⟩ := hi 0 (mem_ball_self zero_lt_one)
    rw [hk] at hf
    have hp := invFactor_equation (κ := 2*a*c-a^2) (hu.of_le (by simp)) (by rw [hf];ring)
    rw [hq 0 h₀,hl,hg 0 h₀,norm_zero,inner_zero_right,smul_zero,zero_add] at hp
    rw [← hCA] at hp ⊢
    linarith

/-- **二次逆因子的圆盘参数**　设 $`c<a`，$`C-A=c`，$`A+C>0` 且
$`(A+C)^2-|b|^2=(a-c)^2`。则存在 $`|x|<1` 使闭盘上
$`A|z|^2+\langle b,z\rangle+C=q_{2ac-a^2,c}(T_x(z))/J_x(z)`。 -/
theorem orbit_parameter (hca : c < a) (hCA : C-A = c)
    (hp : 0 < A+C) (hQ : (A+C)^2-‖b‖^2 = (a-c)^2) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ ∀ z ∈ X, A*‖z‖^2 + ⟪b,z⟫_ℝ + C =
      baseFactor (2*a*c-a^2) c (mob x z) / jac x z := by
  let r := A+C+(a-c)
  have hr : 0 < r := add_pos hp (sub_pos.mpr hca)
  let x := (-r⁻¹) • b
  have hx : r*(1-‖x‖^2) = 2*(a-c) := by
    unfold x
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,inv_pow]
    field_simp
    unfold r
    linarith
  have hx' : 0 < 1-‖x‖^2 :=
    pos_of_mul_pos_right (hx.symm ▸ mul_pos zero_lt_two (sub_pos.mpr hca)) hr.le
  have hx'' : ‖x‖ < 1 := by nlinarith
  refine ⟨x,hx'',?_⟩
  intro z hz
  have hs : √(c^2-(2*a*c-a^2)) = a-c := by
    rw [show c^2-(2*a*c-a^2) = (a-c)^2 by ring,sqrt_sq (sub_nonneg.mpr hca.le)]
  have hb : r*⟪x,z⟫_ℝ = -⟪b,z⟫_ℝ := by
    rw [show x = (-r⁻¹) • b from rfl,real_inner_smul_left]
    field_simp
  have hD : ‖1-star x*z‖^2 - ‖z-x‖^2 = (1-‖x‖^2)*(1-‖z‖^2) := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hd : 0 < ‖1-star x*z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (mob_den hx'' hz))
  symm
  calc
    _ = ((a-c)*‖z-x‖^2 + a/2*(1-‖x‖^2)*(1-‖z‖^2))/(1-‖x‖^2) := by
      rw [baseFactor,hs,mob,norm_div,div_pow,jac]
      generalize ‖1-star x*z‖^2 = D at hD hd ⊢
      field_simp
      ring_nf
      field_simp
      linarith only [congrArg (fun t ↦ a*t) hD]
    _ = r/2*‖z-x‖^2 + a/2*(1-‖z‖^2) := by
      rw [div_eq_iff hx'.ne']
      linarith only [congrArg (fun t ↦ t*‖z-x‖^2) hx]
    _ = _ := by
      rw [norm_sub_sq_real,real_inner_comm x z]
      unfold r at hx hb ⊢
      linarith only [hx,hb,hCA,congrArg (fun t ↦ t*‖z‖^2) hCA]

/-- **二次逆因子解的自同构表示**　设 $`c<a<2c`，$`s` 是内部曲率
$`K=a^2-2ac`、边界曲率 $`h=c` 的原弱解。若存在 $`A,C\in\mathbb R,b\in\mathbb C`
使 $`e^{-u_s(z)/2}=A|z|^2+\langle b,z\rangle+C` 在闭盘成立，
则存在 $`|x|<1` 使 $`u_s=-2\log(q_{2ac-a^2,c}\circ T_x)+2\log J_x` 在闭盘成立。 -/
theorem orbit_of_quadratic (s : Solution) (hca : c < a) (hac : a < 2*c)
    (hk : s.K = fun _ ↦ a^2-2*a*c) (hh : EqOn s.h (fun _ ↦ c) Y)
    (hq : ∃ A C : ℝ, ∃ b : ℂ, ∀ z ∈ X, invFactor s.u z = A*‖z‖^2 + ⟪b,z⟫_ℝ + C) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ ∀ z ∈ X,
      s.u z = -2 * log (baseFactor (2*a*c-a^2) c (mob x z)) + 2 * log (jac x z) := by
  obtain ⟨A,C,b,hQ⟩ := hq
  obtain ⟨hCA,hp,hb⟩ := orbit_quadratic_coefficients s hca hac hk hh hQ
  obtain ⟨x,hx,he⟩ := orbit_parameter hca hCA hp hb
  refine ⟨x,hx,?_⟩
  intro z hz
  have h₁ := (hQ z hz).trans (he z hz)
  have h₂ : 0 < baseFactor (2*a*c-a^2) c (mob x z) :=
    ((eq_div_iff (jac_pos hx hz).ne').mp h₁) ▸ mul_pos (exp_pos _) (jac_pos hx hz)
  have h₃ := congrArg log h₁
  rw [invFactor,log_exp,log_div h₂.ne' (jac_pos hx hz).ne'] at h₃
  linarith

end GeometricAnalysis.NegativeLiouville
end
