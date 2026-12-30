module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitQuadratic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitParameter

set_option doc.verso true

/-!
# 常曲率径向解的线性化与二次函数
-/

public noncomputable section
open Metric Real Set InnerProductSpace Filter
open scoped Topology ContDiff Laplacian Gradient
open GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

variable {w : Scalar} {a c : ℝ}

/-- **消去二阶纯复导数后的二次表示**　设 $`w:\mathbb C\to\mathbb R` 在闭单位盘
连续、在开盘光滑，且开盘内 $`\partial_z^2 w=0`。则有
$`A,C\in\mathbb R,b\in\mathbb C` 使 $`w(z)=A|z|^2+\langle b,z\rangle+C`
对所有 $`|z|\le 1` 成立。 -/
theorem quadratic_of_dz_dz (hc : ContinuousOn w X)
    (hs : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ w z)
    (hz : ∀ z ∈ ball (0:ℂ) 1, dz (dz (liftReal w)) z = 0) :
    ∃ A C : ℝ, ∃ b : ℂ, ∀ z ∈ X, w z = A * ‖z‖^2 + inner ℝ b z + C := by
  obtain ⟨R,hR⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  let q := fun z ↦ w z + (R+1)
  have hp (z : ℂ) (h : z ∈ ball (0:ℂ) 1) : 0 < q z := by
    have h₁ := hR z (ball_subset_closedBall h)
    rw [Real.norm_eq_abs] at h₁
    unfold q
    linarith [neg_le_abs (w z)]
  have he : liftReal q = fun z ↦ liftReal w z + (↑(R+1 : ℝ) : ℂ) := by
    funext z
    exact Complex.ofReal_add _ _
  have ht (z : ℂ) (h : z ∈ ball (0:ℂ) 1) : stressCoeff (liftReal q) z = 0 := by
    have hd : dz (liftReal q) =ᶠ[𝓝 z] dz (liftReal w) := by
      filter_upwards [isOpen_ball.mem_nhds h] with y hy
      have hu : DifferentiableAt ℝ (liftReal w) y :=
        (ConformalCalculus.liftReal_smooth (hs y hy)).differentiableAt (by simp)
      rw [he,dz_add hu (differentiableAt_const _),dz_const,add_zero]
    rw [stressCoeff,dz_congr hd,hz z h,zero_div]
  obtain ⟨A,C,b,hq⟩ := quadratic_of_stress (hc.add continuousOn_const) hp
    (fun z h ↦ (hs z h).add contDiffAt_const) ht
  refine ⟨A,C-(R+1),b,?_⟩
  intro z h
  have hu : w z + (R+1) = A * ‖z‖^2 + inner ℝ b z + C := hq z h
  linarith

/-- **常曲率径向解在线性化方程下的零应力方向**　给定 $`c<a<2c`，
令 $`q(z)=((a-2c)|z|^2+a)/2`。设实函数 $`w` 在闭盘各点附近为 $`C^1`、
在开盘光滑，满足开盘内 $`w_{zz}=0`，圆周上 $`w-\partial_\nu w=0`，且原点处
$`w\Delta q+q\Delta w-2\langle\nabla q,\nabla w\rangle=0`。
则存在 $`b\in\mathbb C`，使所有 $`|z|\le1` 满足 $`w(z)=\langle b,z\rangle`。 -/
theorem orbit_linear_quadratic (hca : c < a) (_hac : a < 2*c)
    (hd : Test w) (hs : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ w z)
    (hz : ∀ z ∈ ball (0:ℂ) 1, dz (dz (liftReal w)) z = 0)
    (hb : ∀ z ∈ Y, w z - fderiv ℝ w z z = 0)
    (he : let q := baseFactor (2*a*c-a^2) c
          w 0 * Δ q 0 + q 0 * Δ w 0 - 2 * inner ℝ (∇ q 0) (∇ w 0) = 0) :
    ∃ b : ℂ, ∀ z ∈ X, w z = inner ℝ b z := by
  obtain ⟨A,C,b,hq⟩ := quadratic_of_dz_dz hd.cont hs hz
  obtain ⟨hg,hl⟩ := orbit_quadratic_jet hd hq
  have hy : (1:ℂ) ∈ Y := mem_sphere_zero_iff_norm.mpr norm_one
  have hx := sphere_subset_closedBall hy
  have h₁ := hb 1 hy
  rw [← inner_gradient_left,hq 1 hx,hg 1 hx,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_one] at h₁
  have hCA : C = A := by linarith
  obtain ⟨_,hqg,hql⟩ := baseFactor_jet (2*a*c-a^2) c 0
  have hd' : √(c^2-(2*a*c-a^2)) = a-c := by
    rw [show c^2-(2*a*c-a^2) = (a-c)^2 by ring, Real.sqrt_sq (sub_nonneg.mpr hca.le)]
  dsimp only at he
  rw [hqg,hql,hl,hq 0 (mem_closedBall_self zero_le_one),baseFactor,hd',hCA,norm_zero,
    inner_zero_right,smul_zero,inner_zero_left] at he
  have hA : A = 0 := by
    apply (mul_eq_zero.mp (show (a-c)*A = 0 by linarith)).resolve_left (sub_ne_zero.mpr hca.ne')
  refine ⟨b,?_⟩
  intro z h
  rw [hq z h,hCA,hA,zero_mul,zero_add,add_zero]

end GeometricAnalysis.NegativeLiouville
end

