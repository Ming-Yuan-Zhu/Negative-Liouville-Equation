module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Mobius
import TauCeti.Analysis.Complex.Conformal.Area

set_option doc.verso true

/-!
# 圆盘 Möbius 变换的面积和 Dirichlet 积分

记 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，
$`m_a(z)=(z-a)/(1-\bar a z)`，
$`J_a(z)=(1-|a|^2)/|1-\bar a z|^2`。
-/

public noncomputable section
open Metric Filter MeasureTheory Set Real InnerProductSpace
open scoped Topology Gradient ComplexConjugate
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **复可微坐标变换的实梯度**

设 $`F:\mathbb C\to\mathbb C` 在 $`x\in\mathbb C` 处复可微，$`F'(x)=c`，
且 $`u:\mathbb C\to\mathbb R` 在 $`F(x)` 处实可微。则
$`\nabla(u\circ F)(x)=\overline c\,\nabla u(F(x))`。 -/
theorem complex_gradient_comp {F : ℂ → ℂ} {u : Scalar} {x c : ℂ}
    (hd : HasDerivAt F c x) (hu : DifferentiableAt ℝ u (F x)) :
    ∇ (u ∘ F) x = conj c * ∇ u (F x) := by
  have hF : HasFDerivAt F (ContinuousLinearMap.mul ℝ ℂ c) x := by
    convert hd.hasFDerivAt.restrictScalars ℝ using 1
    ext h
    simp [mul_comm]
  have h := hu.hasFDerivAt.comp x hF
  apply ext_inner_left ℝ
  intro y
  rw [real_inner_comm, inner_gradient_left, h.fderiv,
    ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  change inner ℝ (∇ u (F x)) (c * y) = _
  generalize ∇ u (F x) = U
  simp [Complex.inner]
  ring

/-- **共形映射下的 Dirichlet 密度**

设 $`F:\mathbb C\to\mathbb C` 在 $`x\in\mathbb C` 处复可微，$`F'(x)=c`，
且 $`u,v:\mathbb C\to\mathbb R` 在 $`F(x)` 处实可微。则
$`\nabla(u\circ F)(x)\cdot\nabla(v\circ F)(x)=|c|^2\nabla u(F(x))\cdot\nabla v(F(x))`。 -/
theorem complex_dirichlet_comp {F : ℂ → ℂ} {u v : Scalar} {x c : ℂ}
    (hd : HasDerivAt F c x) (hu : DifferentiableAt ℝ u (F x))
    (hv : DifferentiableAt ℝ v (F x)) :
    inner ℝ (∇ (u ∘ F) x) (∇ (v ∘ F) x) = ‖c‖ ^ 2 * inner ℝ (∇ u (F x)) (∇ v (F x)) := by
  rw [complex_gradient_comp hd hu, complex_gradient_comp hd hv,
    Complex.sq_norm, Complex.normSq_apply]
  generalize ∇ u (F x) = U
  generalize ∇ v (F x) = V
  simp [Complex.inner]
  ring

/-- **圆盘复可微自同构的面积变换**

设 $`F:\mathbb C\to\mathbb C` 在 $`D` 上复可微且双射到 $`D`，
$`J:\mathbb C\to\mathbb R` 在 $`D` 上满足 $`J=|F'|`。若 $`f:X\to\mathbb R`
连续，则 $`J^2(f\circ F)\in L^1(D)` 且
$`\int_D J^2(f\circ F)\,dA=\int_D f\,dA`。 -/
theorem disk_conformal_integral {F : ℂ → ℂ} {J f : Scalar}
    (hb : BijOn F (ball 0 1) (ball 0 1))
    (hd : ∀ x ∈ ball (0 : ℂ) 1, ∃ c : ℂ, HasDerivAt F c x ∧ ‖c‖ = J x)
    (hf : ContinuousOn f X) :
    Integrable (fun x ↦ J x ^ 2 * f (F x)) area ∧
      (∫ x, J x ^ 2 * f (F x) ∂area) = ∫ x, f x ∂area := by
  have hF : ∀ x ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ F x := by
    intro x hx
    obtain ⟨_,hc,_⟩ := hd x hx
    exact hc.differentiableAt
  have he : EqOn (fun x ↦ J x ^ 2 * f (F x)) (fun x ↦ ‖deriv F x‖ ^ 2 • f (F x))
      (ball 0 1) := by
    intro x hx
    obtain ⟨c,hc,hJ⟩ := hd x hx
    dsimp only
    rw [hc.deriv,hJ,smul_eq_mul]
  have hi := TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
    hF measurableSet_ball hb.injOn f
  have heq := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    hF measurableSet_ball hb.injOn f
  rw [hb.image_eq] at hi heq
  exact ⟨(integrableOn_congr_fun he measurableSet_ball).mpr (hi.mp (int_area hf)),
    (setIntegral_congr_fun measurableSet_ball he).trans heq.symm⟩

/-- **圆盘 Möbius 自同构的面积换元**

若 $`a\in D`，$`f:\mathbb C\to\mathbb R` 在 $`X` 上连续，则
$`\int_D J_a^2(f\circ m_a)\,dA=\int_D f\,dA`。 -/
theorem mob_area {a : ℂ} (ha : ‖a‖ < 1) {f : Scalar} (hf : ContinuousOn f X) :
    (∫ x, jac a x ^ 2 * f (mob a x) ∂area) = ∫ x, f x ∂area := by
  have hinv : LeftInvOn (mob (-a)) (mob a) (ball 0 1) :=
    fun _ hx ↦ mob_inv ha (ball_subset_closedBall hx)
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  have hb : BijOn (mob a) (ball 0 1) (ball 0 1) := by
    refine ⟨fun _ hx ↦ mob_D ha hx, hinv.injOn, ?_⟩
    intro x hx
    refine ⟨mob (-a) x, mob_D hn hx, ?_⟩
    simpa only [neg_neg] using mob_inv hn (ball_subset_closedBall hx)
  exact (disk_conformal_integral hb (fun _ hx ↦ mob_deriv ha (ball_subset_closedBall hx)) hf).2

/-- **圆盘 Möbius 自同构的 Dirichlet 型不变性**

若 $`a\in D`，$`u,v:\mathbb C\to\mathbb R` 在闭盘各点附近均为 $`C^1`，则
$`\int_D\nabla(u\circ m_a)\cdot\nabla(v\circ m_a)\,dA=\int_D\nabla u\cdot\nabla v\,dA`。 -/
theorem mob_dirichlet {a : ℂ} (ha : ‖a‖ < 1) {u v : Scalar} (hu : Test u) (hv : Test v) :
    (∫ x, inner ℝ (∇ (u ∘ mob a) x) (∇ (v ∘ mob a) x) ∂area) =
      ∫ x, inner ℝ (∇ u x) (∇ v x) ∂area := by
  refine Eq.trans ?_ (mob_area ha (f := fun x ↦ inner ℝ (∇ u x) (∇ v x))
    (hu.grad.inner hv.grad))
  apply integral_congr_ae
  filter_upwards [area_mem] with x hx
  obtain ⟨c,hc,hj⟩ := mob_deriv ha hx
  rw [← hj]
  exact complex_dirichlet_comp hc ((hu _ (mob_X ha hx)).differentiableAt one_ne_zero)
    ((hv _ (mob_X ha hx)).differentiableAt one_ne_zero)

end GeometricAnalysis.NegativeLiouville
end
