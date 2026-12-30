module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.NoLoss
public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusFlux
public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusArea
public import «几何分析».Elliptic.Boundary.NegativeLiouville.MobiusArc
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Profile
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 原方程在圆盘自同构下的单侧弱式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a : ℂ} {M : ℝ}

/-- **自同构下的测试函数**　若 $`|a|<1` 且 $`f` 属于测试空间，
则 $`f\circ m_a` 仍属于测试空间，其中 $`m_a(z)=(z-a)/(1-\bar a z)`。 -/
theorem Test.mob_comp {f : Scalar} (hf : Test f) (ha : ‖a‖ < 1) : Test (f ∘ mob a) :=
  fun x hx ↦ (hf _ (mob_X ha hx)).comp x ((mob_reg ha x hx).of_le (by decide))

/-- **对数伸缩因子的正则性**　若 $`|a|<1`，则 $`2\log J_a` 属于测试空间。 -/
theorem jac_log_reg (ha : ‖a‖ < 1) : Test (fun x ↦ 2 * log (jac a x)) :=
  fun x hx ↦ contDiffAt_const.mul (((jac_reg ha) x hx).log (jac_pos ha hx).ne')

/-- **共形拉回的正则性**　对任意圆盘弱解和 $`|a|<1`，$`v=u\circ m_a+2\log J_a`
在闭盘各点附近为 $`C^1`。 -/
theorem pulled_reg (s : Solution) (ha : ‖a‖ < 1) : Test (pulled s a) :=
  fun x hx ↦ (s.reg.mob_comp ha x hx).add (jac_log_reg ha x hx)

/-- **拉回的共形因子**　对任意圆盘弱解、$`|a|<1,x\in X`，
$`e^{v(x)}=J_a(x)^2e^{u(m_a(x))}`。 -/
theorem exp_pulled (s : Solution) (ha : ‖a‖ < 1) {x : ℂ} (hx : x ∈ X) :
    exp (pulled s a x) = jac a x ^ 2 * exp (s.u (mob a x)) := by
  rw [pulled, exp_add, two_mul, exp_add, exp_log (jac_pos ha hx), sq, mul_comm]

/-- **共形面积不变性**　对任意圆盘弱解和 $`|a|<1`，$`\int_D e^v=\int_D e^u`。 -/
theorem pulled_volume (s : Solution) (ha : ‖a‖ < 1) :
    (∫ x, exp (pulled s a x) ∂area) = s.volumeOn X := by
  rw [Solution.volumeOn, Measure.restrict_eq_self_of_ae_mem area_mem]
  exact (integral_congr_ae (area_mem.mono fun _ hx ↦ exp_pulled s ha hx)).trans
    (mob_area ha s.reg.cont.rexp)

/-- **原弱式的单侧估计**　圆盘弱解若在 $`X` 上 $`|K|\le M` 且在 $`Y` 上 $`h\ge0`，
则每个非负测试函数满足
$`\int_D\nabla u\cdot\nabla\varphi\ge-2M\int_D e^u\varphi-2\int_Y\varphi`。 -/
theorem Solution.lowerWeak (s : Solution) (hK : ∀ x ∈ X, |s.K x| ≤ M)
    (hh : ∀ x ∈ Y, 0 ≤ s.h x) : LowerWeak s.u M := by
  intro φ hφ hpos
  have hi : (∫ x, density s.K s.u x * φ x ∂area) ≤
      M * (∫ x, exp (s.u x) * φ x ∂area) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (int_area (s.contA.mul hφ.cont))
      ((int_area (s.reg.cont.rexp.mul hφ.cont)).const_mul M) ?_
    filter_upwards [area_mem] with x hx
    simp only [density, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK x hx) (mul_nonneg (exp_pos _).le (hpos x hx))
  have hj : -(∫ x, φ x ∂ds) ≤ (∫ x, (lineDensity s.h s.u x - 1) * φ x ∂ds) := by
    rw [← integral_neg]
    refine integral_mono_ae (int_ds hφ.trace).neg
      (int_ds ((s.contB.sub continuousOn_const).mul hφ.trace)) ?_
    filter_upwards [ds_mem] with x hx
    simp only [lineDensity]
    linarith [mul_nonneg (mul_nonneg (hh x hx) (exp_pos (s.u x / 2)).le)
      (hpos x (sphere_subset_closedBall hx))]
  rw [s.weak φ hφ]
  linarith

/-- **弱式的共形变换**　若 $`u` 为圆盘弱解，$`|a|<1`，对任一测试函数
$`\varphi` 记 $`\psi=\varphi\circ m_{-a}`，则
$`\int_D\nabla v\cdot\nabla\varphi=\int_D\nabla u\cdot\nabla\psi+
2\int_Y(J_a-1)\varphi`。 -/
theorem pulled_gradient (s : Solution) (ha : ‖a‖ < 1) {φ : Scalar} (hφ : Test φ) :
    (∫ x, inner ℝ (∇ (pulled s a) x) (∇ φ x) ∂area) =
      (∫ x, inner ℝ (∇ s.u x) (∇ (φ ∘ mob (-a)) x) ∂area) +
      2 * (∫ x, (jac a x - 1) * φ x ∂ds) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  let f : Scalar := fun x ↦ 2 * log (jac a x)
  have hf : Test f := jac_log_reg ha
  have h₁ := s.reg.mob_comp ha
  have h₂ := (hφ.mob_comp hn).mob_comp ha
  have i₁ : Integrable (fun x ↦ inner ℝ (∇ (s.u ∘ mob a) x)
      (∇ ((φ ∘ mob (-a)) ∘ mob a) x)) area := int_area (h₁.grad.inner h₂.grad)
  have i₂ : Integrable (fun x ↦ inner ℝ (∇ f x) (∇ φ x)) area := int_area (hf.grad.inner hφ.grad)
  rw [← jac_log_weak ha φ hφ, ← mob_dirichlet ha s.reg (hφ.mob_comp hn),
    ← integral_add i₁ i₂]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂area, x ∈ ball (0:ℂ) 1 from
    ae_restrict_mem measurableSet_ball] with x hx
  have hx' := ball_subset_closedBall hx
  have he : ((φ ∘ mob (-a)) ∘ mob a) =ᶠ[𝓝 x] φ := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [Function.comp_apply,mob_inv ha (ball_subset_closedBall hy)]
  change inner ℝ (∇ ((s.u ∘ mob a) + f) x) _ = _
  rw [TauCeti.gradient_add ((h₁ x hx').differentiableAt (by decide))
    ((hf x hx').differentiableAt (by decide)), inner_add_left, he.gradient_eq]

/-- **共形拉回的单侧弱式**　对圆盘弱解，若 $`|a|<1, |K|\le M` 于 $`X`，
$`h\ge0` 于 $`Y`，则对每个非负测试函数有
$`\int_D\nabla v\cdot\nabla\varphi\ge-2M\int_D e^v\varphi-2\int_Y\varphi`。 -/
theorem pulled_lower (s : Solution) (ha : ‖a‖ < 1) (hK : ∀ x ∈ X, |s.K x| ≤ M)
    (hh : ∀ x ∈ Y, 0 ≤ s.h x) : LowerWeak (pulled s a) M := by
  intro φ hφ hp
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  let ψ := φ ∘ mob (-a)
  have hψ : Test ψ := hφ.mob_comp hn
  have hl := s.lowerWeak hK hh ψ hψ (fun _ hx ↦ hp _ (mob_X hn hx))
  have he : (∫ x, exp (pulled s a x) * φ x ∂area) =
      ∫ x, exp (s.u x) * ψ x ∂area := by
    refine Eq.trans ?_ (mob_area ha (f := fun x ↦ exp (s.u x) * ψ x)
      (s.reg.cont.rexp.mul hψ.cont))
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    simp only [exp_pulled s ha hx,ψ,Function.comp_apply,mob_inv ha hx,mul_assoc]
  have hj : (∫ x, (jac a x - 1) * φ x ∂ds) =
      (∫ x, ψ x ∂ds) - ∫ x, φ x ∂ds := by
    rw [← mob_arc ha hψ, ← integral_sub
      (int_ds (f := fun x ↦ jac a x * ψ (mob a x)) ((jac_reg ha).trace.mul (hψ.mob_comp ha).trace))
        (int_ds hφ.trace)]
    apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    simp only [ψ,Function.comp_apply,mob_inv ha (sphere_subset_closedBall hx),sub_mul,one_mul]
  rw [pulled_gradient s ha hφ,he,hj]
  unfold ψ at *
  linarith

variable {s : ℕ → Solution} {K h : Scalar}

/-- **由归一化后的局部控制推出面积有界**　设圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`。若 $`a_n\in D,q\in\mathbb C,b>0`，且对每个 $`r>0`，
当 $`n` 足够大时 $`u_n^{a_n},|\nabla u_n^{a_n}|\le b` 在 $`X\setminus B_r(q)` 上成立，
则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem bounded_of_normalized (cv : Converges s K h) {q : ℂ} {b : ℝ} {a : ℕ → ℂ}
    (hb : 0 < b) (ha : ∀ n, ‖a n‖ < 1)
    (hn : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x ∈ X, r ≤ dist x q →
      pulled (s n) (a n) x ≤ b ∧ ‖∇ (pulled (s n) (a n)) x‖ ≤ b) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨c,M,hc,hM,hcoe⟩ := cv.bounds
  obtain ⟨r,L,hr,_,hcap⟩ := cap_bound q hb hM
  apply IsBoundedUnder.bddAbove_range
  refine ⟨L,eventually_map.mpr ?_⟩
  filter_upwards [hcoe,hn r hr] with n hco hg
  change (s n).volumeOn X ≤ L
  rw [← pulled_volume (s n) (ha n)]
  exact hcap _ (pulled_reg _ (ha n)) (pulled_lower _ (ha n)
    (fun x hx ↦ (hco.1 x hx).2) (fun x hx ↦ hc.le.trans (hco.2 x hx).1)) hg

/-- **去一点的光滑极限剖面推出全盘面积有界**　设圆盘弱解列的系数分别在闭盘和
圆周 $`C^1` 收敛到 $`K<0,h>0`，$`a_n\in D,q\in\mathbb C`，$`v` 在闭盘各点附近
为 $`C^1`。若对每个 $`r>0`，$`u_n^{a_n}\to v` 及 $`\nabla u_n^{a_n}\to\nabla v`
在 $`X\setminus B_r(q)` 一致成立，则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem bounded_of_profile (cv : Converges s K h) {q : ℂ} {a : ℕ → ℂ} {v : Scalar}
    (ha : ∀ n, ‖a n‖ < 1) (hv : Test v)
    (h0 : ∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n ↦ pulled (s n) (a n)) v atTop (X \ ball q r))
    (h1 : ∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n ↦ ∇ (pulled (s n) (a n))) (∇ v) atTop (X \ ball q r)) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨b,hb,hb'⟩ := pulled_bounds hv h0 h1
  exact bounded_of_normalized cv hb ha hb'

end GeometricAnalysis.NegativeLiouville
end
