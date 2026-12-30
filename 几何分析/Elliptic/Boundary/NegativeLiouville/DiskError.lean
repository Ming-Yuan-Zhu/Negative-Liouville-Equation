module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux

set_option doc.verso true

/-!
# 临界边界点附近的圆盘加权误差估计

取 $`\rho=e^{u/2}`，$`\varphi=\rho\eta^2`，$`g=\rho^2\eta^2`。
-/

public noncomputable section
open Metric Filter MeasureTheory Set Real InnerProductSpace
open scoped ENNReal Topology Gradient
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **局部配方的点态估计**

取 $`x\in\overline D`，$`a,\varepsilon,L\ge0`，实数 $`q>0,\ 0\le p\le1,\ k\in\mathbb R`，
且 $`p\ne0` 时 $`q\le L,\ k\ge a^2-\varepsilon`。任取 $`d,v\in\mathbb C`，
令 $`A=q(2pv)+p^2(qd/2)`，$`B=qA+qp^2(qd/2)`。则
$`qp^2|d/2-aqx|^2\le d\cdot A+2kq^3p^2-2a(B\cdot x+2q^2p^2)
+4[(\varepsilon L+a+1)q^2+q|v|^2]`。 -/
theorem disk_error_square {a ε L p q k : ℝ} {x : ℂ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hL : 0 ≤ L) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 < q)
    (hs : p ≠ 0 → q ≤ L ∧ a ^ 2 - ε ≤ k) (hx : x ∈ X) (d v : ℂ) :
    let A := q • ((2 * p) • v) + p ^ 2 • (q • ((1 / 2 : ℝ) • d))
    let B := q • A + (q * p ^ 2) • (q • ((1 / 2 : ℝ) • d))
    q * p ^ 2 * ‖(1 / 2 : ℝ) • d - (a * q) • x‖ ^ 2 ≤
      inner ℝ d A + 2 * (k * q ^ 2 * (q * p ^ 2)) - 2 * a * (inner ℝ B x + 2 * (q * (q * p ^ 2))) +
      4 * ((ε * L + a + 1) * q ^ 2 + q * ‖v‖ ^ 2) := by
  dsimp only
  by_cases h0 : p = 0
  · simp only [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_smul,
      smul_zero, add_zero, inner_zero_right, inner_zero_left, sub_zero, zero_add]
    positivity
  obtain ⟨hl,hk⟩ := hs h0
  have hx1 := mem_closedBall_zero_iff.mp hx
  have h1 : a ^ 2 * ‖x‖ ^ 2 - k ≤ ε := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx1 2) (sq_nonneg a)
    linarith
  have hp' : p ^ 2 ≤ 1 := by nlinarith [hp.1,hp.2]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ q ^ 3 * p ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul hl hp' (sq_nonneg p) hL) (show 0 ≤ ε * q ^ 2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hp' (show 0 ≤ a * q ^ 2 by positivity)
  have h5 := mul_nonneg hq.le (sq_nonneg
    ‖p • ((1 / 2 : ℝ) • d - (a * q) • x) + (2 : ℝ) • v‖)
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, norm_smul,
    norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm v x] at h5
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linarith only [h2, h3, h4, h5, sq_nonneg q, mul_nonneg (mul_nonneg hε hL) (sq_nonneg q)]

/-- **圆盘配方中的两个测试函数及其梯度**

对每个圆盘解和测试函数 $`\eta`，$`\varphi,g` 亦为测试函数，且对所有 $`x\in X`，
$`\nabla\varphi=\rho(2\eta\nabla\eta)+\eta^2\rho\nabla u/2`，
$`\nabla g=\rho\nabla\varphi+\varphi\rho\nabla u/2`。 -/
theorem disk_error_tests (s : Solution) {η : Scalar} (hη : Test η) :
    let ρ := fun x ↦ exp (s.u x / 2)
    let φ := fun x ↦ ρ x * η x ^ 2
    let g := fun x ↦ ρ x * φ x
    Test φ ∧ Test g ∧ ∀ x ∈ X,
      ∇ φ x = ρ x • ((2 * η x) • ∇ η x) + η x ^ 2 • (ρ x • ((1 / 2 : ℝ) • ∇ s.u x)) ∧
      ∇ g x = ρ x • ∇ φ x + φ x • (ρ x • ((1 / 2 : ℝ) • ∇ s.u x)) := by
  intro ρ φ g
  have hr : Test ρ := fun x hx ↦ ((s.reg x hx).div_const 2).exp
  have hf : Test φ := fun x hx ↦ (hr x hx).mul ((hη x hx).pow 2)
  refine ⟨hf, fun x hx ↦ (hr x hx).mul (hf x hx), ?_⟩
  intro x hx
  have hd : HasFDerivAt ρ (ρ x • ((1 / 2 : ℝ) • fderiv ℝ s.u x)) x := by
    have hu := ((s.reg x hx).differentiableAt one_ne_zero).hasFDerivAt.const_mul (1/2)
    convert hu.exp using 1
    · funext y; dsimp [ρ]; congr 1; ring
    · dsimp [ρ]; rw [show s.u x / 2 = 1 / 2 * s.u x by ring]
  have hdφ : fderiv ℝ φ x = _ := (hd.mul
    (((hη x hx).differentiableAt one_ne_zero).hasFDerivAt.pow 2)).fderiv
  have hdg : fderiv ℝ g x = _ :=
    (hd.mul ((hf x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  constructor
  · simp only [gradient,hdφ,map_add,map_smulₛₗ,conj_trivial,
      show (2 : ℕ) - 1 = 1 by rfl,pow_one,two_smul,two_mul]
  · simp only [gradient,hdg,map_add,map_smulₛₗ,conj_trivial]

set_option maxHeartbeats 260000 in
-- 两个测试函数的梯度展开与配方需要较多化简步骤。
/-- **临界边界点附近的圆盘加权梯度误差**

设 $`s` 为圆盘解，$`a,\varepsilon,L\ge0`，$`\eta` 为测试函数。
若 $`0\le\eta\le1` 于闭盘，且在 $`\eta\ne0` 处有
$`\rho\le L,\ |K|\ge a^2-\varepsilon` 于闭盘、$`h\le a` 于圆周，则
$`\int_D\rho\eta^2|\nabla u/2-a\rho x|^2\le
4[(\varepsilon L+a+1)\int_D e^u+\int_D\rho|\nabla\eta|^2]`。 -/
theorem disk_error
    (s : Solution) {a ε L : ℝ} {η : Scalar}
    (ha : 0 ≤ a) (hε : 0 ≤ ε) (hL : 0 ≤ L) (hη : Test η)
    (hp : ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1)
    (hs : ∀ x ∈ X, η x ≠ 0 → exp (s.u x / 2) ≤ L ∧ a ^ 2 - ε ≤ |s.K x|)
    (hb : ∀ x ∈ Y, η x ≠ 0 → s.h x ≤ a) :
    (∫ x, exp (s.u x / 2) * η x ^ 2 *
        ‖(1 / 2 : ℝ) • ∇ s.u x - (a * exp (s.u x / 2)) • x‖ ^ 2 ∂area) ≤
      4 * ((ε * L + a + 1) * s.volumeOn X +
        ∫ x, exp (s.u x / 2) * ‖∇ η x‖ ^ 2 ∂area) := by
  let ρ := fun x ↦ exp (s.u x / 2)
  let φ := fun x ↦ ρ x * η x ^ 2
  let g := fun x ↦ ρ x * φ x
  obtain ⟨hφ,hg,hgrad⟩ := disk_error_tests s hη
  change Test φ at hφ
  change Test g at hg
  have hρ : ContinuousOn ρ X := (s.reg.cont.div_const 2).rexp
  have h1 : Integrable (fun x ↦ inner ℝ (∇ s.u x) (∇ φ x)) area :=
    int_area (s.reg.grad.inner hφ.grad)
  have h2 : Integrable (fun x ↦ density s.K s.u x * φ x) area := int_area (s.contA.mul hφ.cont)
  have h3 : Integrable (fun x ↦ inner ℝ (∇ g x) x + 2 * g x) area :=
    int_area ((hg.grad.inner continuousOn_id).add (continuousOn_const.mul hg.cont))
  have h4 : Integrable (fun x ↦ exp (s.u x)) area := int_area s.reg.cont.rexp
  have h5 : Integrable (fun x ↦ ρ x * ‖∇ η x‖ ^ 2) area := int_area (hρ.mul (hη.grad.norm.pow 2))
  have h6 : Integrable (fun x ↦ ρ x * η x ^ 2 *
      ‖(1 / 2 : ℝ) • ∇ s.u x - (a * ρ x) • x‖ ^ 2) area :=
    int_area (hφ.cont.mul ((((continuousOn_const (c := (1 / 2 : ℝ))).smul s.reg.grad).sub
      (((continuousOn_const (c := a)).mul hρ).smul continuousOn_id)).norm.pow 2))
  have hbd : (∫ x, (lineDensity s.h s.u x - 1) * φ x ∂ds) ≤ a * ∫ x, g x ∂ds := by
    rw [← integral_const_mul]
    refine integral_mono_ae (int_ds ((s.contB.sub (continuousOn_const (c := 1))).mul hφ.trace))
      ((int_ds hg.trace).const_mul _) ?_
    filter_upwards [ds_mem] with x hx
    by_cases hx' : η x = 0
    · simp [φ,g,hx']
    have hφp : 0 ≤ φ x := mul_nonneg (exp_pos _).le (sq_nonneg _)
    change (s.h x * ρ x - 1) * φ x ≤ a * (ρ x * φ x)
    rw [← mul_assoc a]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
      (mul_le_mul_of_nonneg_right (hb x hx hx') (exp_pos _).le)) hφp
  rw [disk_flux g hg] at hbd
  have hmain := integral_mono_ae h6
    (((h1.add (h2.const_mul 2)).sub (h3.const_mul (2 * a))).add
      (((h4.const_mul (ε * L + a + 1)).add h5).const_mul 4))
  have hmain' := hmain (by
    filter_upwards [area_mem] with x hx
    have he : exp (s.u x) = ρ x ^ 2 := by
      dsimp [ρ]; rw [sq, ← exp_add, add_halves]
    obtain ⟨hd,hd'⟩ := hgrad x hx
    change ∇ φ x = _ at hd
    change ∇ g x = ρ x • ∇ φ x + _ at hd'
    simp only [Pi.add_apply,Pi.sub_apply, density, he,hd',hd]
    exact disk_error_square ha hε hL (hp x hx) (exp_pos _) (hs x hx) hx (∇ s.u x) (∇ η x))
  rw [integral_add' ((h1.add (h2.const_mul 2)).sub (h3.const_mul (2 * a)))
       (((h4.const_mul (ε * L + a + 1)).add h5).const_mul 4),
      integral_sub' (h1.add (h2.const_mul 2)) (h3.const_mul (2 * a)),
      integral_add' h1 (h2.const_mul 2), integral_const_mul 2, integral_const_mul (2 * a),
      integral_const_mul 4, integral_add' (h4.const_mul _) h5, integral_const_mul (ε * L + a + 1),
      s.weak φ hφ] at hmain'
  rw [Solution.volumeOn, Measure.restrict_eq_self_of_ae_mem area_mem]
  refine hmain'.trans (add_le_of_nonpos_left ?_)
  linarith only [hbd]

end GeometricAnalysis.NegativeLiouville
end
