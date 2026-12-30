module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux
import «几何分析».DiskAnalysis.DiskGeometry

set_option doc.verso true

/-!
# 由散度下界推出圆盘上的加权等周估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Gradient
open GeometricAnalysis.DiskTools.Neumann GeometricAnalysis.DiskGeometry.PID
namespace GeometricAnalysis.NegativeLiouville

/-- **加权通量的交叉项估计**　设 $`t,u\in\mathbb R,\varepsilon>0`，
$`v,w\in\mathbb C`，且 $`|w|\le e^{u/2}`，则
$`-2t\langle v,w\rangle\le\varepsilon t^2 e^u+|v|^2/\varepsilon`。 -/
theorem weighted_cross {ε u : ℝ} (hε : 0 < ε) (t : ℝ) (v w : ℂ)
    (hw : ‖w‖ ≤ exp (u / 2)) :
    -(2*t*inner ℝ v w) ≤ ε*t^2*exp u + ‖v‖^2/ε := by
  have he : exp (u/2) ^ 2 = exp u := by rw [sq, ← exp_add, add_halves]
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm v w).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (by positivity)).trans ?_
  rw [← he, ← sq_abs t, ← sub_le_iff_le_add', le_div_iff₀ hε]
  linarith only [sq_nonneg (ε * |t| * exp (u/2) - ‖v‖)]

/-- **具有显式余项的加权等周估计**　取 $`\varepsilon>0,a\in\mathbb R`，
$`u,\chi` 为圆盘测试函数，向量场 $`V:\mathbb C\to\mathbb C` 在闭盘各点附近为
$`C^1`。若在 $`X\cap\{\chi\ne0\}` 上有
$`|V|\le e^{u/2},\ \operatorname{div}V\ge a e^u`，则
$`(a-\varepsilon)\int_D\chi^2 e^u\,dA
\le\int_Y\chi^2 e^{u/2}\,ds+\int_D|\nabla\chi|^2/\varepsilon\,dA`。 -/
theorem weighted_iso_explicit {ε a : ℝ} (hε : 0 < ε) {χ u : Scalar}
    (hχ : Test χ) (hu : Test u) {V : ℂ → ℂ} (hV : ∀ x ∈ X, ContDiffAt ℝ 1 V x)
    (hb : ∀ x ∈ X, χ x ≠ 0 → ‖V x‖ ≤ exp (u x / 2) ∧
      a * exp (u x) ≤ (fderiv ℝ V x 1).re + (fderiv ℝ V x Complex.I).im) :
    (a-ε) * (∫ x, χ x ^ 2 * exp (u x) ∂area) ≤
      (∫ x, χ x ^ 2 * exp (u x / 2) ∂ds) + ∫ x, ‖∇ χ x‖^2 / ε ∂area := by
  let F (x : ℂ) := χ x ^ 2 • V x
  have hF (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 1 F x := ((hχ x hx).pow 2).smul (hV x hx)
  have hc : ContinuousOn F X := fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hD : Integrable (areaDiv F) area := by
    apply int_area
    intro x hx
    have h := (hF x hx).continuousAt_fderiv (by decide)
    exact ((h.clm_apply continuousAt_const).re.add
      (h.clm_apply continuousAt_const).im).continuousWithinAt
  have hline : (∫ x, areaDiv F x ∂area) ≤ ∫ x, χ x ^ 2 * exp (u x / 2) ∂ds := by
    refine (flux_general F hF).symm.trans_le ?_
    apply integral_mono_ae (int_ds ((hc.mono sphere_subset_closedBall).inner continuousOn_id))
      (int_ds ((hχ.trace.pow 2).mul (hu.trace.div_const 2).rexp))
    filter_upwards [ds_mem] with x hx
    change inner ℝ (χ x^2 • V x) x ≤ χ x^2 * exp (u x / 2)
    rw [real_inner_smul_left]
    by_cases hz : χ x = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans ?_) (sq_nonneg _)
    rw [mem_sphere_zero_iff_norm.mp hx, mul_one]
    exact (hb x (sphere_subset_closedBall hx) hz).1
  have hi : Integrable (fun x ↦ ‖∇ χ x‖^2 / ε) area :=
    int_area ((hχ.grad.norm.pow 2).div_const ε)
  have hj : Integrable (fun x ↦ χ x^2 * exp (u x)) area :=
    int_area ((hχ.cont.pow 2).mul hu.cont.rexp)
  refine le_trans ?_ (add_le_add hline le_rfl)
  rw [← integral_const_mul,← integral_add hD hi]
  apply integral_mono_ae (hj.const_mul _) (hD.add hi)
  filter_upwards [area_mem] with x hx
  have hh := (hχ x hx).differentiableAt one_ne_zero
  have hg : fderiv ℝ (fun z ↦ χ z ^ 2) x (V x) = 2*χ x*inner ℝ (∇ χ x) (V x) := by
    rw [(hh.hasFDerivAt.pow 2).fderiv,inner_gradient_left]
    norm_num
  change (a-ε)*(χ x ^ 2 * exp (u x)) ≤
    areaDiv (fun z ↦ χ z ^ 2 • V z) x + ‖∇ χ x‖^2/ε
  rw [areaDiv_smul ((hχ x hx).pow 2 |>.differentiableAt one_ne_zero)
    ((hV x hx).differentiableAt one_ne_zero),hg]
  by_cases hz : χ x = 0
  · simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,zero_add]
    positivity
  have hd : a * exp (u x) ≤ areaDiv V x := (hb x hx hz).2
  linarith only [weighted_cross hε (χ x) (∇ χ x) (V x) (hb x hx hz).1,
    mul_le_mul_of_nonneg_left hd (sq_nonneg (χ x))]

/-- **固定权函数的条件性等周估计**　给定 $`\varepsilon>0` 和
$`\chi\in C^2(\mathbb C,\mathbb R)`，存在 $`C\in\mathbb R`，使对任意圆盘测试函数
$`u`、$`a\in\mathbb R` 及在闭盘各点附近为 $`C^1` 的向量场
$`V:\mathbb C\to\mathbb C`，若 $`|V|\le e^{u/2}` 且
$`\operatorname{div}V\ge a e^u` 于 $`X\cap\{\chi\ne0\}`，则
$`(a-\varepsilon)\int_D\chi^2 e^u\,dA\le\int_Y\chi^2 e^{u/2}\,ds+C`。 -/
theorem weighted_iso {ε : ℝ} (hε : 0 < ε) (χ : Scalar) (hχ : ContDiff ℝ 2 χ) :
    ∃ C : ℝ, ∀ u : Scalar, Test u → ∀ (a : ℝ) (V : ℂ → ℂ),
      (∀ x ∈ X, ContDiffAt ℝ 1 V x) →
      (∀ x ∈ X, χ x ≠ 0 → ‖V x‖ ≤ exp (u x / 2) ∧
        a * exp (u x) ≤ (fderiv ℝ V x 1).re + (fderiv ℝ V x Complex.I).im) →
      (a-ε) * (∫ x, χ x ^ 2 * exp (u x) ∂area) ≤
        (∫ x, χ x ^ 2 * exp (u x / 2) ∂ds) + C :=
  ⟨_,fun _ hu _ _ hV hb ↦
    weighted_iso_explicit hε (fun _ _ ↦ hχ.contDiffAt.of_le (by decide)) hu hV hb⟩

end GeometricAnalysis.NegativeLiouville
end
