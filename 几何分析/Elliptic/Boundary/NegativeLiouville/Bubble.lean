module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import «几何分析».DiskAnalysis.Auxiliary
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# 负曲率上半平面标准泡的方程及质量
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
namespace GeometricAnalysis.NegativeLiouville

/-- **超临界半平面标准泡的参数**

$`K=-\kappa<0`，$`h/\sqrt\kappa>1`，$`\lambda>0`，$`\xi\in\mathbb R`。 -/
structure HalfBubble where
  κ : ℝ
  h : ℝ
  l : ℝ
  ξ : ℝ
  hκ : 0 < κ
  hl : 0 < l
  supercrit : 1 < h / √κ

namespace HalfBubble
variable (w : HalfBubble)

@[expose] def b : ℝ := w.l * (w.h / √w.κ)
@[expose] def center : ℂ := ⟨w.ξ, -w.b⟩
@[expose] def q (y : ℝ) : ℝ := (y + w.b) ^ 2 - w.l ^ 2
@[expose] def den (z : ℂ) : ℝ := ‖z - w.center‖ ^ 2 - w.l ^ 2

/-- **负曲率标准泡**
令 $`b=\lambda h/\sqrt\kappa`，$`Q(z)=|z-\xi+ib|^2-\lambda^2`。
在 $`\operatorname{Im}z\ge0` 上取
$`u(z)=2\log\big(2\lambda/(\sqrt\kappa\,Q(z))\big)`。 -/
@[expose] def u (z : ℂ) : ℝ :=
  2 * (log (2 * w.l / √w.κ) - log (w.den z))

/-- **标准泡的中心高度**　对任意超临界标准泡，$`0<\lambda<b`。 -/
theorem height : 0 < w.l ∧ w.l < w.b :=
  ⟨w.hl, lt_mul_of_one_lt_right w.hl w.supercrit⟩

/-- **水平切片尺度的正性**　对任意超临界标准泡及 $`y\ge0`，
$`q(y)=(y+b)^2-\lambda^2>0`。 -/
theorem q_pos {y : ℝ} (hy : 0 ≤ y) : 0 < w.q y :=
  sub_pos.mpr (pow_lt_pow_left₀ (by linarith [w.height.2] : w.l < y + w.b)
    w.hl.le (by decide))

/-- **分母的坐标表示**　对任意超临界标准泡及 $`z=x+iy\in\mathbb C`，
$`Q(z)=q(y)+(x-\xi)^2`。 -/
theorem den_eq (z : ℂ) : w.den z = w.q z.im + (z.re - w.ξ) ^ 2 := by
  simp [den, center, Complex.sq_norm, Complex.normSq_apply, q]
  ring

/-- **分母在闭半平面上的正性**　对任意超临界标准泡及 $`\operatorname{Im}z\ge0`，
$`Q(z)>0`。 -/
theorem den_pos {z : ℂ} (hz : 0 ≤ z.im) : 0 < w.den z := by
  rw [w.den_eq]
  exact add_pos_of_pos_of_nonneg (w.q_pos hz) (sq_nonneg _)

/-- **标准泡的内外质量密度**

对任意超临界标准泡及 $`\operatorname{Im}z\ge0`，
$`\kappa e^{u(z)}=4\lambda^2/Q(z)^2`，$`he^{u(z)/2}=2b/Q(z)`。 -/
theorem densities {z : ℂ} (hz : 0 ≤ z.im) :
    w.κ * exp (w.u z) = 4 * w.l ^ 2 / w.den z ^ 2 ∧
    w.h * exp (w.u z / 2) = 2 * w.b / w.den z := by
  have hk := w.hκ
  have hl := w.hl
  have hp := w.den_pos hz
  have he : exp (w.u z / 2) = 2 * w.l / √w.κ / w.den z := by
    rw [u, mul_div_cancel_left₀ _ two_ne_zero, exp_sub, exp_log (by positivity), exp_log hp]
  constructor
  · rw [show exp (w.u z) = exp (w.u z / 2) ^ 2 by rw [sq, ← exp_add, add_halves], he,
      div_pow, div_pow, Real.sq_sqrt hk.le]
    field_simp
    ring
  · rw [he, b]
    ring

/-- **负曲率标准泡的竖直积分**

对任意超临界标准泡，$`\lambda^2 q(y)^{-3/2}\in L^1(0,\infty)` 且
$`\int_0^\infty \lambda^2 q(y)^{-3/2}\,dy=b/\sqrt{q(0)}-1`。 -/
theorem vertical :
    IntegrableOn (fun y ↦ w.l ^ 2 / (√(w.q y)) ^ 3) (Ioi (0 : ℝ)) ∧
    (∫ y in Ioi (0 : ℝ), w.l ^ 2 / (√(w.q y)) ^ 3) = w.b / √(w.q 0) - 1 := by
  let F (y : ℝ) := -((y + w.b) / √(w.q y))
  let f (y : ℝ) := w.l ^ 2 / (√(w.q y)) ^ 3
  have hd (y : ℝ) (hy : y ∈ Ici (0 : ℝ)) : HasDerivAt F (f y) y := by
    have ht := w.q_pos hy
    have hs := Real.sqrt_pos_of_pos ht
    have h := (hasDerivAt_id' y).add_const w.b
    have hq : HasDerivAt w.q (2 * (y + w.b)) y := by
      convert! (h.fun_pow 2).sub_const (w.l ^ 2) using 1
      norm_num
    convert! (h.fun_div (hq.sqrt ht.ne') hs.ne').neg using 1
    unfold f
    field_simp
    rw [Real.sq_sqrt ht.le, q]
    ring
  have hn (y : ℝ) (_ : y ∈ Ioi (0 : ℝ)) : 0 ≤ f y := by unfold f; positivity
  have hm : Tendsto (fun y : ℝ ↦ y + w.b) atTop atTop :=
    tendsto_atTop_add_const_right atTop w.b tendsto_id
  have ht : Tendsto F atTop (𝓝 (-1)) := by
    have h := (((hm.const_div_atTop w.l).pow 2).const_sub 1).sqrt.inv₀ (by simp)
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_one, inv_one] at h
    refine h.neg.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0), eventually_ge_atTop 0] with y hy hy0
    have hq := w.q_pos hy0
    change 0 < y + w.b at hy
    change -(√(1 - (w.l / (y + w.b)) ^ 2))⁻¹ = -((y + w.b) / √(w.q y))
    rw [show 1 - (w.l / (y + w.b)) ^ 2 = w.q y / (y + w.b) ^ 2 by unfold q; field_simp,
      Real.sqrt_div hq.le, Real.sqrt_sq hy.le, inv_div]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  change (∫ y in Ioi (0 : ℝ), f y) = _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
  unfold F
  simp
  ring

/-- **负曲率标准泡的边界质量**

任意超临界标准泡均满足 $`h e^{u/2}\in L^1(\mathbb R)` 和
$`\int_{\mathbb R}h e^{u/2}\,dx=2\pi b/\sqrt{q(0)}`。 -/
theorem boundary_mass :
    Integrable (fun x : ℝ ↦ w.h * exp (w.u (x : ℂ) / 2)) ∧
    (∫ x : ℝ, w.h * exp (w.u (x : ℂ) / 2)) = 2 * π * (w.b / √(w.q 0)) := by
  let r := √(w.q 0)
  have hr : 0 < r := Real.sqrt_pos_of_pos (w.q_pos le_rfl)
  have hb := w.hl.trans w.height.2
  let g (t : ℝ) := (1 + t ^ 2)⁻¹
  have he (x : ℝ) : w.h * exp (w.u (x : ℂ) / 2) = (2 * w.b / r ^ 2) * g ((x-w.ξ)/r) := by
    rw [(w.densities (z := x) (by simp)).2, den_eq, Complex.ofReal_re, Complex.ofReal_im,
      ← show r ^ 2 = w.q 0 from Real.sq_sqrt (w.q_pos le_rfl).le]
    unfold g
    field_simp
  suffices heq : (∫ x : ℝ, w.h * exp (w.u (x : ℂ) / 2)) = 2 * π * (w.b / r) from
    ⟨Integrable.of_integral_ne_zero (heq.trans_ne (by positivity)), heq⟩
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ g (x / r)) w.ξ,
    Measure.integral_comp_div g, abs_of_pos hr, smul_eq_mul]
  unfold g
  rw [integral_univ_inv_one_add_sq]
  field_simp

/-- **负曲率标准泡的内部质量**

令 $`H=\{z\in\mathbb C:\operatorname{Im}z>0\}`。任意超临界标准泡满足
$`\kappa e^u\in L^1(H)` 和
$`\int_H\kappa e^u\,dx\,dy=2\pi(b/\sqrt{q(0)}-1)`。 -/
theorem interior_mass :
    IntegrableOn (fun z : ℂ ↦ w.κ * exp (w.u z)) {z : ℂ | 0 < z.im} ∧
    (∫ z in {z : ℂ | 0 < z.im}, w.κ * exp (w.u z)) = 2 * π * (w.b / √(w.q 0) - 1) := by
  let F (p : ℝ × ℝ) := 4 * w.l ^ 2 / (w.q p.2 + (p.1 - w.ξ) ^ 2) ^ 2
  let f (y : ℝ) := w.l ^ 2 / (√(w.q y)) ^ 3
  have hl := w.hl
  have hs (y : ℝ) (hy : 0 < y) : (∫ x : ℝ, F (x, y)) = 2 * π * f y := by
    have hp := w.q_pos hy.le
    have h := LiZhu.integral_div_sq_add_sq_sq (Real.sqrt_pos_of_pos hp) w.ξ (4 * w.l ^ 2)
    rw [Real.sq_sqrt hp.le] at h
    exact h.trans (by unfold f; ring)
  have he : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), (∫ x : ℝ, F (x,y)) = 2 * π * f y :=
    (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hs y hy
  have hFi : Integrable F ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable F := by unfold F q; fun_prop
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with y h hy
      apply Integrable.of_integral_ne_zero
      rw [h]
      have hq := w.q_pos (le_of_lt (show 0 < y from hy))
      unfold f
      positivity
    · have hn (p : ℝ × ℝ) : 0 ≤ F p := by unfold F; positivity
      simp only [Real.norm_of_nonneg (hn _)]
      exact (w.vertical.1.const_mul (2 * π)).congr (EventuallyEq.symm he)
  have hm : (∫ z in {z : ℂ | 0 < z.im}, w.κ * exp (w.u z)) =
      2 * π * (w.b / √(w.q 0) - 1) := by
    calc
      _ = ∫ z in Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi (0 : ℝ)),
            F (Complex.measurableEquivRealProd z) := by
        have hpre : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Ioi (0 : ℝ)) =
            {z : ℂ | 0 < z.im} := by ext z; simp [Complex.measurableEquivRealProd_apply]
        rw [hpre]
        refine setIntegral_congr_fun (by measurability) fun z hz ↦ ?_
        rw [(w.densities (show 0 < z.im from hz).le).1, den_eq]
        simp [F, Complex.measurableEquivRealProd_apply]
      _ = ∫ p in univ ×ˢ Ioi (0 : ℝ), F p :=
        Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding F _
      _ = ∫ y in Ioi (0 : ℝ), ∫ x : ℝ, F (x, y) := by
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
        exact integral_prod_symm F hFi
      _ = ∫ y in Ioi (0 : ℝ), 2 * π * f y := integral_congr_ae he
      _ = _ := by rw [integral_const_mul, ← w.vertical.2]
  refine ⟨Integrable.of_integral_ne_zero (hm.trans_ne ?_), hm⟩
  have hb := w.hl.trans w.height.2
  have hr := Real.sqrt_pos_of_pos (w.q_pos (y := 0) le_rfl)
  have hlt : √(w.q 0) < w.b := by
    have hs := Real.sq_sqrt (w.q_pos (y := 0) le_rfl).le
    have hlt : w.q 0 < w.b ^ 2 := by
      rw [q, zero_add]; exact sub_lt_self _ (sq_pos_of_pos w.hl)
    nlinarith
  have ht := sub_pos.mpr ((one_lt_div hr).mpr hlt)
  positivity

/-- **负曲率标准泡的质量差**

对任意 $`\kappa,\lambda>0`，$`h/\sqrt\kappa>1`，$`\xi\in\mathbb R`
所给标准泡，$`\int_{\mathbb R}h e^{u/2}-\int_H\kappa e^u=2\pi`。 -/
theorem mass_difference :
    (∫ x : ℝ, w.h * exp (w.u (x : ℂ) / 2)) -
    (∫ z in {z : ℂ | 0 < z.im}, w.κ * exp (w.u z)) = 2 * π := by
  rw [w.boundary_mass.2, w.interior_mass.2]
  ring

/-- **标准泡分母的微分恒等式**　对任意超临界标准泡和 $`z\in\mathbb C`，
$`Q` 在 $`z` 处光滑，$`\nabla Q(z)=2(z-\xi+ib)` 且 $`\Delta Q(z)=4`。 -/
theorem den_jet (z : ℂ) : ContDiffAt ℝ ∞ w.den z ∧
    ∇ w.den z = (2 : ℝ) • (z - w.center) ∧ Δ w.den z = 4 := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z - w.center‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  refine ⟨(hn.sub contDiff_const).contDiffAt, ?_, ?_⟩
  · have hd := (TauCeti.hasGradientAt_norm_sq_sub w.center z).hasFDerivAt.sub_const (w.l ^ 2)
    exact hd.hasGradientAt.gradient.trans ((toDual ℝ ℂ).symm_apply_apply _)
  · change Δ ((fun z : ℂ ↦ ‖z - w.center‖ ^ 2) - (fun _ : ℂ ↦ w.l ^ 2)) z = _
    have hn2 : ContDiffAt ℝ 2 (fun z : ℂ ↦ ‖z - w.center‖ ^ 2) z :=
      hn.contDiffAt.of_le (by simp)
    rw [hn2.laplacian_sub contDiffAt_const, TauCeti.laplacian_norm_sub_sq,
      Complex.finrank_real_complex, laplacian_const]
    norm_num

/-- **负曲率上半平面方程**

任意超临界标准泡 $`u` 在闭上半平面各点附近光滑，并在
$`\operatorname{Im}z\ge0` 满足 $`-\Delta u(z)=-2\kappa e^{u(z)}`。 -/
theorem equation {z : ℂ} (hz : 0 ≤ z.im) :
    ContDiffAt ℝ ∞ w.u z ∧ -Δ w.u z = -2 * w.κ * exp (w.u z) := by
  obtain ⟨hc,hg,hl⟩ := w.den_jet z
  have hp := w.den_pos hz
  have hc2 := hc.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have hd : ContDiffAt ℝ ∞ (fun x ↦ log (w.den x)) z := hc.log hp.ne'
  let g := fun _ : ℂ ↦ log (2 * w.l / √w.κ)
  have hconst : ContDiffAt ℝ 2 g z := contDiffAt_const
  have hlog : ContDiffAt ℝ 2 (fun x ↦ log (w.den x)) z := hd.of_le (by simp)
  refine ⟨contDiffAt_const.mul (contDiffAt_const.sub hd), ?_⟩
  have hsub : ContDiffAt ℝ 2 (g - fun x ↦ log (w.den x)) z := hconst.sub hlog
  rw [mul_assoc, (w.densities hz).1]
  change -Δ ((2 : ℝ) • (g - fun x ↦ log (w.den x))) z = _
  rw [laplacian_smul _ hsub, hconst.laplacian_sub hlog, hc2.laplacian_log hp.ne', hl, hg,
    norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num),
    show ‖z - w.center‖ ^ 2 = w.den z + w.l ^ 2 from (sub_add_cancel _ _).symm]
  unfold g
  rw [laplacian_const, Pi.zero_apply, smul_eq_mul]
  field_simp
  ring

/-- **负曲率上半平面外法向边界条件**

任意超临界标准泡 $`u` 在所有 $`x\in\mathbb R` 满足
$`D u(x)[-i]=\partial_\nu u(x)=2h e^{u(x)/2}`。 -/
theorem boundary_equation (x : ℝ) :
    fderiv ℝ w.u (x : ℂ) (-Complex.I) = 2 * w.h * exp (w.u (x : ℂ) / 2) := by
  obtain ⟨hc,hg,_⟩ := w.den_jet (x : ℂ)
  have hp := w.den_pos (z := x) (by simp)
  have h := ((hc.differentiableAt (by simp)).hasFDerivAt.log hp.ne').const_sub
    (log (2 * w.l / √w.κ))
  have hd := (h.const_smul (2:ℝ)).fderiv
  have hv : fderiv ℝ w.den (x : ℂ) (-Complex.I) = -2 * w.b := by
    rw [← inner_gradient_left, hg, real_inner_smul_left]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, center]
  rw [mul_assoc, (w.densities (z := x) (by simp)).2]
  change fderiv ℝ ((2 : ℝ) • fun z ↦ log (2 * w.l / √w.κ) - log (w.den z)) (x : ℂ) _ = _
  rw [hd]
  change 2 * -( (w.den x)⁻¹ * fderiv ℝ w.den (x : ℂ) (-Complex.I)) = _
  rw [hv]
  ring

end HalfBubble
end GeometricAnalysis.NegativeLiouville
end
