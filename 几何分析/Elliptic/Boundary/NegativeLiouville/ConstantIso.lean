module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.WeightedIso
public import «几何分析».DiskAnalysis.ComplexDerivatives
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option doc.verso true

/-!
# 常负曲率圆盘度量的加权等周估计

记 $`D=B_1(0)\subset\mathbb C`、$`X=\overline D`、$`Y=\partial D`。
对 $`a>0` 及全纯函数 $`F`，令
$`V=2\overline{F'}F/(a(1-|F|^2))`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace TauCeti
open scoped Topology ComplexConjugate Gradient
open GeometricAnalysis.DiskTools.Neumann GeometricAnalysis.ComplexDerivatives
namespace GeometricAnalysis.NegativeLiouville

@[expose] def isoField (a : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  2 * conj (deriv F z) * F z / ((a:ℂ)*(1-F z*conj (F z)))

variable {F : ℂ → ℂ} {a : ℝ} {z : ℂ}

/-- **圆盘向量场的散度与 Wirtinger 导数**　对任意 $`C^1` 向量场
$`W:\mathbb C\to\mathbb C` 和任意 $`z\in\mathbb C`，有
$`\operatorname{div} W(z)=2\Re W_z(z)`。等式按 Lean 的全定义导数对任意函数也成立。 -/
theorem planar_div_dz (W : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ W z 1).re + (fderiv ℝ W z Complex.I).im = 2 * (dz W z).re := by
  simp [dz,wirtingerDeriv_apply]

/-- **展开映射给出的向量场的导数**　若 $`a>0`，
$`F:\mathbb C\to\mathbb C` 在 $`z\in\mathbb C` 附近全纯且 $`|F(z)|<1`，
则 $`V` 在 $`z` 附近为 $`C^1`，
且 $`V_z(z)=2|F'(z)|^2/(a(1-|F(z)|^2)^2)`。 -/
theorem isoField_dz (ha : 0 < a) (hf : AnalyticAt ℂ F z) (hb : ‖F z‖ < 1) :
    ContDiffAt ℝ 1 (isoField a F) z ∧
    dz (isoField a F) z = ((2*‖deriv F z‖^2/(a*(1-‖F z‖^2)^2):ℝ):ℂ) := by
  let D := fun x ↦ (a:ℂ)*(1-F x*conj (F x))
  let N := fun x ↦ 2*conj (deriv F x)*F x
  have hf₁ : ContDiffAt ℝ 1 F z := hf.contDiffAt.restrict_scalars ℝ
  have hf₂ : ContDiffAt ℝ 1 (deriv F) z := hf.deriv.contDiffAt.restrict_scalars ℝ
  have hg₁ : ContDiffAt ℝ 1 (fun x ↦ conj (F x)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hf₁
  have hg₂ : ContDiffAt ℝ 1 (fun x ↦ conj (deriv F x)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hf₂
  have hD : ContDiffAt ℝ 1 D z :=
    contDiffAt_const.mul (contDiffAt_const.sub (hf₁.mul hg₁))
  have hN : ContDiffAt ℝ 1 N z := (contDiffAt_const.mul hg₂).mul hf₁
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd : 0 < 1-‖F z‖^2 := by nlinarith [norm_nonneg (F z)]
  have he : 1-F z*conj (F z) = ((1-‖F z‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    rfl
  have hn : 1-F z*conj (F z) ≠ 0 :=
    he.trans_ne (Complex.ofReal_ne_zero.mpr hd.ne')
  have hD₀ : D z ≠ 0 := mul_ne_zero ha' hn
  have hV : ContDiffAt ℝ 1 (isoField a F) z := by
    unfold isoField
    simp only [div_eq_mul_inv]
    exact hN.mul (hD.inv hD₀)
  refine ⟨hV,?_⟩
  have hcg {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z) : dz (fun x ↦ conj (g x)) z = 0 := by
    simp [dz,wirtingerDeriv_conj_comp_apply,hg.differentiableAt.conjWirtingerDeriv_eq_zero]
  have hdz : dz F z = deriv F z := by rw [dz,hf.differentiableAt.wirtingerDeriv_eq_fderiv]; rfl
  have hd₁ := hf₁.differentiableAt one_ne_zero
  have hc₁ := hg₁.differentiableAt one_ne_zero
  have hc₂ := hg₂.differentiableAt one_ne_zero
  have heq : (fun x ↦ isoField a F x * D x) =ᶠ[𝓝 z] N := by
    filter_upwards [hD.continuousAt.eventually_ne hD₀] with x hx using div_mul_cancel₀ _ hx
  have hj := dz_congr heq
  rw [dz_mul (hV.differentiableAt one_ne_zero) (hD.differentiableAt one_ne_zero)] at hj
  unfold D N at hj
  rw [dz_mul (differentiableAt_const (a:ℂ))
        ((differentiableAt_const 1).fun_sub (hd₁.fun_mul hc₁)),
    dz_sub (differentiableAt_const 1) (hd₁.fun_mul hc₁),
    dz_mul hd₁ hc₁,dz_mul (hc₂.const_mul 2) hd₁,dz_mul (differentiableAt_const 2) hc₂,
    dz_const,dz_const,dz_const,hcg hf,hcg hf.deriv,hdz] at hj
  apply mul_right_cancel₀ hD₀
  rw [eq_sub_iff_add_eq.mpr hj]
  change _ - (2 * conj (deriv F z) * F z / ((a:ℂ)*(1-F z*conj (F z)))) * _ = _
  unfold D
  rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    ← Complex.mul_conj',Complex.ofReal_pow,← he]
  push_cast
  field_simp
  ring

/-- **展开映射的通量向量场**　取 $`a>0,u\in\mathbb R`，
设 $`F:\mathbb C\to\mathbb C` 在 $`z\in\mathbb C` 附近全纯，
且 $`|F(z)|<1,\ a^2e^u=4|F'(z)|^2/(1-|F(z)|^2)^2`。
则 $`V` 在 $`z` 附近为 $`C^1`，且
$`|V(z)|\le e^{u/2},\ \operatorname{div}V(z)=ae^u`。 -/
theorem isoField_spec {u : ℝ} (ha : 0 < a) (hf : AnalyticAt ℂ F z)
    (hb : ‖F z‖ < 1) (hm : a^2 * exp u = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) :
    ContDiffAt ℝ 1 (isoField a F) z ∧ ‖isoField a F z‖ ≤ exp (u/2) ∧
      (fderiv ℝ (isoField a F) z 1).re + (fderiv ℝ (isoField a F) z Complex.I).im =
        a * exp u := by
  obtain ⟨hV,hD⟩ := isoField_dz ha hf hb
  have hd : 0 < 1-‖F z‖^2 := by nlinarith [norm_nonneg (F z)]
  refine ⟨hV,?_,?_⟩
  · have he : 2*‖deriv F z‖ = exp (u/2)*(a*(1-‖F z‖^2)) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,sq (exp _),← exp_add,add_halves,mul_pow]
      linarith only [(eq_div_iff (pow_ne_zero _ hd.ne')).mp hm]
    have h : 1-F z*conj (F z) = ((1-‖F z‖^2:ℝ):ℂ) := by
      rw [Complex.mul_conj']
      push_cast
      rfl
    rw [isoField,h,norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hd.le,Complex.norm_ofNat,Complex.norm_conj,
      div_le_iff₀ (mul_pos ha hd),← he]
    exact mul_le_of_le_one_right (by positivity) hb.le
  rw [planar_div_dz,hD,Complex.ofReal_re]
  field_simp
  linarith only [(eq_div_iff (pow_ne_zero _ hd.ne')).mp hm]

/-- **由展开映射得到开盘内的因子正则性**　若 $`a>0`，
$`w:\mathbb C\to\mathbb R`，$`F:\mathbb C\to\mathbb C` 在 $`D` 全纯，
且 $`|F|<1,\ a^2e^w=4|F'|^2/(1-|F|^2)^2` 于 $`D`，
则 $`w` 在 $`D` 上为 $`C^1`。 -/
theorem isoFactor_reg {w : Scalar} (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      a^2 * exp (w z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2)
    (hz : z ∈ ball (0:ℂ) 1) : ContDiffAt ℝ 1 w z := by
  let H := fun x ↦ 4 * ‖deriv F x‖^2 / (1-‖F x‖^2)^2 / a^2
  have he (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : H x = exp (w x) := by
    unfold H
    rw [← (hm x hx).2,mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
  have hF : ContDiffAt ℝ 1 F z := (hf z hz).contDiffAt.restrict_scalars ℝ
  have hF' : ContDiffAt ℝ 1 (deriv F) z := (hf z hz).deriv.contDiffAt.restrict_scalars ℝ
  have hd : 0 < 1-‖F z‖^2 := by nlinarith [(hm z hz).1,norm_nonneg (F z)]
  have hH : ContDiffAt ℝ 1 H z := ((contDiffAt_const.mul (hF'.norm_sq ℝ)).div
    ((contDiffAt_const.sub (hF.norm_sq ℝ)).pow 2) (pow_ne_zero _ hd.ne')).div_const _
  refine (hH.log ((he z hz).trans_ne (exp_pos _).ne')).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.eventually_mem hz] with x hx
  exact (log_exp _).symm.trans (congrArg log (he x hx).symm)

/-- **径向收缩落在开圆盘中**　若 $`0<r<1`，则对每个 $`z\in X` 有
$`rz\in D`。 -/
theorem iso_shrink {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hz : z ∈ X) :
    r • z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
  exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr'

/-- **闭盘有限测度的径向收缩极限**　设 $`\mu` 为支于 $`X` 的有限 Borel 测度，
实函数 $`f,g` 在 $`X` 连续。则
$`\lim_{r\to1^-}\int g(z) f(rz)\,d\mu(z)=\int g(z)f(z)\,d\mu(z)`。 -/
theorem iso_shrink_limit {μ : Measure ℂ} [IsFiniteMeasure μ] (hs : ∀ᵐ z ∂μ, z ∈ X)
    {g f : Scalar} (hg : ContinuousOn g X) (hf : ContinuousOn f X) :
    Tendsto (fun r : ℝ ↦ ∫ x, g x * f (r • x) ∂μ) (𝓝[<] 1)
      (𝓝 (∫ x, g x * f x ∂μ)) := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hg
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |A| * |B|)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hpos] with r hr
    have hc : ContinuousOn (fun x ↦ g x * f (r • x)) X :=
      hg.mul (hf.comp (show Continuous (fun z : ℂ ↦ r • z) by fun_prop).continuousOn
        fun _ hx ↦ ball_subset_closedBall (iso_shrink hr.1 hr.2 hx))
    have hi := hc.integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [hpos] with r hr
    filter_upwards [hs] with x hx
    rw [norm_mul]
    exact mul_le_mul ((hA x hx).trans (le_abs_self _))
      ((hB _ (ball_subset_closedBall (iso_shrink hr.1 hr.2 hx))).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  filter_upwards [hs] with x hx
  have ht : Tendsto (fun r : ℝ ↦ r • x) (𝓝[<] 1) (𝓝[X] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hpos.mono fun _ hr ↦
      ball_subset_closedBall (iso_shrink hr.1 hr.2 hx)⟩
    have hc : ContinuousAt (fun r : ℝ ↦ r • x) 1 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  exact ((hf x hx).tendsto.comp ht).const_mul _

/-- **带显式余项的常负曲率加权等周估计**

取 $`\varepsilon,a>0`，设 $`\chi` 是圆盘测试函数，
$`w:\mathbb C\to\mathbb R` 在 $`X` 上连续，
$`F:\mathbb C\to\mathbb C` 在 $`D` 全纯。若在 $`D` 有
$`|F|<1,\ a^2e^w=4|F'|^2/(1-|F|^2)^2`，则
$`(a-\varepsilon)\int_D \chi^2 e^w\,dA\le\int_Y\chi^2e^{w/2}\,ds+
\varepsilon^{-1}\int_D|\nabla\chi|^2\,dA`。 -/
theorem constant_iso_explicit {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {χ w : Scalar} (hχ : Test χ) (hw : ContinuousOn w X) {F : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      a^2 * exp (w z) = 4 * ‖deriv F z‖^2/(1-‖F z‖^2)^2) :
    (a-ε)*(∫ x, χ x ^ 2 * exp (w x) ∂area) ≤ (∫ x, χ x ^ 2 * exp (w x/2) ∂ds)+
      ∫ x, ‖∇ χ x‖^2/ε ∂area := by
  let C := ∫ x, ‖∇ χ x‖^2/ε ∂area
  have hχ₂ : ContinuousOn (fun x ↦ χ x^2) X := hχ.cont.pow 2
  have hA := iso_shrink_limit area_mem hχ₂ hw.rexp
  have hB := iso_shrink_limit (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx)
    hχ₂ (hw.div_const 2).rexp
  have ht : Tendsto (fun r : ℝ ↦ r*a - ε) (𝓝[<] 1) (𝓝 (a-ε)) := by
    have h : ContinuousAt (fun r : ℝ ↦ r*a - ε) 1 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  refine le_of_tendsto_of_tendsto (ht.mul hA) (hB.add_const C) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with r hr hr'
  let R := fun z : ℂ ↦ r • z
  have hs (z : ℂ) (hz : z ∈ X) : R z ∈ ball (0:ℂ) 1 := iso_shrink hr hr' hz
  have hR : ContDiff ℝ 1 R := by unfold R; fun_prop
  have hu : Test (w ∘ R) := fun z hz ↦
    (isoFactor_reg ha hf hm (hs z hz)).comp z hR.contDiffAt
  have hV (z : ℂ) (hz : z ∈ X) := isoField_spec ha
    (hf _ (hs z hz)) (hm _ (hs z hz)).1 (hm _ (hs z hz)).2
  refine weighted_iso_explicit (a := r*a) (V := isoField a F ∘ R) hε hχ hu
    (fun z hz ↦ (hV z hz).1.comp z hR.contDiffAt) ?_
  intro z hz _
  obtain ⟨hreg,hb,hd⟩ := hV z hz
  refine ⟨hb,le_of_eq ?_⟩
  have hdR : HasFDerivAt R (r • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_smul r
  rw [fderiv_comp z (hreg.differentiableAt one_ne_zero) hdR.differentiableAt,hdR.fderiv]
  change r*a*exp (w (R z)) = (fderiv ℝ (isoField a F) (R z) (r • (1:ℂ))).re +
    (fderiv ℝ (isoField a F) (R z) (r • Complex.I)).im
  simp only [map_smul,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  linear_combination -r * hd

/-- **常负曲率展开度量的加权等周估计**

取 $`\varepsilon,a>0`、$`\chi\in C^2(\mathbb C,\mathbb R)`。存在 $`C\in\mathbb R`，
使任意在 $`X` 上连续的实函数 $`w` 与在 $`D` 全纯的映射
$`F:\mathbb C\to\mathbb C`，若在 $`D` 有
$`|F|<1,\ a^2e^w=4|F'|^2/(1-|F|^2)^2`，则
$`(a-\varepsilon)\int_D \chi^2 e^w\,dA\le\int_Y \chi^2e^{w/2}\,ds+C`。 -/
theorem constant_iso {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (χ : Scalar) (hχ : ContDiff ℝ 2 χ) :
    ∃ C : ℝ, ∀ w : Scalar, ContinuousOn w X → ∀ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (ball (0:ℂ) 1) →
      (∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
        a^2 * exp (w z) = 4 * ‖deriv F z‖^2/(1-‖F z‖^2)^2) →
      (a-ε)*(∫ x, χ x ^ 2 * exp (w x) ∂area) ≤ (∫ x, χ x ^ 2 * exp (w x/2) ∂ds)+C := by
  refine ⟨∫ x, ‖∇ χ x‖^2/ε ∂area,?_⟩
  intro w hw F hf hm
  exact constant_iso_explicit hε ha (fun _ _ ↦ hχ.contDiffAt.of_le (by decide)) hw hf hm

end GeometricAnalysis.NegativeLiouville
end
