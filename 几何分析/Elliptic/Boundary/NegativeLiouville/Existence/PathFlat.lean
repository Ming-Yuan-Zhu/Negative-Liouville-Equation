module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathLength

public import Mathlib.Analysis.Complex.HasPrimitives

set_option doc.verso true

/-!
# 平坦圆盘的面积与周长
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann GeometricAnalysis.ComplexDerivatives TauCeti
open scoped ComplexConjugate Laplacian

variable {F : ℂ → ℂ} {w : Scalar}

/-- **平坦度量的圆盘展开**　若 $`w:D\to\mathbb R` 调和，则存在圆盘上的全纯映射
$`F` 满足 $`|F'(z)|=e^{w(z)/2}` 对所有 $`z\in D` 成立。 -/
theorem flat_development (hw : HarmonicOnNhd w (ball 0 1)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball 0 1) ∧
      ∀ z ∈ ball 0 1, ‖deriv F z‖ = exp (w z / 2) := by
  obtain ⟨W,hW,hre⟩ := hw.exists_analyticOnNhd_ball_re_eq
  have hf : DifferentiableOn ℂ (fun z ↦ Complex.exp (W z / 2)) (ball 0 1) :=
    fun z hz ↦ (((hW z hz).differentiableAt.div_const _).cexp).differentiableWithinAt
  obtain ⟨F,hF⟩ := hf.isExactOn_ball
  have hd : DifferentiableOn ℂ F (ball 0 1) := fun z hz ↦
    (hF z hz).differentiableAt.differentiableWithinAt
  refine ⟨F, hd.analyticOnNhd isOpen_ball, fun z hz ↦ ?_⟩
  rw [(hF z hz).deriv, Complex.norm_exp, Complex.div_ofNat_re]
  exact congrArg (fun t ↦ exp (t / 2)) (hre hz)

/-- **圆盘展开映射的边界振幅**　设 $`F` 在闭盘各点附近全纯，
$`p=e^{-i\pi}`，则每个 $`z\in Y` 均满足
$`|F(z)-F(p)|\le\int_Y |F'|\,ds`。 -/
theorem disk_oscillation (hf : AnalyticOnNhd ℂ F X) {z : ℂ} (hz : z ∈ Y) :
    ‖F z - F (circleMap 0 1 (-π))‖ ≤ ∫ x, ‖deriv F x‖ ∂ds := by
  let γ := circleMap 0 1
  let v := fun t ↦ (γ t * Complex.I) • deriv F (γ t)
  have hγ : Continuous γ := continuous_circleMap 0 1
  have hm (t : ℝ) : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
  have hd (t : ℝ) : HasDerivAt (F ∘ γ) (v t) t :=
    (hf _ (sphere_subset_closedBall (hm t))).differentiableAt.hasDerivAt.scomp
      (h := γ) t (hasDerivAt_circleMap 0 1 t)
  have hv : Continuous v := by
    refine (hγ.mul continuous_const).smul ?_
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hf _ (sphere_subset_closedBall (hm t))).deriv.continuousAt.comp hγ.continuousAt
  have hθ : γ z.arg = z := by
    simpa only [mem_sphere_zero_iff_norm.mp hz] using circleMap_zero_norm_arg z
  have hi : (∫ t in -π..z.arg, v t) = F z - F (γ (-π)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (hv.intervalIntegrable _ _),Function.comp_apply,hθ]
    rfl
  have h1 : -π ≤ z.arg := (Complex.neg_pi_lt_arg _).le
  rw [← hi]
  refine (intervalIntegral.norm_integral_le_integral_norm h1).trans ?_
  refine (intervalIntegral.integral_mono_interval le_rfl h1 (Complex.arg_le_pi z)
    (Eventually.of_forall fun t ↦ norm_nonneg (v t)) (hv.norm.intervalIntegrable _ _)).trans ?_
  have hint : Integrable (fun x ↦ ‖deriv F x‖) ds :=
    int_ds (fun x hx ↦
      (hf x (sphere_subset_closedBall hx)).deriv.continuousAt.norm.continuousWithinAt)
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),ds,
    integral_map hγ.aemeasurable hint.aestronglyMeasurable]
  refine le_of_eq (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))
  simp only [v,norm_smul,norm_mul,Complex.norm_I,mem_sphere_zero_iff_norm.mp (hm t),one_mul,γ]

/-- **平坦展开的散度恒等式**　若 $`F` 在 $`z` 附近全纯，任取 $`c\in\mathbb C`，
向量场 $`V=\overline{F'}(F-c)` 在 $`z` 附近为 $`C^1` 且
$`\operatorname{div}V(z)=2|F'(z)|^2`。 -/
theorem flat_div {z : ℂ} (hf : AnalyticAt ℂ F z) (c : ℂ) :
    let V := fun x ↦ conj (deriv F x) * (F x - c)
    ContDiffAt ℝ 1 V z ∧
      (fderiv ℝ V z 1).re + (fderiv ℝ V z Complex.I).im = 2 * ‖deriv F z‖ ^ 2 := by
  have hf₁ : ContDiffAt ℝ 1 F z := hf.contDiffAt.restrict_scalars ℝ
  have hf₂ : ContDiffAt ℝ 1 (deriv F) z := hf.deriv.contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ 1 (fun x ↦ conj (deriv F x)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hf₂
  refine ⟨hg.mul (hf₁.sub contDiffAt_const),?_⟩
  have hcg : dz (fun x ↦ conj (deriv F x)) z = 0 := by
    simp [dz,wirtingerDeriv_conj_comp_apply,hf.deriv.differentiableAt.conjWirtingerDeriv_eq_zero]
  have hdz : dz F z = deriv F z := by
    rw [dz,hf.differentiableAt.wirtingerDeriv_eq_fderiv]
    rfl
  have hd := hf₁.differentiableAt one_ne_zero
  rw [planar_div_dz,dz_mul (hg.differentiableAt one_ne_zero)
      (hd.fun_sub (differentiableAt_const c)),dz_sub hd (differentiableAt_const c),
      hcg,hdz,dz_const,zero_mul,zero_add,sub_zero,mul_comm (conj _),Complex.mul_conj',
      ← Complex.ofReal_pow,Complex.ofReal_re]

/-- **非单射平坦展开的面积控制**　若 $`F` 在闭盘各点附近全纯，则
$`2\int_D |F'|^2\le(\int_Y |F'|\,ds)^2`。 -/
theorem flat_area (hf : AnalyticOnNhd ℂ F X) :
    2 * (∫ x, ‖deriv F x‖ ^ 2 ∂area) ≤ (∫ x, ‖deriv F x‖ ∂ds) ^ 2 := by
  let c := F (circleMap 0 1 (-π))
  let V := fun x ↦ conj (deriv F x) * (F x - c)
  let L := ∫ x, ‖deriv F x‖ ∂ds
  have hV (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 1 V x := (flat_div (hf x hx) c).1
  have hvc : ContinuousOn V Y := fun x hx ↦
    (hV _ (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun x ↦ ‖deriv F x‖) Y :=
    fun x hx ↦ (hf x (sphere_subset_closedBall hx)).deriv.continuousAt.norm.continuousWithinAt
  calc
    _ = ∫ x, (fderiv ℝ V x 1).re + (fderiv ℝ V x Complex.I).im ∂area := by
      rw [← integral_const_mul]
      exact integral_congr_ae (area_mem.mono fun x hx ↦ (flat_div (hf x hx) c).2.symm)
    _ = ∫ x, inner ℝ (V x) x ∂ds := (flux_general V hV).symm
    _ ≤ ∫ x, ‖deriv F x‖ * L ∂ds := by
      refine integral_mono_ae (int_ds (hvc.inner continuousOn_id)) ((int_ds hd).mul_const _) ?_
      filter_upwards [ds_mem] with x hx
      refine (real_inner_le_norm _ _).trans ?_
      unfold V
      rw [mem_sphere_zero_iff_norm.mp hx,mul_one,norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (disk_oscillation hf hx) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const,sq]

/-- **调和共形因子的面积控制**　若 $`w` 在闭盘连续且在开盘调和，则
$`2\int_D e^w\le(\int_Y e^{w/2}\,ds)^2`。 -/
theorem harmonic_area (hw : HarmonicOnNhd w (ball 0 1)) (hc : ContinuousOn w X) :
    2 * (∫ x, exp (w x) ∂area) ≤ (∫ x, exp (w x / 2) ∂ds) ^ 2 := by
  obtain ⟨F,hF,he⟩ := flat_development hw
  have hA := iso_shrink_limit area_mem (g := fun _ ↦ 1) continuousOn_const hc.rexp
  have hB := iso_shrink_limit (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx)
    (g := fun _ ↦ 1) continuousOn_const (hc.div_const 2).rexp
  simp only [one_mul] at hA hB
  refine le_of_tendsto_of_tendsto (hA.const_mul 2) (hB.pow 2) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with r hr hr'
  have hr₀ : 0 < r := hr
  let R := fun z : ℂ ↦ r • z
  have hs (z : ℂ) (hz : z ∈ X) : R z ∈ ball (0:ℂ) 1 := iso_shrink hr hr' hz
  have ha {z : ℂ} : AnalyticAt ℂ R z := by
    simp only [R,Complex.real_smul]
    exact analyticAt_const.mul analyticAt_id
  have hR (z : ℂ) : HasDerivAt R (r : ℂ) z := by
    simpa [R,Complex.real_smul] using (hasDerivAt_id' z).const_mul (r:ℂ)
  have hd (x : ℂ) (hx : x ∈ X) :
      ‖deriv (F ∘ R) x‖ = r * exp (w (R x) / 2) := by
    rw [((hF _ (hs x hx)).differentiableAt.hasDerivAt.comp x (hR x)).deriv,
      norm_mul,Complex.norm_real,norm_of_nonneg hr₀.le,he _ (hs x hx),mul_comm]
  have h1 : (∫ x, ‖deriv (F ∘ R) x‖ ^ 2 ∂area) = r^2 * ∫ x, exp (w (R x)) ∂area := by
    rw [← integral_const_mul]
    refine integral_congr_ae (area_mem.mono fun x hx ↦ ?_)
    simp only [hd x hx,mul_pow,sq (exp _),← exp_add,add_halves]
  have h2 : (∫ x, ‖deriv (F ∘ R) x‖ ∂ds) = r * ∫ x, exp (w (R x) / 2) ∂ds := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ds_mem.mono fun x hx ↦ hd x (sphere_subset_closedBall hx))
  have h := flat_area (F := F ∘ R) fun z hz ↦ (hF _ (hs z hz)).comp ha
  rw [h1,h2,mul_pow,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hr₀)

end GeometricAnalysis.NegativeLiouville
end

