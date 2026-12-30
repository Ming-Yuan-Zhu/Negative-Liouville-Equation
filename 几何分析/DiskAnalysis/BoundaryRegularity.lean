module

public import «几何分析».DiskAnalysis.Normal
public import «几何分析».DiskAnalysis.PowerPotential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.MeasureTheory.Function.UniformIntegrable
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# 圆盘上势函数的边界可微性与梯度连续性
-/

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter InnerProductSpace TauCeti
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.DiskPotential

/-- **对数模长的一阶线性形式**

对 $`z,h\in\mathbb C` 定义 $`A(z)h=|z|^{-2}\langle z,h\rangle`，$`A(0)=0`。 -/
@[expose] def logLinear (z : ℂ) : ℂ →L[ℝ] ℝ := (‖z‖^2)⁻¹ • innerSL ℝ z

/-- **圆盘 Neumann 核的一阶线性形式**

对 $`x,y,h\in\mathbb C` 定义
$$`L(x,y)h=-(2\pi)^{-1}\left[A(x-y)h+A(1-\bar y x)(-\bar y h)\right].` -/
@[expose] def kernelLinear (x y : ℂ) : ℂ →L[ℝ] ℝ :=
  (-1/(2*π)) • (logLinear (x-y) +
    (logLinear (1-conj y*x)).comp (-ContinuousLinearMap.mul ℝ ℂ (conj y)))

/-- **对数模长一阶形式的可测性**

$`A:\mathbb C\to\mathcal L_\mathbb R(\mathbb C,\mathbb R)` 为 Borel 可测函数。 -/
theorem measurable_logLinear : Measurable logLinear :=
  (continuous_norm.pow 2).measurable.inv.smul (innerSL ℝ (E := ℂ)).continuous.measurable

/-- **圆盘核一阶形式对源点可测**

对每个 $`x\in\mathbb C`，$`y\mapsto L(x,y)` 为 Borel 可测函数。 -/
theorem measurable_kernelLinear (x : ℂ) : Measurable (kernelLinear x) := by
  have hm := measurable_logLinear
  unfold kernelLinear
  fun_prop

/-- **圆盘核的一阶微分公式**

若 $`x,y\in\overline D,\ x\ne y`，则 $`D_xK(x,y)=L(x,y)`。 -/
theorem hasFDerivAt_kernelLinear {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) : HasFDerivAt (fun z ↦ kernel z y) (kernelLinear x y) x := by
  have ha := sub_ne_zero.mpr hxy
  have hb := norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le (image_ge hx hy))
  have h₁ : HasFDerivAt (fun z ↦ Real.log ‖z-y‖) (logLinear (x-y)) x := by
    simpa [Function.comp_def,logLinear] using
      (hasFDerivAt_log_norm_of_ne ha).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y)
  have h₂ := (hasFDerivAt_log_norm_of_ne hb).comp x
    ((ContinuousLinearMap.mul ℝ ℂ (conj y)).hasFDerivAt.const_sub 1)
  have h := (h₁.add h₂).const_mul (-1/(2*π))
  have he : (fun z ↦ kernel z y) =
      fun z ↦ -1/(2*π) * (Real.log ‖z-y‖ + Real.log ‖1-conj y*z‖) := by
    ext z
    rw [kernel]
    ring
  rw [he]
  exact h

/-- **圆盘核一阶形式对场点的连续性**

若 $`x,y\in\overline D,\ x\ne y`，则 $`z\mapsto L(z,y)` 在 $`x` 处连续。 -/
theorem continuousAt_kernelLinear {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) : ContinuousAt (fun z ↦ kernelLinear z y) x := by
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb := ha.trans_le (image_ge hx hy)
  unfold kernelLinear logLinear
  have hd : ‖x-y‖^2 ≠ 0 := (pow_pos ha 2).ne'
  have he : ‖1-conj y*x‖^2 ≠ 0 := (pow_pos hb 2).ne'
  fun_prop (disch := assumption)

/-- **圆盘核一阶形式的逆距离界**

若 $`x,y\in\overline D,\ x\ne y`，则 $`\|L(x,y)\|\le\pi^{-1}|x-y|^{-1}`。 -/
theorem norm_kernelLinear {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    ‖kernelLinear x y‖ ≤ 1 / π * ‖x-y‖⁻¹ := by
  have hn {z : ℂ} (hz : z ≠ 0) : ‖logLinear z‖ = ‖z‖⁻¹ := by
    simpa only [(hasFDerivAt_log_norm_of_ne hz).fderiv,logLinear] using
      norm_fderiv_log_norm_of_ne hz
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb := ha.trans_le (image_ge hx hy)
  have h1 : ‖-ContinuousLinearMap.mul ℝ ℂ (conj y)‖ ≤ 1 := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (conj y)).trans (by simpa using hy)
  unfold kernelLinear
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  rw [hn (sub_ne_zero.mpr hxy)]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (ContinuousLinearMap.opNorm_comp_le ..)) (by positivity)).trans ?_
  rw [hn (norm_pos_iff.mp hb)]
  have h2 := (mul_le_of_le_one_right (inv_nonneg.mpr hb.le) h1).trans
    (inv_anti₀ ha (image_ge hx hy))
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)).trans_eq (by ring)

/-- **圆盘核差商的 Hölder 密度补偿**

设 $`0\le\alpha<1,\ d=1-\alpha,\ x,z,y\in\overline D,\ x\ne y,\ z\ne y`，则
$$`|K(z,y)-K(x,y)|\,|x-y|^\alpha
\le\frac{4|z-x|}{\pi d}(|z-y|^{-d}+|x-y|^{-d}).` -/
theorem kernel_diff_compensated {α : ℝ} (hα : 0 ≤ α) (hα1 : α < 1)
    {x z y : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    |kernel z y-kernel x y| * ‖x-y‖ ^ α ≤ 4*(1-α)⁻¹/π * ‖z-x‖ *
      (‖z-y‖ ^ (-(1-α)) + ‖x-y‖ ^ (-(1-α))) := by
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hd := sub_pos.mpr hα1
  have he : 1-α ≤ 1 := by linarith
  by_cases h : ‖x-y‖ ≤ 2*‖z-x‖
  · have hg := kernel_diff_power hd he hz hx hy hzy hxy
    have h1 : ‖x-y‖ ^ α ≤ 4 * ‖z-x‖ ^ α := by
      refine (rpow_le_rpow ha.le h hα).trans ?_
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans (by norm_num)
    have h2 : ‖z-x‖ ^ (1-α) * ‖z-x‖ ^ α = ‖z-x‖ := by
      have hp : 0 < ‖z-x‖ := by linarith
      rw [← rpow_add hp,sub_add_cancel,rpow_one]
    refine (mul_le_mul hg h1 (by positivity) (by positivity)).trans_eq ?_
    linear_combination
      4*(1-α)⁻¹/π*(‖z-y‖ ^ (-(1-α)) + ‖x-y‖ ^ (-(1-α)))*h2
  · have h1 : ‖z-y‖⁻¹ ≤ 2*‖x-y‖⁻¹ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub x z y
      rw [norm_sub_rev x z] at ht
      field_simp
      linarith
    have h2 : ‖x-y‖⁻¹ * ‖x-y‖ ^ α = ‖x-y‖ ^ (-(1-α)) := by
      rw [neg_sub,rpow_sub ha,rpow_one]
      ring
    have h3 : 3 ≤ 4*(1-α)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ hd]
      linarith
    refine (mul_le_mul_of_nonneg_right (kernel_diff_linear hz hx hy hzy hxy)
      (by positivity)).trans ?_
    calc
      _ ≤ 1/π * ‖z-x‖ * (2*‖x-y‖⁻¹ + ‖x-y‖⁻¹) * ‖x-y‖ ^ α := by gcongr
      _ = 3/π * ‖z-x‖ * ‖x-y‖ ^ (-(1-α)) := by rw [← h2]; ring
      _ ≤ _ := by
        apply mul_le_mul _ (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
        gcongr

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal
namespace GeometricAnalysis.DiskPotential

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {Y : A → ℂ} {M : ℝ}

/-- **一般密度的圆盘势**

给定 $`Y:A\to\mathbb C,\ f:A\to\mathbb R`，对 $`z\in\overline D`
定义 $`K_Y f(z)=\int K(z,Y)f\,d\mu`，盘外取原点值。 -/
@[expose] def plainPotential (μ : Measure A) (Y : A → ℂ) (f : A → ℝ) (z : ℂ) : ℝ :=
  ∫ a, kernel (diskValue z) (Y a) * f a ∂μ

/-- **圆盘势所需的绝对可积性条件**

$`I(\mu,Y,f)` 表示对全部 $`z\in\overline D` 有 $`K(z,Y)f\in L^1(\mu)`。 -/
@[expose] def kernelIntegrable (μ : Measure A) (Y : A → ℂ) (f : A → ℝ) : Prop :=
  ∀ z : DiskPoint, Integrable (fun a ↦ kernel z (Y a) * f a) μ

/-- **圆盘势的径向差商积分**

若 $`I(\mu,Y,f)`，$`|x|=1,\ 0<r<1`，则
$$`\frac{K_Y f(rx)-K_Y f(x)}{r-1}
=\int\frac{K(rx,Y)-K(x,Y)}{r-1}f\,d\mu.` -/
theorem plain_radial_slope {f : A → ℝ} (hf : kernelIntegrable μ Y f)
    {x : ℂ} (hx : ‖x‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    slope (fun s : ℝ ↦ plainPotential μ Y f (s • x)) 1 r =
      ∫ a, radialQuotient x r (Y a) * f a ∂μ := by
  have hxr : ‖r • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx, mul_one]
    exact hr.2.le
  rw [slope_def_field,one_smul,plainPotential,plainPotential,← integral_sub
    (hf (diskValue (r • x))) (hf (diskValue x)),← integral_div]
  simp_rw [diskValue_eq hxr,diskValue_eq hx.le,radialQuotient,← sub_mul,div_mul_eq_mul_div]

/-- **边界或远离考察点的密度产生的法向导数**

设 $`S(\mu,Y,M),\ I(\mu,Y,f),\ f\in L^1(\mu),\ |x|=1,\ \delta>0`。
假设 $`|x-Y|^{-1}|f|\in L^1(\mu)` 且在 $`\{f\ne0\}` 上几乎处处
$`|Y|=1` 或 $`|x-Y|\ge\delta`，则
$$`\partial_r^-K_Y f(rx)|_{r=1}=-(2\pi)^{-1}\int f\,d\mu.` -/
theorem plain_radial_separated (S : Source μ Y M) {f : A → ℝ}
    (hi : Integrable f μ) (hf : kernelIntegrable μ Y f) {x : ℂ} (hx : ‖x‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hs : ∀ᵐ a ∂μ, f a ≠ 0 → ‖Y a‖ = 1 ∨ δ ≤ ‖x-Y a‖)
    (hg : Integrable (fun a ↦ ‖x-Y a‖⁻¹ * |f a|) μ) :
    HasDerivWithinAt (fun r : ℝ ↦ plainPotential μ Y f (r • x))
      (-1 / (2 * π) * ∫ a, f a ∂μ) (Iic 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Iic_sdiff_right,← integral_const_mul]
  let F (r : ℝ) (a : A) := radialQuotient x r (Y a) * f a
  have ht : Tendsto (fun r ↦ ∫ a, F r a ∂μ) (𝓝[<] (1:ℝ))
      (𝓝 (∫ a, -1 / (2 * π) * f a ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun r ↦ ?_) ?_ (hg.const_mul (3 / π)) ?_
    · exact ((radialQuotient_measurable x r).comp S.measurable).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
        Ioo_mem_nhdsLT (show 1-δ/2 < 1 by linarith)] with r hr hr'
      filter_upwards [S.no_atom ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩,hs,S.support] with a hn ha hy
      unfold F
      rw [Real.norm_eq_abs,abs_mul,← mul_assoc]
      by_cases hfa : f a = 0
      · simp [hfa]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rcases ha hfa with hy' | hy'
      · exact radialQuotient_arc_le hx hr hy' hn
      have ht := norm_sub_le_norm_sub_add_norm_sub x (r • x) (Y a)
      rw [show x - r • x = (1-r) • x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hr.2),hx,mul_one] at ht
      have hp : 0 < ‖r • x - Y a‖ := by linarith [hr'.1]
      have hq := hδ.trans_le hy'
      refine (radialQuotient_le hx hr hy (sub_ne_zero.mp (norm_pos_iff.mp hp)) hn).trans ?_
      have he : ‖r • x - Y a‖⁻¹ ≤ 2 * ‖x - Y a‖⁻¹ := by
        field_simp
        linarith [hr'.1]
      calc
        _ ≤ 1 / π * (2 * ‖x - Y a‖⁻¹ + ‖x - Y a‖⁻¹) :=
          mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
        _ = _ := by ring
    · filter_upwards [S.no_atom ⟨x,mem_closedBall_zero_iff.mpr hx.le⟩,S.support] with a hn hy
      exact (radialQuotient_limit hx hy hn).mul_const _
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (plain_radial_slope hf hx hr).symm

/-- **可积圆周密度的单侧法向导数**

若 $`g\in L^1(J),\ I(d\theta,P,g),\ |x|=1,\ b\in\mathbb R`，
且 $`|g-b|/|x-P|\in L^1(J)`，则
$$`\partial_r^-K_P g(rx)|_{r=1}=b-(2\pi)^{-1}\int_J g\,d\theta.` -/
theorem plain_arc_radial {g : ℝ → ℝ} (hi : Integrable g arc)
    (hf : kernelIntegrable arc (circleMap 0 1) g) {x : ℂ} (hx : ‖x‖ = 1) (b : ℝ)
    (hg : Integrable (fun θ ↦ ‖x-circleMap 0 1 θ‖⁻¹ * |g θ-b|) arc) :
    HasDerivWithinAt (fun r : ℝ ↦ plainPotential arc (circleMap 0 1) g (r • x))
      (b - (2 * π)⁻¹ * ∫ θ, g θ ∂arc) (Iic 1) 1 := by
  have hk (z : DiskPoint) : Integrable (fun θ ↦ kernel z (circleMap 0 1 θ) * b) arc := by
    refine (arc_source.integrable (memLp_const (μ := arc) (p := 4) b |>.toLp _) z).congr ?_
    filter_upwards [(memLp_const (μ := arc) (p := 4) b).coeFn_toLp] with θ hθ
    exact congrArg (kernel z (circleMap 0 1 θ) * ·) hθ
  have he (z : ℂ) : plainPotential arc (circleMap 0 1) (fun θ ↦ g θ-b) z =
      plainPotential arc (circleMap 0 1) g z := by
    unfold plainPotential
    have h0 : (∫ θ, kernel (diskValue z) (circleMap 0 1 θ) * b ∂arc) = 0 := by
      rw [integral_mul_const]
      simp_rw [fun θ ↦ kernel_symm (diskValue z : ℂ) (circleMap 0 1 θ)]
      rw [kernel_mean (mem_closedBall_zero_iff.mp (diskValue z).property),zero_mul]
    simp_rw [mul_sub]
    rw [integral_sub (hf _) (hk _),h0,sub_zero]
  have h := plain_radial_separated arc_source (f := fun θ ↦ g θ-b) (hi.sub (integrable_const b))
    (fun z ↦ by simp only [mul_sub]; exact (hf z).sub (hk z))
    hx zero_lt_one (ae_of_all _ fun θ _ ↦ Or.inl (by simp [norm_circleMap_zero])) hg
  have hm : arc.real univ = 2 * π := by
    simp only [arc,Measure.real,Measure.restrict_apply_univ]
    change volume.real (Ioc (-π) π) = _
    rw [Real.volume_real_Ioc,max_eq_left (by linarith [pi_pos])]
    ring
  simp only [he,integral_sub hi (integrable_const b),integral_const,hm,
    smul_eq_mul] at h
  convert h using 1
  field_simp
  ring

/-- **局部有界面积密度的单侧法向导数**

若 $`f\in L^1(D),\ I(dA,\mathrm{id},f),\ |x|=1,\ \delta>0,\ C\ge0`，
且在 $`D\cap B_\delta(x)` 内几乎处处有 $`|f|\le C`，则
$$`\partial_r^-K_{\mathrm{id}} f(rx)|_{r=1}=-(2\pi)^{-1}\int_D f\,dA.` -/
theorem plain_area_radial {f : ℂ → ℝ} (hi : Integrable f area)
    (hf : kernelIntegrable area id f) {x : ℂ} (hx : ‖x‖ = 1)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hb : ∀ᵐ y ∂area, ‖x-y‖ < δ → |f y| ≤ C) :
    HasDerivWithinAt (fun r : ℝ ↦ plainPotential area id f (r • x))
      (-1 / (2 * π) * ∫ y, f y ∂area) (Iic 1) 1 := by
  let a := (ball x δ).indicator f
  have ha : MemLp a 4 area := by
    refine MemLp.of_bound (hi.aestronglyMeasurable.indicator measurableSet_ball) C ?_
    filter_upwards [hb] with y hy
    unfold a
    by_cases h : y ∈ ball x δ
    · rw [indicator_of_mem h, Real.norm_eq_abs]
      exact hy (by rwa [norm_sub_rev,← dist_eq_norm,← mem_ball])
    · simpa [indicator_of_notMem h] using hC
  let g := ha.toLp a
  have he : (g : ℂ → ℝ) =ᵐ[area] a := ha.coeFn_toLp
  have hg := (Lp.memLp g).integrable (by norm_num)
  have hi' : Integrable (fun y ↦ f y-g y) area := hi.sub hg
  have hk : kernelIntegrable area id (fun y ↦ f y-g y) := by
    intro z
    simp only [mul_sub]
    exact (hf z).sub (area_source.integrable g z)
  have hs : ∀ᵐ y ∂area, f y - g y ≠ 0 → δ ≤ ‖x-y‖ := by
    filter_upwards [he] with y hy
    intro hn
    by_contra! ht
    have hm : y ∈ ball x δ := by rwa [mem_ball,dist_eq_norm,norm_sub_rev]
    exact hn (by rw [hy,show a y = f y from indicator_of_mem hm _,sub_self])
  have hd : Integrable (fun y ↦ ‖x-y‖⁻¹ * |f y - g y|) area := by
    refine (hi'.abs.const_mul δ⁻¹).mono'
      ((measurable_const.sub measurable_id).norm.inv.aestronglyMeasurable.mul
        hi'.abs.aestronglyMeasurable) ?_
    filter_upwards [hs] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : f y - g y = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [one_div] using one_div_le_one_div_of_le hδ (hy hz)) (abs_nonneg _)
  have h := (plain_radial_separated area_source hi' hk hx hδ
    (hs.mono fun _ h hn ↦ Or.inr (h hn)) hd).add (area_normal g hx)
  have hsum (z : ℂ) : plainPotential area id (fun y ↦ f y-g y) z + potential id g (diskValue z) =
      plainPotential area id f z := by
    unfold plainPotential potential
    simp_rw [mul_sub]
    rw [integral_sub (hf _) (area_source.integrable g _),sub_add_cancel]
  simpa only [Pi.add_def,hsum,integral_sub hi hg,mul_sub,sub_add_cancel] using h

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal
namespace GeometricAnalysis.DiskPotential

/-- **单位圆周上任意次临界逆距离矩的一致可积性**

对任意 $`0<s<1` 存在 $`B\in\mathbb R` 使得对一切 $`x\in\mathbb C`，
$`|x-P|^{-s}\in L^1(J)` 且 $`\int_J |x-P(\theta)|^{-s}\,d\theta\le B`。 -/
theorem arc_inverse_moment {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ B : ℝ, ∀ x : ℂ, Integrable (fun θ ↦ ‖x-circleMap 0 1 θ‖ ^ (-s)) arc ∧
      (∫ θ, ‖x-circleMap 0 1 θ‖ ^ (-s) ∂arc) ≤ B := by
  refine ⟨∫ y in ball (0 : ℝ) (2*π), π⁻¹ ^ (-s) * ‖(0:ℝ)-y‖ ^ (-s),fun x ↦ ?_⟩
  let b := x.arg - π
  let J := Ioc b (b + 2 * π)
  let K := ball x.arg (2 * π)
  let F (θ : ℝ) := ‖x - circleMap 0 1 θ‖ ^ (-s)
  let B (θ : ℝ) := (π⁻¹) ^ (-s) * ‖x.arg - θ‖ ^ (-s)
  have hp : Function.Periodic F (2 * π) := fun θ ↦ by
    unfold F
    rw [periodic_circleMap 0 1 θ]
  have hj : ∀ θ ∈ J, |θ - x.arg| ≤ π := by
    intro θ hθ
    change x.arg - π < θ ∧ θ ≤ x.arg - π + 2 * π at hθ
    exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsub : J ⊆ K := by
    intro θ hθ
    rw [show K = ball x.arg (2 * π) from rfl, mem_ball, Real.dist_eq]
    exact (hj θ hθ).trans_lt (by linarith [pi_pos])
  have hd : -(Module.finrank ℝ ℝ : ℝ) < -s := by simpa using hs'
  have hb : IntegrableOn B K :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hd x.arg (R := 2 * π)).const_mul _
  have hB (θ : ℝ) : 0 ≤ B θ := by unfold B; positivity
  have hF (θ : ℝ) : 0 ≤ F θ := by unfold F; positivity
  have hle : ∀ᵐ θ ∂volume.restrict J, F θ ≤ B θ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc),
      (volume.restrict J).ae_ne x.arg] with θ hθ hne
    have hpos : 0 < ‖x.arg - θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have h := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr pi_pos) hpos)
      (arc_distance (hj θ hθ)) (neg_nonpos.mpr hs.le)
    rwa [Real.mul_rpow (by positivity) hpos.le] at h
  have hi : IntegrableOn F J := by
    have hmeas : Measurable F :=
      (measurable_const.sub (continuous_circleMap 0 1).measurable).norm.pow_const _
    exact (hb.mono_set hsub).mono' hmeas.aestronglyMeasurable
      (hle.mono fun θ h ↦ by rw [Real.norm_of_nonneg (hF θ)]; exact h)
  have hj' : b ≤ b + 2 * π := by linarith [pi_pos]
  have hu : -π ≤ π := by linarith [pi_pos]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hj').mpr hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    (hp.intervalIntegrable (by positivity) hint _ _), ?_⟩
  change (∫ θ in Ioc (-π) π, F θ) ≤ _
  have hshift := hp.intervalIntegral_add_eq (-π) b
  rw [show -π + 2 * π = π by ring,intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le hj'] at hshift
  rw [hshift]
  refine (integral_mono_ae hi (hb.mono_set hsub) hle).trans
    ((setIntegral_mono_set hb (Eventually.of_forall hB)
      (Eventually.of_forall fun _ ↦ @hsub _)).trans ?_)
  unfold B K
  rw [integral_const_mul,integral_const_mul,
    TauCeti.integral_norm_sub_rpow_ball hd (by positivity),
    TauCeti.integral_norm_sub_rpow_ball hd (by positivity)]

/-- **圆周局部 Hölder 条件给出 Dini 积分**

设 $`g\in L^1(J),\ |x|=1,\ b\in\mathbb R,\ 0<\alpha<1,\ C\ge0,\ \delta>0`。
若在 $`|x-P(\theta)|<\delta` 处几乎处处有
$`|g(\theta)-b|\le C|x-P(\theta)|^\alpha`，则 $`|g-b|/|x-P|\in L^1(J)`。 -/
theorem arc_local_dini {g : ℝ → ℝ} (hi : Integrable g arc) {x : ℂ} (hx : ‖x‖ = 1)
    {b α C δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hg : ∀ᵐ θ ∂arc, ‖x-circleMap 0 1 θ‖ < δ →
      |g θ-b| ≤ C * ‖x-circleMap 0 1 θ‖ ^ α) :
    Integrable (fun θ ↦ ‖x-circleMap 0 1 θ‖⁻¹ * |g θ-b|) arc := by
  obtain ⟨_,h⟩ := arc_inverse_moment (sub_pos.mpr hα1) (by linarith)
  have hW := (h x).1.const_mul C
  have hG := ((hi.sub (integrable_const b)).abs).const_mul δ⁻¹
  refine (hW.add hG).mono'
    ((measurable_const.sub arc_source.measurable).norm.inv.aestronglyMeasurable.mul
      (hi.sub (integrable_const b)).abs.aestronglyMeasurable) ?_
  filter_upwards [hg,arc_source.no_atom ⟨x,mem_closedBall_zero_iff.mpr hx.le⟩] with θ hθ hn
  let d := ‖x-circleMap 0 1 θ‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  change ‖d⁻¹ * |g θ-b|‖ ≤ C * d ^ (-(1-α)) + δ⁻¹ * |g θ-b|
  rw [Real.norm_of_nonneg (by positivity)]
  rcases lt_or_ge d δ with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (hθ h) (inv_nonneg.mpr hd.le)).trans ?_
    change d⁻¹ * (C * d ^ α) ≤ C * d ^ (-(1-α))
    rw [neg_sub,rpow_sub hd,rpow_one]
    exact le_of_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by
      simpa only [one_div] using one_div_le_one_div_of_le hδ h) (abs_nonneg _)

/-- **联合势由两项密度之和表示**

若 $`q>1,\ u\in Y_q,\ v\in Y_4,\ c\in\mathbb R,\ w=c+Tv+Qu`，
记 $`F=v_1+u_1,\ G=v_2+u_2`，则 $`K(z,\cdot)F` 及 $`K(z,P)G` 对所有
$`z\in\overline D` 绝对可积，且 $`w=c+K_{\mathrm{id}}F+K_PG` 在闭盘上成立。
所有闭盘函数在盘外取原点值。 -/
theorem mixed_plain {q : ℝ} (hq : 1 < q) (u : QData q) (v : Data)
    {w : DiskFunction} {c : ℝ} (hw : w = constantDisk c + TC v + jointPotential hq u) :
    let F := fun y ↦ v.1 y + u.1 y
    let G := fun θ ↦ v.2 θ + u.2 θ
    kernelIntegrable area id F ∧ kernelIntegrable arc (circleMap 0 1) G ∧
      ∀ z : ℂ, diskExtension w z =
        c + plainPotential area id F z + plainPotential arc (circleMap 0 1) G z := by
  have hA := qPotential_integrable area_source hq u.1
  have hB := qPotential_integrable arc_source hq u.2
  have hC := area_source.integrable v.1
  have hD := arc_source.integrable v.2
  refine ⟨fun z ↦ ?_,fun z ↦ ?_,fun z ↦ ?_⟩
  · simp only [mul_add]
    exact (hC z).add (hA z)
  · simp only [mul_add]
    exact (hD z).add (hB z)
  · rw [hw]
    simp_rw [plainPotential,mul_add]
    rw [integral_add (hC _) (hA _),integral_add (hD _) (hB _)]
    let a := diskValue z
    change c * 1 + ((∫ y, kernel a (id y) * v.1 y ∂area) +
      (∫ θ, kernel a (circleMap 0 1 θ) * v.2 θ ∂arc)) +
      ((∫ y, kernel a (id y) * u.1 y ∂area) +
      (∫ θ, kernel a (circleMap 0 1 θ) * u.2 θ ∂arc)) = _
    dsimp only [a]
    ring

/-- **一般指数联合势的逐点非齐次法向导数**

设 $`q>1,\ u\in Y_q,\ v\in Y_4,\ c\in\mathbb R,\ w=c+Tv+Qu`，
$`m(v)+m(u)=0`。记 $`F=v_1+u_1,\ G=v_2+u_2`。
取 $`|x|=1,\ b\in\mathbb R,\ 0<\alpha<1,\ C,B\ge0,\ \delta,\eta>0`。
若在 $`D\cap B_\delta(x)` 内几乎处处有 $`|F|\le C`，且在
$`|x-P(\theta)|<\eta` 处几乎处处有 $`|G(\theta)-b|\le B|x-P(\theta)|^\alpha`，
则 $`\partial_r^- w(rx)|_{r=1}=b`。 -/
theorem mixed_radial {q : ℝ} (hq : 1 < q) (u : QData q) (v : Data)
    {w : DiskFunction} {c : ℝ} (hw : w = constantDisk c + TC v + jointPotential hq u)
    (hm : totalSource v + jointMean u = 0) {x : ℂ} (hx : ‖x‖ = 1)
    {b α C B δ η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η)
    (hf : ∀ᵐ y ∂area, ‖x-y‖ < δ → |v.1 y + u.1 y| ≤ C)
    (hg : ∀ᵐ θ ∂arc, ‖x-circleMap 0 1 θ‖ < η →
      |v.2 θ + u.2 θ-b| ≤ B * ‖x-circleMap 0 1 θ‖ ^ α) :
    HasDerivWithinAt (fun r : ℝ ↦ diskExtension w (r • x)) b (Iic 1) 1 := by
  obtain ⟨hk,hl,he⟩ := mixed_plain hq u v hw
  have hf₁ := (Lp.memLp v.1).integrable (by norm_num)
  have hf₂ := (Lp.memLp u.1).integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have hg₁ := (Lp.memLp v.2).integrable (by norm_num)
  have hg₂ := (Lp.memLp u.2).integrable (ENNReal.one_le_ofReal.mpr hq.le)
  have ha := plain_area_radial (hf₁.add hf₂) hk hx hδ hC hf
  have hb := plain_arc_radial (hg₁.add hg₂) hl hx b
    (arc_local_dini (hg₁.add hg₂) hx hα hα1 hB hη hg)
  have h := (ha.const_add c).add hb
  simp only [Pi.add_apply,Pi.add_def,integral_add hf₁ hf₂,integral_add hg₁ hg₂] at h
  simp_rw [he]
  rw [totalSource_apply,jointMean] at hm
  convert h using 1
  simp only [div_eq_mul_inv] at *
  linarith

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal
namespace GeometricAnalysis.DiskPotential

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {Y : A → ℂ} {d : ℝ}

/-- **移动奇点的高阶矩条件**

$`M_d(\mu,Y)` 表示存在 $`p>1` 和有限常数 $`B` 使
$`\forall z\in\overline D,\ \|W_d(z,\cdot)\|_{L^p(\mu)}\le B`。 -/
@[expose] def inverseMoment (μ : Measure A) (Y : A → ℂ) (d : ℝ) : Prop :=
  ∃ p C : ℝ≥0∞, 1 < p ∧ C ≠ ∞ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
    eLpNorm (fun a ↦ ‖z-Y a‖ ^ (-d)) p μ ≤ C

/-- **圆盘面积测度具有一阶逆距离的高阶矩**

$`M_1(dA|_D,\mathrm{id})` 成立。 -/
theorem inverseMoment_area : inverseMoment area id 1 := by
  obtain ⟨C,hC,h⟩ := area_inverse_uniform
  refine ⟨3/2,C,?_,hC,fun z hz ↦ ?_⟩
  · rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num
  · simpa [Real.rpow_neg (norm_nonneg _)] using h z hz

/-- **单位圆周具有任意次临界逆距离的高阶矩**

若 $`0<d<1`，则 $`M_d(d\theta|_J,P)` 成立。 -/
theorem inverseMoment_arc (hd : 0 < d) (hd' : d < 1) :
    inverseMoment arc (circleMap 0 1) d := by
  let p := (1+d)/(2*d)
  have hp : 1 < p := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hp0 := zero_lt_one.trans hp
  have hdp : d*p < 1 := by
    rw [show d*p = (1+d)/2 by unfold p; field_simp]
    linarith
  obtain ⟨B,hB⟩ := arc_inverse_moment (mul_pos hd hp0) hdp
  have hp1 : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  have hp2 := (zero_lt_one.trans hp1).ne'
  refine ⟨ENNReal.ofReal p,ENNReal.ofReal (B ^ p⁻¹),hp1,ENNReal.ofReal_ne_top,fun z _ ↦ ?_⟩
  let w (θ : ℝ) := ‖z-circleMap 0 1 θ‖ ^ (-d)
  have hw : AEStronglyMeasurable w arc :=
    ((measurable_const.sub arc_source.measurable).norm.pow_const _).aestronglyMeasurable
  have he : (fun θ ↦ ‖w θ‖ ^ (ENNReal.ofReal p).toReal) =
      fun θ ↦ ‖z-circleMap 0 1 θ‖ ^ (-(d*p)) := by
    funext θ
    rw [Real.norm_of_nonneg (by unfold w; positivity),ENNReal.toReal_ofReal hp0.le]
    unfold w
    rw [← rpow_mul (norm_nonneg _),neg_mul]
  have hm : MemLp w (ENNReal.ofReal p) arc := by
    rw [← integrable_norm_rpow_iff hw hp2 ENNReal.ofReal_ne_top,he]
    exact (hB z).1
  have hb : lpNorm w (ENNReal.ofReal p) arc ≤ B ^ p⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp2 ENNReal.ofReal_ne_top hw,
      he,ENNReal.toReal_ofReal hp0.le]
    exact rpow_le_rpow (integral_nonneg fun y ↦ by positivity) (hB z).2 (by positivity)
  have h := ENNReal.ofReal_le_ofReal hb
  change ENNReal.ofReal (eLpNorm w (ENNReal.ofReal p) arc).toReal ≤ _ at h
  rwa [ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne] at h

/-- **逆距离权的可积性**

若 $`\mu(A)<\infty`，$`Y` 可测，$`M_d(\mu,Y)` 成立且 $`z\in\overline D`，
则 $`W_d(z,\cdot)\in L^1(\mu)`。 -/
theorem inverseMoment.integrable [IsFiniteMeasure μ] (h : inverseMoment μ Y d)
    (_hY : Measurable Y) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Integrable (fun a ↦ ‖z-Y a‖ ^ (-d)) μ := by
  obtain ⟨p,C,hp,hC,hb⟩ := h
  have hi : MemLp (fun a ↦ ‖z-Y a‖ ^ (-d)) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').mpr <|
      (hb z hz).trans_lt hC.lt_top
  exact hi.integrable hp.le

/-- **具有移动奇点控制的积分收敛于零**

设 $`\mu(A)<\infty`，$`M_d(\mu,Y)` 成立，$`x\in\mathbb C`，
$`F:\mathbb C\times A\to\mathbb R`，$`G\in L^1(\mu)` 且 $`C\in\mathbb R`。
若对充分靠近 $`x` 的 $`z\in\overline D`，
$`F(z,\cdot)` 几乎处处强可测且 $`|F(z,a)|\le G(a)+C W_d(z,a)` 几乎处处成立，
并且对几乎处处的 $`a` 有 $`F(z,a)\to0` 当 $`z\in\overline D` 趋于 $`x`，则
$`\int F(z,a)\,d\mu(a)\to0`。 -/
theorem inverseMoment.integral_zero [IsFiniteMeasure μ] (h : inverseMoment μ Y d)
    {x : ℂ} {F : ℂ → A → ℝ} {G : A → ℝ} (hG : Integrable G μ) (C : ℝ)
    (hb : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, AEStronglyMeasurable (F z) μ ∧
      ∀ᵐ a ∂μ, ‖F z a‖ ≤ G a + C * ‖z-Y a‖ ^ (-d))
    (ht : ∀ᵐ a ∂μ, Tendsto (fun z ↦ F z a) (𝓝[closedBall (0:ℂ) 1] x) (𝓝 0)) :
    Tendsto (fun z ↦ ∫ a, F z a ∂μ) (𝓝[closedBall (0:ℂ) 1] x) (𝓝 0) := by
  classical
  obtain ⟨p,B,hp,hB,hpB⟩ := h
  rw [tendsto_iff_seq_tendsto]
  intro z hz
  let A₀ (n : ℕ) := (diskValue (z n) : ℂ)
  let W (n : ℕ) (a : A) := ‖A₀ n-Y a‖ ^ (-d)
  have hu : UnifIntegrable (fun n ↦ C • W n) 1 μ := by
    refine unifIntegrable_of_eLpNorm_le hp
      (ENNReal.mul_ne_top (show ‖C‖ₑ ≠ ∞ from eNorm_ne_top) hB) fun n ↦ ?_
    rw [eLpNorm_const_smul]
    exact mul_le_mul_right (hpB _ (mem_closedBall_zero_iff.mp (diskValue (z n)).property)) _
  have hv : UnifIntegrable (fun _ : ℕ ↦ G) 1 μ :=
    unifIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hG)
  let U (n : ℕ) := fun a ↦ G a + C * W n a
  have hU : UnifIntegrable U 1 μ := hv.add hu
  let P (n : ℕ) := AEStronglyMeasurable (F (z n)) μ ∧
    ∀ᵐ a ∂μ, ‖F (z n) a‖ ≤ U n a
  have hP : ∀ᶠ n in atTop, P n := by
    filter_upwards [hz.eventually hb,hz.eventually self_mem_nhdsWithin] with n h₁ h₂
    simpa only [P,U,W,A₀,diskValue_eq (mem_closedBall_zero_iff.mp h₂)] using h₁
  let V (n : ℕ) := if P n then F (z n) else 0
  have hm (n : ℕ) : AEStronglyMeasurable (V n) μ := by
    unfold V
    split
    · exact (show P n by assumption).1
    · exact aestronglyMeasurable_const
  have hV : UnifIntegrable V 1 μ := by
    refine hU.ae_mono hm fun n ↦ ?_
    unfold V
    split
    · filter_upwards [(show P n by assumption).2] with a ha
      rw [← ofReal_norm,← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (ha.trans (Real.le_norm_self _))
    · exact ae_of_all _ fun a ↦ by simp
  have hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ V n a) atTop (𝓝 ((0 : A → ℝ) a)) := by
    filter_upwards [ht] with a ha
    refine (ha.comp hz).congr' ?_
    filter_upwards [hP] with n hn
    simp [V,hn]
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
    (show MemLp (0 : A → ℝ) 1 μ from memLp_const (0:ℝ)) hV hlim
  have hR : Tendsto (fun n ↦ (eLpNorm (V n) 1 μ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hR
  filter_upwards [hP] with n hn
  rw [sub_zero,show V n = F (z n) by simp [V,hn],
    eLpNorm_one_eq_lintegral_eNorm (hm n |>.congr (by simp [V,hn]))]
  simpa only [ofReal_norm,Function.comp_apply] using
    norm_integral_le_lintegral_norm (μ := μ) (F (z n))

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal
namespace GeometricAnalysis.DiskPotential

/-- **一阶核在局部消失阶条件下的可积控制**

设 $`x,y\in\overline D,\ x\ne y,\ \alpha\in\mathbb R,\ C\ge0,\ \delta>0,\ a\in\mathbb R`，
且 $`|x-y|<\delta` 蕴含 $`|a|\le C|x-y|^\alpha`。则
$$`\|aL(x,y)\|\le\frac{|a|}{\pi\delta}+\frac C\pi W_{1-\alpha}(x,y).` -/
theorem kernelLinear_weighted {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y)
    {α C δ a : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (ha : ‖x-y‖ < δ → |a| ≤ C * ‖x-y‖ ^ α) :
    ‖a • kernelLinear x y‖ ≤ 1/π * δ⁻¹ * |a| + C/π * ‖x-y‖ ^ (-(1-α)) := by
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  refine (mul_le_mul_of_nonneg_right (norm_kernelLinear hx hy hxy) (abs_nonneg _)).trans ?_
  rcases lt_or_ge ‖x-y‖ δ with ht | ht
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_left (ha ht) (by positivity)).trans_eq ?_
    rw [neg_sub,Real.rpow_sub (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)),rpow_one]
    ring
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inv_anti₀ hδ ht) (by positivity)) (abs_nonneg _))
      (by positivity)

/-- **局部消失密度的加权差商控制**

设 $`x,z,y\in\overline D,\ x\ne y,\ z\ne y,\ 0\le\alpha<1,\ d=1-\alpha`，
$`C\ge0,\ \delta>0,\ |z-x|<\delta/2,\ a\in\mathbb R`，
且 $`|x-y|<\delta` 蕴含 $`|a|\le C|x-y|^\alpha`。则
$$`\frac{|(K(z,y)-K(x,y))a|}{|z-x|}\le\frac{3|a|}{\pi\delta}
+\frac{4 C}{\pi d}(W_d(x,y)+W_d(z,y)).`
当 $`z=x` 时左端取零。 -/
theorem kernelDiff_weighted {x z y : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) (hzy : z ≠ y)
    {α C δ a : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hh : ‖z-x‖ < δ/2) (ha : ‖x-y‖ < δ → |a| ≤ C * ‖x-y‖ ^ α) :
    ‖z-x‖⁻¹ * ‖(kernel z y-kernel x y)*a‖ ≤
      3/π * δ⁻¹ * |a| + (4*(1-α)⁻¹/π*C) *
        (‖x-y‖ ^ (-(1-α)) + ‖z-y‖ ^ (-(1-α))) := by
  have hd := sub_pos.mpr hα1
  by_cases hzx : z = x
  · rw [hzx,sub_self,norm_zero,inv_zero,zero_mul]
    positivity
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  rw [Real.norm_eq_abs,abs_mul,inv_mul_le_iff₀ hn]
  rcases lt_or_ge ‖x-y‖ δ with ht | ht
  · rw [mul_add ‖z-x‖]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_left (ha ht) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left
      (kernel_diff_compensated hα hα1 hx hz hy hxy hzy) hC).trans_eq (by ring)
  · rw [mul_add ‖z-x‖]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have ht' := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev x z] at ht'
    have hv := inv_anti₀ (half_pos hδ) (show δ/2 ≤ ‖z-y‖ by linarith)
    have hu := inv_anti₀ hδ ht
    refine (mul_le_mul_of_nonneg_right (kernel_diff_linear hz hx hy hzy hxy)
      (abs_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add hv hu) (by positivity)) (abs_nonneg _)).trans_eq ?_
    rw [inv_div]
    ring

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {Y : A → ℂ} {M : ℝ}

/-- **圆盘势的候选导数**

对 $`f:A\to\mathbb R,\ x\in\mathbb C` 记
$`\mathcal L_Y f(x)=\int f(a)L(x,Y(a))\,d\mu(a)`。 -/
@[expose] def plainLinear (μ : Measure A) (Y : A → ℂ) (f : A → ℝ) (x : ℂ) : ℂ →L[ℝ] ℝ :=
  ∫ a, f a • kernelLinear x (Y a) ∂μ

/-- **局部消失阶条件下势导数的绝对可积性**

设 $`\mu(A)<\infty,\ S(\mu,Y,M),\ f\in L^1(\mu),\ x\in\overline D`，
$`\alpha\in\mathbb R,\ M_{1-\alpha}(\mu,Y),\ C\ge0,\ \delta>0`。
若在 $`|x-Y|<\delta` 处几乎处处有 $`|f|\le C|x-Y|^\alpha`，
则 $`f L(x,Y)\in L^1(\mu)`。 -/
theorem integrable_plainLinear [IsFiniteMeasure μ] (S : Source μ Y M)
    {f : A → ℝ} (hi : Integrable f μ) {x : ℂ} (hx : ‖x‖ ≤ 1)
    {α C δ : ℝ} (hm : inverseMoment μ Y (1-α)) (hC : 0 ≤ C) (hδ : 0 < δ)
    (ha : ∀ᵐ a ∂μ, ‖x-Y a‖ < δ → |f a| ≤ C * ‖x-Y a‖ ^ α) :
    Integrable (fun a ↦ f a • kernelLinear x (Y a)) μ := by
  refine ((hi.abs.const_mul (1/π * δ⁻¹)).add
    ((hm.integrable S.measurable hx).const_mul (C/π))).mono'
      (hi.aestronglyMeasurable.smul
        ((measurable_kernelLinear x).comp S.measurable).aestronglyMeasurable) ?_
  filter_upwards [ha,S.support,S.no_atom ⟨x,mem_closedBall_zero_iff.mpr hx⟩] with a h hy hn
  exact kernelLinear_weighted hx hy hn hC hδ h

/-- **具有局部消失阶的圆盘势在闭盘上的一阶微分公式**

设 $`\mu(A)<\infty,\ S(\mu,Y,M),\ f\in L^1(\mu),\ I(\mu,Y,f),\ x\in\overline D`，
$`0\le\alpha<1,\ M_{1-\alpha}(\mu,Y),\ C\ge0,\ \delta>0`。
若在 $`|x-Y|<\delta` 处几乎处处有 $`|f|\le C|x-Y|^\alpha`，
则 $`K_Y f` 在 $`x` 沿闭盘可微，微分为 $`\mathcal L_Y f(x)`。 -/
theorem plain_hasFDerivWithinAt [IsFiniteMeasure μ] (S : Source μ Y M)
    {f : A → ℝ} (hi : Integrable f μ) (hf : kernelIntegrable μ Y f) {x : ℂ} (hx : ‖x‖ ≤ 1)
    {α C δ : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hm : inverseMoment μ Y (1-α))
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (ha : ∀ᵐ a ∂μ, ‖x-Y a‖ < δ → |f a| ≤ C * ‖x-Y a‖ ^ α) :
    HasFDerivWithinAt (plainPotential μ Y f) (plainLinear μ Y f x) (closedBall 0 1) x := by
  let L (a : A) := f a • kernelLinear x (Y a)
  let P (z : ℂ) (a : A) := kernel (diskValue z) (Y a) * f a
  let R (z : ℂ) (a : A) := P z a - P x a - L a (z-x)
  let F (z : ℂ) (a : A) := ‖z-x‖⁻¹ * ‖R z a‖
  let B := 4*(1-α)⁻¹/π*C
  let G (a : A) := 3/π * δ⁻¹ * |f a| + B * ‖x-Y a‖ ^ (-(1-α)) + ‖L a‖
  have hL : Integrable L μ := integrable_plainLinear S hi hx hm hC hδ ha
  have hG : Integrable G μ := ((hi.abs.const_mul (3/π * δ⁻¹)).add
    ((hm.integrable S.measurable hx).const_mul B)).add hL.norm
  have hR (z : ℂ) : Integrable (R z) μ :=
    ((hf (diskValue z)).sub (hf (diskValue x))).sub (hL.apply_continuousLinearMap (z-x))
  have hv : Tendsto (fun z ↦ ∫ a, F z a ∂μ) (𝓝[closedBall (0:ℂ) 1] x) (𝓝 0) := by
    refine hm.integral_zero hG B ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hδ))] with z hz hzx
      have hz1 := mem_closedBall_zero_iff.mp hz
      refine ⟨((hR z).norm.const_mul _).aestronglyMeasurable,?_⟩
      filter_upwards [ha,S.support,S.no_atom ⟨x,mem_closedBall_zero_iff.mpr hx⟩,
        S.no_atom ⟨z,hz⟩] with a h hy hn hn'
      rw [mem_ball,dist_eq_norm] at hzx
      have h1 := kernelDiff_weighted hx hz1 hy hn hn' hα hα1 hC hδ hzx h
      have h2 : ‖z-x‖⁻¹ * ‖L a (z-x)‖ ≤ ‖L a‖ := by
        rcases eq_or_ne z x with he | he
        · simp [he]
        rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he)),mul_comm]
        exact (L a).le_opNorm _
      have h3 : ‖z-x‖⁻¹ * ‖P z a-P x a‖ ≤
          3/π * δ⁻¹ * |f a| + B * (‖x-Y a‖ ^ (-(1-α)) + ‖z-Y a‖ ^ (-(1-α))) := by
        unfold P
        rw [diskValue_eq hz1,diskValue_eq hx,← sub_mul]
        exact h1
      unfold F R
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)).trans ?_
      rw [mul_add]
      exact (add_le_add h3 h2).trans_eq (by unfold G; ring)
    · filter_upwards [S.support,S.no_atom ⟨x,mem_closedBall_zero_iff.mpr hx⟩] with a hy hn
      have hd := (hasFDerivAt_kernelLinear hx hy hn).const_mul (f a)
      refine ((hasFDerivAt_iff_tendsto.mp hd).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      unfold F R P L
      rw [diskValue_eq (mem_closedBall_zero_iff.mp hz),diskValue_eq hx,
        mul_comm (f a) (kernel z _),mul_comm (f a) (kernel x _)]
  rw [hasFDerivWithinAt_iff_tendsto]
  refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hv
  have he : plainPotential μ Y f z - plainPotential μ Y f x - plainLinear μ Y f x (z-x) =
      ∫ a, R z a ∂μ := by
    unfold plainPotential plainLinear
    rw [ContinuousLinearMap.integral_apply hL,← integral_sub (hf _) (hf _)]
    exact (integral_sub (show Integrable (fun a ↦ P z a-P x a) μ from
      (hf (diskValue z)).sub (hf (diskValue x))) (hL.apply_continuousLinearMap (z-x))).symm
  unfold F
  rw [he,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal
namespace GeometricAnalysis.DiskPotential

/-- **圆周密度减常数不改变势**

设 $`b\in\mathbb R`，对每个 $`x\in\overline D` 有 $`K(x,P)g\in L^1(J)`。
则 $`K(x,P)(g-b)\in L^1(J)` 对所有闭盘点成立，
且 $`K_P(g-b)=K_Pg`。 -/
theorem plain_arc_sub_constant {g : ℝ → ℝ} (hf : kernelIntegrable arc (circleMap 0 1) g)
    (b : ℝ) :
    kernelIntegrable arc (circleMap 0 1) (fun θ ↦ g θ-b) ∧
      plainPotential arc (circleMap 0 1) (fun θ ↦ g θ-b) =
        plainPotential arc (circleMap 0 1) g := by
  have hk (z : DiskPoint) : Integrable (fun θ ↦ kernel z (circleMap 0 1 θ) * b) arc := by
    refine (arc_source.integrable (memLp_const (μ := arc) (p := 4) b |>.toLp _) z).congr ?_
    filter_upwards [(memLp_const (μ := arc) (p := 4) b).coeFn_toLp] with θ hθ
    exact congrArg (kernel z (circleMap 0 1 θ) * ·) hθ
  have he (z : ℂ) : plainPotential arc (circleMap 0 1) (fun θ ↦ g θ-b) z =
      plainPotential arc (circleMap 0 1) g z := by
    unfold plainPotential
    have h0 : (∫ θ, kernel (diskValue z) (circleMap 0 1 θ) * b ∂arc) = 0 := by
      rw [integral_mul_const]
      simp_rw [fun θ ↦ kernel_symm (diskValue z : ℂ) (circleMap 0 1 θ)]
      rw [kernel_mean (mem_closedBall_zero_iff.mp (diskValue z).property),zero_mul]
    simp_rw [mul_sub]
    rw [integral_sub (hf _) (hk _),h0,sub_zero]
  exact ⟨fun z ↦ by simp only [mul_sub]; exact (hf z).sub (hk z),funext he⟩

/-- **混合联合势直至边界的全微分**

设 $`q>1,\ u\in Y_q,\ v\in Y_4,\ c\in\mathbb R,\ w=c+Tv+Qu`，
记 $`F=v_1+u_1,\ G=v_2+u_2`。
取 $`x\in\overline D,\ b\in\mathbb R,\ 0<\alpha<1,\ C,B\ge0,\ \delta,\eta>0`。
若在 $`D\cap B_\delta(x)` 内几乎处处有 $`|F|\le C`，且在
$`|x-P(\theta)|<\eta` 处几乎处处有 $`|G(\theta)-b|\le B|x-P(\theta)|^\alpha`，
则 $`w` 在 $`x` 沿闭盘可微，且
$$`D_{\overline D}w(x)=\mathcal L_{\mathrm{id}} F(x)+\mathcal L_P (G-b)(x).` -/
theorem mixed_hasFDerivWithinAt {q : ℝ} (hq : 1 < q) (u : QData q) (v : Data)
    {w : DiskFunction} {c : ℝ} (hw : w = constantDisk c + TC v + jointPotential hq u)
    {x : ℂ} (hx : ‖x‖ ≤ 1)
    {b α C B δ η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η)
    (hf : ∀ᵐ y ∂area, ‖x-y‖ < δ → |v.1 y + u.1 y| ≤ C)
    (hg : ∀ᵐ θ ∂arc, ‖x-circleMap 0 1 θ‖ < η →
      |v.2 θ + u.2 θ-b| ≤ B * ‖x-circleMap 0 1 θ‖ ^ α) :
    HasFDerivWithinAt (diskExtension w)
      (plainLinear area id (fun y ↦ v.1 y + u.1 y) x +
        plainLinear arc (circleMap 0 1) (fun θ ↦ v.2 θ + u.2 θ-b) x) (closedBall 0 1) x := by
  obtain ⟨hk,hl,he⟩ := mixed_plain hq u v hw
  have hi : Integrable (fun y ↦ v.1 y + u.1 y) area :=
    ((Lp.memLp v.1).integrable (by norm_num)).add
      ((Lp.memLp u.1).integrable (ENNReal.one_le_ofReal.mpr hq.le))
  have hj : Integrable (fun θ ↦ v.2 θ + u.2 θ-b) arc :=
    (((Lp.memLp v.2).integrable (by norm_num)).add
      ((Lp.memLp u.2).integrable (ENNReal.one_le_ofReal.mpr hq.le))).sub (integrable_const b)
  have ha := plain_hasFDerivWithinAt area_source hi hk hx (le_refl (0:ℝ)) zero_lt_one
    (by simpa using inverseMoment_area) hC hδ (by simpa using hf)
  obtain ⟨hl',hp⟩ := plain_arc_sub_constant hl b
  have hb := plain_hasFDerivWithinAt arc_source hj hl' hx hα.le hα1
    (inverseMoment_arc (sub_pos.mpr hα1) (sub_lt_self _ hα)) hB hη hg
  rw [hp] at hb
  rw [funext he]
  exact (ha.const_add c).add hb

/-- **混合联合势的经典外法向导数**

设 $`q>1,\ u\in Y_q,\ v\in Y_4,\ c\in\mathbb R,\ w=c+Tv+Qu`，
$`m(v)+m(u)=0`。记 $`F=v_1+u_1,\ G=v_2+u_2`。
取 $`|x|=1,\ b\in\mathbb R,\ 0<\alpha<1,\ C,B\ge0,\ \delta,\eta>0`。
若在 $`D\cap B_\delta(x)` 内几乎处处有 $`|F|\le C`，且在
$`|x-P(\theta)|<\eta` 处几乎处处有 $`|G(\theta)-b|\le B|x-P(\theta)|^\alpha`，
则 $`w` 在 $`x` 沿闭盘可微且 $`D_{\overline D}w(x)[x]=b`。 -/
theorem mixed_normal {q : ℝ} (hq : 1 < q) (u : QData q) (v : Data)
    {w : DiskFunction} {c : ℝ} (hw : w = constantDisk c + TC v + jointPotential hq u)
    (hm : totalSource v + jointMean u = 0) {x : ℂ} (hx : ‖x‖ = 1)
    {b α C B δ η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η)
    (hf : ∀ᵐ y ∂area, ‖x-y‖ < δ → |v.1 y + u.1 y| ≤ C)
    (hg : ∀ᵐ θ ∂arc, ‖x-circleMap 0 1 θ‖ < η →
      |v.2 θ + u.2 θ-b| ≤ B * ‖x-circleMap 0 1 θ‖ ^ α) :
    DifferentiableWithinAt ℝ (diskExtension w) (closedBall 0 1) x ∧
      fderivWithin ℝ (diskExtension w) (closedBall 0 1) x x = b := by
  have h := (mixed_hasFDerivWithinAt hq u v hw hx.le hα hα1 hC hB hδ hη hf hg
    ).differentiableWithinAt
  have hr := mixed_radial hq u v hw hm hx hα hα1 hC hB hδ hη hf hg
  have hs : MapsTo (fun r : ℝ ↦ r • x) (Icc 0 1) (closedBall 0 1) := by
    intro r h
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1,hx,mul_one]
    exact h.2
  have hd := h.hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq 1
    ((hasDerivAt_id' (1 : ℝ)).smul_const x).hasDerivWithinAt hs (one_smul ℝ _).symm
  rw [one_smul] at hd
  have ht := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) 1 ⟨zero_le_one,le_rfl⟩
  exact ⟨h,(hd.derivWithin ht).symm.trans ((hr.mono Icc_subset_Iic_self).derivWithin ht)⟩

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section
open Real Metric Set MeasureTheory Filter
open GeometricAnalysis.DiskTools.Neumann
open scoped Topology ENNReal ContDiff
namespace GeometricAnalysis.DiskPotential

/-- **变动中心补偿后的一阶势连续性**

设 $`\mu(A)<\infty,\ S(\mu,Y,M),\ f\in L^1(\mu),\ x\in\overline D`，
$`\alpha\in\mathbb R,\ M_{1-\alpha}(\mu,Y),\ C\ge0,\ \delta>0`，
$`b:\mathbb C\to\mathbb R` 在 $`x` 沿闭盘连续。若对充分靠近 $`x` 的每个
$`z\in\overline D`，几乎处处 $`|z-Y|<\delta\Rightarrow |f-b(z)|\le C|z-Y|^\alpha`，
则 $`z\mapsto\mathcal L_Y(f-b(z))(z)` 在 $`x` 沿闭盘连续。 -/
theorem continuousWithinAt_plainLinear {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {Y : A → ℂ} {M : ℝ} (S : Source μ Y M)
    {f : A → ℝ} (hi : Integrable f μ) {x : ℂ} (hx : ‖x‖ ≤ 1)
    {α C δ : ℝ} (hm : inverseMoment μ Y (1-α)) (hC : 0 ≤ C) (hδ : 0 < δ)
    {b : ℂ → ℝ} (hb : ContinuousWithinAt b (closedBall 0 1) x)
    (ha : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, ∀ᵐ a ∂μ,
      ‖z-Y a‖ < δ → |f a-b z| ≤ C * ‖z-Y a‖ ^ α) :
    ContinuousWithinAt (fun z ↦ plainLinear μ Y (fun a ↦ f a-b z) z) (closedBall 0 1) x := by
  let L (z : ℂ) (a : A) := (f a-b z) • kernelLinear z (Y a)
  let F (z : ℂ) (a : A) := ‖L z a-L x a‖
  let G (a : A) := 1/π * δ⁻¹ * (|f a|+(|b x|+1)) + ‖L x a‖
  have hL : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, Integrable (L z) μ := by
    filter_upwards [self_mem_nhdsWithin,ha] with z hz h
    exact integrable_plainLinear S (hi.sub (integrable_const (b z))) (mem_closedBall_zero_iff.mp hz)
      hm hC hδ h
  have hx' := mem_closedBall_zero_iff.mpr hx
  have hLx := hL.self_of_nhdsWithin hx'
  have hG : Integrable G μ :=
    ((hi.abs.add (integrable_const (|b x|+1))).const_mul (1/π * δ⁻¹)).add hLx.norm
  have hv : Tendsto (fun z ↦ ∫ a, F z a ∂μ) (𝓝[closedBall (0:ℂ) 1] x) (𝓝 0) := by
    refine hm.integral_zero hG (C/π) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,ha,hL,hb.abs.eventually
        (gt_mem_nhds (lt_add_one |b x|))] with z hz h hl hzz
      refine ⟨(hl.sub hLx).norm.aestronglyMeasurable,?_⟩
      filter_upwards [h,S.support,S.no_atom ⟨z,hz⟩] with a he hy hn
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ((add_le_add
        (kernelLinear_weighted (mem_closedBall_zero_iff.mp hz) hy hn hC hδ he) le_rfl).trans ?_)
      unfold G
      rw [add_right_comm]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add le_rfl hzz.le)) (by positivity)) le_rfl) le_rfl
    · filter_upwards [S.support,S.no_atom ⟨x,hx'⟩] with a hy hn
      have h : ContinuousWithinAt (fun z ↦ L z a) (closedBall 0 1) x :=
        (continuousWithinAt_const.sub hb).smul
          (continuousAt_kernelLinear hx hy hn).continuousWithinAt
      exact tendsto_iff_norm_sub_tendsto_zero.mp h
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hv
  filter_upwards [hL] with z hz
  change ‖(∫ a, L z a ∂μ) - ∫ a, L x a ∂μ‖ ≤ _
  rw [← integral_sub hz hLx]
  exact norm_integral_le_integral_norm _

/-- **有界体源与局部 Hölder 圆周源下混合势的一阶正则性**

设 $`q>1,\ u\in L^q(D)\times L^q(J),\ v\in L^4(D)\times L^4(J)`，
$`w=c+Tv+Q_q u` 为两组圆盘势与常数之和，$`x\in\overline D`。
若 $`0<\alpha<1,\ C,B\ge0,\ \delta,\eta>0`，$`b:\mathbb C\to\mathbb R`
在充分靠近 $`x` 的每个 $`z\in\overline D` 处沿闭盘连续，且对这样的 $`z` 几乎处处有
$$`|z-y|<\delta\Rightarrow |v_1(y)+u_1(y)|\le C,\quad
|z-P(\theta)|<\eta\Rightarrow |v_2(\theta)+u_2(\theta)-b(z)|\le B|z-P(\theta)|^\alpha,`
则 $`w` 在 $`x` 沿闭盘为 $`C^1`。 -/
theorem mixed_c1_withinAt {q : ℝ} (hq : 1 < q) (u : QData q) (v : Data)
    {w : DiskFunction} {c : ℝ} (hw : w = constantDisk c + TC v + jointPotential hq u)
    {x : ℂ} (hx : ‖x‖ ≤ 1) {b : ℂ → ℝ}
    (hb : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, ContinuousWithinAt b (closedBall 0 1) z)
    {α C B δ η : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 < δ) (hη : 0 < η)
    (hf : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, ∀ᵐ y ∂area,
      ‖z-y‖ < δ → |v.1 y + u.1 y| ≤ C)
    (hg : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, ∀ᵐ θ ∂arc, ‖z-circleMap 0 1 θ‖ < η →
      |v.2 θ + u.2 θ-b z| ≤ B * ‖z-circleMap 0 1 θ‖ ^ α) :
    ContDiffWithinAt ℝ 1 (diskExtension w) (closedBall 0 1) x := by
  have hi : Integrable (fun y ↦ v.1 y + u.1 y) area :=
    ((Lp.memLp v.1).integrable (by norm_num)).add
      ((Lp.memLp u.1).integrable (ENNReal.one_le_ofReal.mpr hq.le))
  have hj : Integrable (fun θ ↦ v.2 θ + u.2 θ) arc :=
    ((Lp.memLp v.2).integrable (by norm_num)).add
      ((Lp.memLp u.2).integrable (ENNReal.one_le_ofReal.mpr hq.le))
  let L (z : ℂ) := plainLinear area id (fun y ↦ v.1 y + u.1 y) z +
    plainLinear arc (circleMap 0 1) (fun θ ↦ v.2 θ + u.2 θ-b z) z
  have hc : ∀ᶠ z in 𝓝[closedBall (0:ℂ) 1] x, ContinuousWithinAt L (closedBall 0 1) z := by
    filter_upwards [self_mem_nhdsWithin,hb,eventually_eventually_nhdsWithin.mpr hf,
      eventually_eventually_nhdsWithin.mpr hg] with z hz h hz₁ hz₂
    have hz' := mem_closedBall_zero_iff.mp hz
    have ha := continuousWithinAt_plainLinear area_source hi hz' (α := 0)
      (by simpa using inverseMoment_area) hC hδ (b := fun _ ↦ 0) continuousWithinAt_const
      (by simpa using hz₁)
    simp only [sub_zero] at ha
    have he := continuousWithinAt_plainLinear arc_source hj hz'
      (inverseMoment_arc (sub_pos.mpr hα1) (sub_lt_self 1 hα)) hB hη h hz₂
    exact ha.add he
  rw [show (1:ℕ∞ω) = 0+1 by simp,
    contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp),
    insert_eq_of_mem (mem_closedBall_zero_iff.mpr hx)]
  refine ⟨_,inter_mem self_mem_nhdsWithin (hf.and hg),inter_subset_left,by simp,L,
    ?_,(contDiffWithinAt_zero (mem_closedBall_zero_iff.mpr hx)).mpr
      ⟨_,hc,fun z hz ↦ ContinuousWithinAt.mono hz.2 inter_subset_left⟩⟩
  intro z hz
  exact mixed_hasFDerivWithinAt hq u v hw (mem_closedBall_zero_iff.mp hz.1)
    hα hα1 hC hB hδ hη hz.2.1 hz.2.2

end GeometricAnalysis.DiskPotential
end
