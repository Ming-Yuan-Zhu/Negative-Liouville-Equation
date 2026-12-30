module

public import «几何分析».DiskAnalysis.Neumann
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# 幂核的矩估计与势函数的配对
-/

set_option doc.verso true

public noncomputable section

open Real Filter MeasureTheory Metric Set GeometricAnalysis.DiskTools.Neumann
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskPotential

variable {d : ℝ}

/-- **对数差的单侧幂估计**

设 $`0<d\le 1`，$`a,b>0`，$`r\ge 0`，$`a-b\le r`。则
$$`\log a-\log b\le d^{-1}r^d b^{-d}.` -/
theorem log_sub_power (hd : 0 < d) (hd' : d ≤ 1) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (h : a - b ≤ r) :
    log a - log b ≤ d⁻¹ * r ^ d * b ^ (-d) := by
  have hu : a ^ d ≤ b ^ d + r ^ d :=
    (Real.rpow_le_rpow ha.le (show a ≤ b + r by linarith) hd.le).trans
      (Real.rpow_add_le_add_rpow hb.le hr hd.le hd')
  have hb' := rpow_pos_of_pos hb d
  have hl := log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos ha d) hb')
  rw [log_div (rpow_pos_of_pos ha d).ne' hb'.ne', log_rpow ha, log_rpow hb] at hl
  have he := div_le_div_of_nonneg_right hu hb'.le
  rw [add_div, div_self hb'.ne'] at he
  rw [rpow_neg hb.le, mul_assoc, ← div_eq_mul_inv, ← div_eq_inv_mul, le_div_iff₀ hd]
  linarith

/-- **对数差的双侧幂估计**

若 $`0<d\le1`，$`a,b>0` 且 $`|a-b|\le r`，则
$$`|\log a-\log b|\le d^{-1}r^d(a^{-d}+b^{-d}).` -/
theorem log_diff_power (hd : 0 < d) (hd' : d ≤ 1) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : |a - b| ≤ r) :
    |log a - log b| ≤ d⁻¹ * r ^ d * (a ^ (-d) + b ^ (-d)) := by
  have hr := (abs_nonneg _).trans h
  obtain ⟨hab, hba⟩ := abs_sub_le_iff.mp h
  rw [mul_add]
  exact abs_sub_le_iff.mpr
    ⟨(log_sub_power hd hd' ha hb hr hab).trans (le_add_of_nonneg_left (by positivity)),
     (log_sub_power hd hd' hb ha hr hba).trans (le_add_of_nonneg_right (by positivity))⟩

/-- **圆盘 Neumann 核的幂模估计**

设 $`0<d\le1`，$`x,z,y\in\overline{B_1}\subset\mathbb C`，$`x\ne y,z\ne y`，
$`G(x,y)=-(\log|x-y|+\log|1-\bar yx|)/(2\pi)`。则
$$`|G(x,y)-G(z,y)|\le\frac{|x-z|^d}{\pi d}(|x-y|^{-d}+|z-y|^{-d}).` -/
theorem kernel_diff_power (hd : 0 < d) (hd' : d ≤ 1) {x z y : ℂ}
    (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) (hzy : z ≠ y) :
    |kernel x y - kernel z y| ≤ d⁻¹ / π * ‖x - z‖ ^ d *
      (‖x - y‖ ^ (-d) + ‖z - y‖ ^ (-d)) := by
  have ax := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have az := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have ix := image_ge hx hy
  have iz := image_ge hz hy
  have hl := log_diff_power hd hd' ax az (r := ‖x - z‖) (by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-y) (z-y))
  have hi := log_diff_power hd hd' (ax.trans_le ix) (az.trans_le iz) (r := ‖x - z‖) (by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul, Complex.norm_conj, norm_sub_rev z]
    exact mul_le_of_le_one_left (norm_nonneg _) hy)
  have hw := add_le_add (rpow_le_rpow_of_nonpos ax ix (neg_nonpos.mpr hd.le))
    (rpow_le_rpow_of_nonpos az iz (neg_nonpos.mpr hd.le))
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [kernel, kernel, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [neg_sub_neg, add_sub_add_comm, ← neg_sub (log ‖x-y‖), ← neg_sub (log ‖1 - conj y*x‖)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg]
  refine (add_le_add hl hi').trans (le_of_eq ?_)
  field_simp
  ring

/-- **对数在有界区间上的幂控制**

若 $`0<d\le1` 且 $`0<a\le2`，则 $`|\log a|\le2d^{-1}a^{-d}`。 -/
theorem log_abs_power (hd : 0 < d) (hd' : d ≤ 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2) :
    |log a| ≤ 2 * d⁻¹ * a ^ (-d) := by
  have hs : a ^ d ≤ 2 :=
    (rpow_le_rpow ha.le ha' hd.le).trans
      ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd').trans (by simp))
  have hu : 1 ≤ 2 * a ^ (-d) := by
    rw [rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos ha d), one_mul]
    exact hs
  have hb := mul_le_mul_of_nonneg_right (one_le_inv₀ hd |>.mpr hd')
    (show 0 ≤ 2 * a ^ (-d) by positivity)
  have hl := neg_rpow_div_le_log ha.le hd
  rw [div_eq_mul_inv] at hl
  exact abs_le.mpr ⟨by linarith [show 0 ≤ d⁻¹ * a ^ (-d) by positivity],
    by linarith [log_le_sub_one_of_pos ha]⟩

/-- **圆盘 Neumann 核的任意小幂控制**

若 $`0<d\le1`，$`x,y\in\overline{B_1}\subset\mathbb C` 且 $`x\ne y`，则
$$`|G(x,y)|\le\frac{2}{\pi d}|x-y|^{-d}.` -/
theorem kernel_power (hd : 0 < d) (hd' : d ≤ 1) {x y : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    |kernel x y| ≤ 2 * d⁻¹ / π * ‖x - y‖ ^ (-d) := by
  have ax := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ix := image_ge hx hy
  have hl := log_abs_power hd hd' ax ((norm_sub_le _ _).trans (by linarith))
  have hi := log_abs_power hd hd' (ax.trans_le ix) ((norm_sub_le _ _).trans (by
    rw [norm_one, norm_mul, Complex.norm_conj]
    linarith [mul_le_of_le_one_left (norm_nonneg x) hy]))
  have hw := rpow_le_rpow_of_nonpos ax ix (neg_nonpos.mpr hd.le)
  rw [kernel, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (div_le_iff₀ (by positivity)).mpr ((abs_add_le _ _).trans ?_)
  refine (add_le_add hl (hi.trans (mul_le_mul_of_nonneg_left hw (by positivity)))).trans
    (le_of_eq ?_)
  field_simp
  ring

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section

open Real Filter MeasureTheory Metric Set GeometricAnalysis.DiskTools.Neumann
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskPotential

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℂ} {M p q : ℝ}

/-- **对偶幂指数**

对 $`p>1` 取 $`d=2/(3p)`。 -/
@[expose] def momentExponent (p : ℝ) := 2 / (3 * p)

/-- **对偶幂指数范围**

若 $`p>1`，则 $`0<d=2/(3p)\le1`。 -/
theorem momentExponent_range (hp : 1 < p) :
    0 < momentExponent p ∧ momentExponent p ≤ 1 := by
  unfold momentExponent
  have : 0 < p := by linarith
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- **从圆盘源测度的已知矩得到任意对偶可积指数**

设 $`Y` 为源测度 $`(\Omega,\mu)` 到闭单位盘的可测映射，满足
$`\mathrm{Source}(\mu,Y,M)`，特别地
$`\||x-Y|^{-1/2}\|_{4/3}\le M` 对所有闭盘上的 $`x` 成立。
若 $`p>1,\ d=2/(3p)`，则每个上述 $`x` 满足
$$`|x-Y|^{-d}\in L^p(\mu),\qquad \||x-Y|^{-d}\|_{p}\le M^{4/(3p)}.` -/
theorem power_moment (S : Source μ Y M) (hp : 1 < p) (x : DiskPoint) :
    MemLp (fun a ↦ ‖(x : ℂ) - Y a‖ ^ (-momentExponent p)) (ENNReal.ofReal p) μ ∧
    lpNorm (fun a ↦ ‖(x : ℂ) - Y a‖ ^ (-momentExponent p)) (ENNReal.ofReal p) μ ≤
      M ^ (4 / (3*p)) := by
  have hp0 : 0 < p := by linarith
  have hp1 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  let W := fun a ↦ ‖(x : ℂ) - Y a‖ ^ (-momentExponent p)
  have hm : AEStronglyMeasurable W μ :=
    ((measurable_const.sub S.measurable).norm.pow_const _).aestronglyMeasurable
  have he : (fun a ↦ ‖W a‖ ^ (ENNReal.ofReal p).toReal) =
      fun a ↦ ‖(weight x ∘ Y) a‖ ^ (4/3 : ℝ≥0∞).toReal := by
    funext a
    rw [show W a = ‖(x : ℂ) - Y a‖ ^ (-momentExponent p) from rfl,
      Function.comp_apply, weight, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), sqrt_eq_rpow, ← rpow_neg (norm_nonneg _),
      ← rpow_mul (norm_nonneg _),
      ← rpow_mul (norm_nonneg _), ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    congr 1
    unfold momentExponent
    field_simp
    ring
  constructor
  · rw [← integrable_norm_rpow_iff hm hp1 ENNReal.ofReal_ne_top, he]
    exact (S.mem x).integrable_norm_rpow (by norm_num) (by finiteness)
  · have h := rpow_le_rpow lpNorm_nonneg (S.bound x)
      (show 0 ≤ 4 / (3*p) by positivity)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness)
      (S.mem x).aestronglyMeasurable, ← he,
      ← rpow_mul (integral_nonneg (fun _ ↦ by positivity)),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
      show ((4:ℝ)/3)⁻¹ * (4/(3*p)) = p⁻¹ by ring] at h
    rw [lpNorm_eq_integral_norm_rpow_toReal hp1 ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp0.le]
    simpa only [ENNReal.toReal_ofReal hp0.le] using h

/-- **任意共轭指数下的加权积分界**

若 $`1<p,q<\infty,\ 1/p+1/q=1`，$`f\in L^q(\mu), w\in L^p(\mu)`，
$`A\ge0` 且 $`|F|\le A w|f|` 几乎处处，则
$`|\int F\,d\mu|\le A\|w\|_p\|f\|_q`。 -/
theorem power_integral_bound (hpq : Real.HolderConjugate p q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) {w F : α → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) μ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᵐ a ∂μ, ‖F a‖ ≤ A * w a * ‖f a‖) :
    ‖∫ a, F a ∂μ‖ ≤ A * lpNorm w (ENNReal.ofReal p) μ * ‖f‖ := by
  let := hpq.ennrealOfReal
  have hf := Lp.memLp f
  have hmul := hw.integrable_mul hf
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := 1)
      hw.aestronglyMeasurable hf.aestronglyMeasurable)
  rw [ENNReal.toReal_mul] at ht
  change lpNorm (w * (f : α → ℝ)) 1 μ ≤ lpNorm w (ENNReal.ofReal p) μ * ‖f‖ at ht
  rw [lpNorm_one_eq_integral_norm hmul.aestronglyMeasurable] at ht
  refine (norm_integral_le_of_norm_le (hmul.norm.const_mul A) ?_).trans ?_
  · filter_upwards [h] with a ha
    rw [Pi.mul_apply, norm_mul, ← mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_norm_self _) hA) (norm_nonneg _))
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hA

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section

open Real Filter MeasureTheory Metric Set GeometricAnalysis.DiskTools.Neumann
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskPotential

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℂ} {M p q : ℝ}

/-- **圆盘 Neumann 势的核积分**

给定测度空间 $`(\Omega,\mu)`、$`Y:\Omega\to\mathbb C`、$`1<q<\infty`、
$`f\in L^q(\mu)`，对 $`x\in\overline{B_1}` 记
$`P_Y f(x)=\int_\Omega G(x,Y(a)) f(a)\,d\mu(a)`。 -/
@[expose] def qPotential (Y : α → ℂ) (f : Lp ℝ (ENNReal.ofReal q) μ) (x : DiskPoint) :=
  ∫ a, kernel x (Y a) * f a ∂μ

/-- **圆盘 Neumann 核与源项的绝对可积性**

若 $`\mathrm{Source}(\mu,Y,M)`，$`1<q<\infty`，$`f\in L^q(\mu)`，
则对所有 $`x\in\overline{B_1}` 有 $`G(x,Y) f\in L^1(\mu)`。 -/
theorem qPotential_integrable (S : Source μ Y M) (hq : 1 < q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) (x : DiskPoint) :
    Integrable (fun a ↦ kernel x (Y a) * f a) μ := by
  have hpq := (Real.HolderConjugate.conjExponent hq).symm
  let := hpq.ennrealOfReal
  have hp := (Real.holderConjugate_iff.mp hpq).1
  obtain ⟨hd,hd'⟩ := momentExponent_range hp
  have hk : MemLp (fun a ↦ kernel x (Y a)) (ENNReal.ofReal q.conjExponent) μ := by
    refine ((power_moment S hp x).1.const_mul (2 * (momentExponent q.conjExponent)⁻¹ / π)).of_le
      ?_ ?_
    · have hY := S.measurable
      have hc := Complex.continuous_conj.measurable.comp hY
      exact (((Real.measurable_log.comp ((measurable_const.sub hY).norm)).add
        (Real.measurable_log.comp
          ((measurable_const.sub (hc.mul measurable_const)).norm))).neg.div_const
        _).aestronglyMeasurable
    · filter_upwards [S.support, S.no_atom x] with a ha hne
      exact (kernel_power hd hd' (mem_closedBall_zero_iff.mp x.property) ha hne).trans
        (le_norm_self _)
  exact hk.integrable_mul (Lp.memLp f)

/-- **核积分绝对值的一致上界**

设 $`\mathrm{Source}(\mu,Y,M)`，$`p,q>1` 共轭，$`d=2/(3p)`。对任意
$`f\in L^q(\mu),x\in\overline{B_1}` 及满足 $`|F|\le|G(x,Y)f|` 几乎处处的
$`F:\Omega\to\mathbb R`，有
$$`\left|\int F\,d\mu\right|\le\frac{2}{\pi d}M^{4/(3p)}\|f\|_q.` -/
theorem qPotential_majorant (S : Source μ Y M) (hpq : Real.HolderConjugate p q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) (x : DiskPoint) {F : α → ℝ}
    (h : ∀ᵐ a ∂μ, ‖F a‖ ≤ ‖kernel x (Y a) * f a‖) :
    ‖∫ a, F a ∂μ‖ ≤ 2 * (momentExponent p)⁻¹ / π * M ^ (4 / (3*p)) * ‖f‖ := by
  have hp := (Real.holderConjugate_iff.mp hpq).1
  obtain ⟨hd,hd'⟩ := momentExponent_range hp
  obtain ⟨hm,hb⟩ := power_moment S hp x
  refine (power_integral_bound hpq f hm (A := 2 * (momentExponent p)⁻¹ / π)
    (by positivity) ?_).trans ?_
  · filter_upwards [h, S.support, S.no_atom x] with a ha hs hn
    rw [norm_mul] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right
      (kernel_power hd hd' (mem_closedBall_zero_iff.mp x.property) hs hn) (norm_nonneg _))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by positivity)) (by rw [Lp.norm_def]; positivity)

/-- **任意有限指数下圆盘 Neumann 势的 Hölder 估计**

若 $`\mathrm{Source}(\mu,Y,M)`，$`p,q>1` 共轭，$`d=2/(3p)`，则对任意
$`f\in L^q(\mu),x,z\in\overline{B_1}`，
$$`|P_Y f(x)-P_Y f(z)|\le \frac{2 |x-z|^d}{\pi d}M^{4/(3p)}\|f\|_q.` -/
theorem qPotential_diff (S : Source μ Y M) (hpq : Real.HolderConjugate p q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) (x z : DiskPoint) :
    dist (qPotential Y f x) (qPotential Y f z) ≤
      (momentExponent p)⁻¹ / π * dist x z ^ momentExponent p *
        (M ^ (4 / (3*p)) + M ^ (4 / (3*p))) * ‖f‖ := by
  have hp := (Real.holderConjugate_iff.mp hpq).1
  have hq := (Real.holderConjugate_iff.mp hpq.symm).1
  obtain ⟨hd,hd'⟩ := momentExponent_range hp
  obtain ⟨hm,hb⟩ := power_moment S hp x
  obtain ⟨hn,hc⟩ := power_moment S hp z
  rw [dist_eq_norm, qPotential, qPotential, ← integral_sub (qPotential_integrable S hq f x)
    (qPotential_integrable S hq f z)]
  refine (power_integral_bound hpq f (hm.add hn)
    (A := (momentExponent p)⁻¹ / π * dist x z ^ momentExponent p) (by positivity) ?_).trans ?_
  · filter_upwards [S.support, S.no_atom x, S.no_atom z] with a ha hx hz
    rw [← sub_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Subtype.dist_eq, dist_eq_norm]
    exact kernel_diff_power hd hd' (mem_closedBall_zero_iff.mp x.property)
      (mem_closedBall_zero_iff.mp z.property) ha hx hz
  · apply mul_le_mul_of_nonneg_right _ (by rw [Lp.norm_def]; positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let := hpq.ennrealOfReal
    exact (lpNorm_add_le hm (ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal q))).trans
      (add_le_add hb hc)

/-- **任意有限指数下的闭盘连续性**

若 $`\mathrm{Source}(\mu,Y,M),\ 1<q<\infty,\ f\in L^q(\mu)`，
则 $`P_Yf\in C(\overline{B_1})`。 -/
theorem qPotential_continuous (S : Source μ Y M) (hq : 1 < q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) : Continuous (qPotential Y f) := by
  have hpq := (Real.HolderConjugate.conjExponent hq).symm
  have hd := (momentExponent_range (Real.holderConjugate_iff.mp hpq).1).1
  let d := momentExponent q.conjExponent
  let K := M ^ (4 / (3 * q.conjExponent))
  let b (r : ℝ) := d⁻¹ / π * r ^ d * (K+K) * ‖f‖
  have hd' : 0 < d := hd
  have hb : Continuous b :=
    ((continuous_const.mul (Real.continuous_rpow_const hd'.le)).mul continuous_const).mul
      continuous_const
  have hzero : Tendsto b (𝓝 0) (𝓝 0) := by simpa [b, zero_rpow hd'.ne'] using hb.tendsto 0
  exact (Metric.equicontinuous_of_continuity_modulus b hzero
    (fun _ : Unit ↦ qPotential Y f) (fun x z _ ↦ qPotential_diff S hpq f x z)).continuous ()

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section

open Real Filter MeasureTheory Metric Set GeometricAnalysis.DiskTools.Neumann
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskPotential

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Y : α → ℂ} {Z : β → ℂ} {M N q : ℝ}

omit [IsFiniteMeasure μ] in
/-- **任意有限指数单源的闭盘势**

若 $`\mathrm{Source}(\mu,Y,M)`，$`q>1`，定义
$`Q_Y:L^q(\mu)\to C(\overline{B_1}),\ f\mapsto P_Y f`。 -/
@[expose] def qDisk (S : Source μ Y M) (hq : 1 < q)
    (f : Lp ℝ (ENNReal.ofReal q) μ) : DiskFunction :=
  ⟨qPotential Y f,qPotential_continuous S hq f⟩

omit [IsFiniteMeasure μ] in
/-- **单源闭盘势的上确界范数估计**

设 $`\mathrm{Source}(\mu,Y,M)`，$`q>1,\ p=q/(q-1),\ d=2/(3p)`。则
$`\|Q_Y f\|_\infty\le\frac{2}{\pi d} M^{4/(3p)}\|f\|_q` 对任意 $`f\in L^q(\mu)` 成立。 -/
theorem qDisk_bound (S : Source μ Y M) (hq : 1 < q) (f : Lp ℝ (ENNReal.ofReal q) μ) :
    ‖qDisk S hq f‖ ≤ 2 * (momentExponent q.conjExponent)⁻¹ / π *
      M ^ (4 / (3*q.conjExponent)) * ‖f‖ := by
  have hM := S.nonneg
  have hpq := (Real.HolderConjugate.conjExponent hq).symm
  have hd := (momentExponent_range (Real.holderConjugate_iff.mp hpq).1).1
  have hf : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; positivity
  exact (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
    qPotential_majorant S hpq f x (Eventually.of_forall fun _ ↦ le_rfl)

end GeometricAnalysis.DiskPotential
end

set_option doc.verso true

public noncomputable section

open Real Filter MeasureTheory Metric Set GeometricAnalysis.DiskTools.Neumann
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskPotential

variable {q : ℝ}

/-- **圆盘上的联合可积数据**

对 $`1<q<\infty`，记 $`Y_q=L^q(B_1,dA)\times L^q((-\pi,\pi],d\theta)`。 -/
abbrev QData (q : ℝ) := Lp ℝ (ENNReal.ofReal q) area × Lp ℝ (ENNReal.ofReal q) arc

/-- **联合势**

对 $`q>1`，$`u=(f,g)\in Y_q`，定义
$$`Q u(x)=\int_{B_1}G(x,y) f(y)\,dA+\int_{-\pi}^\pi G(x,e^{i\theta})g(\theta)\,d\theta.` -/
@[expose] def jointPotential (hq : 1 < q) (u : QData q) : DiskFunction :=
  qDisk area_source hq u.1 + qDisk arc_source hq u.2

/-- **归一化总源项**

对 $`q>1`，$`u=(f,g)\in Y_q`，定义
$$`m(u)=\frac{1}{2\pi}\bigg(\int_{B_1} f\,dA+\int_{-\pi}^\pi g\,d\theta\bigg).` -/
@[expose] def jointMean (u : QData q) : ℝ :=
  (2 * π)⁻¹ * ((∫ y, u.1 y ∂area) + ∫ θ, u.2 θ ∂arc)

end GeometricAnalysis.DiskPotential
end
