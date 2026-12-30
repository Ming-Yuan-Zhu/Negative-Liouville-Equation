module

public import «几何分析».DiskAnalysis.Green
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.FieldSimp
public import TauCeti.MeasureTheory.Function.UniformIntegrable
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# 径向差商与面积势的法向导数
-/

set_option doc.verso true

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann

open Real Filter MeasureTheory Metric Set
open scoped Topology ComplexConjugate

/-- 对数差的逆距离估计。若 $`a,b>0` 且 $`|a-b|\le r`，则
$`|\log a-\log b|\le r(1/a+1/b)`。 -/
theorem abs_log_diff_linear {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a - b| ≤ r) :
    |log a - log b| ≤ r * (a⁻¹ + b⁻¹) := by
  have hr := (abs_nonneg _).trans h
  have hs {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u - v ≤ r) :
      log u - log v ≤ r * v⁻¹ := by
    rw [← log_div hu.ne' hv.ne', ← div_eq_mul_inv]
    refine (log_le_sub_one_of_pos (div_pos hu hv)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
    linarith
  obtain ⟨hab, hba⟩ := abs_sub_le_iff.mp h
  rw [mul_add]
  exact abs_sub_le_iff.mpr
    ⟨(hs ha hb hab).trans (le_add_of_nonneg_left (by positivity)),
     (hs hb ha hba).trans (le_add_of_nonneg_right (by positivity))⟩

/-- 对数核差的逆距离估计。若 $`x,z,y\in K` 且 $`x\ne y\ne z`，则
$`|G(x,y)-G(z,y)|\le |x-z|(|x-y|^{-1}+|z-y|^{-1})/\pi`。 -/
theorem kernel_diff_linear {x z y : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    |kernel x y - kernel z y| ≤ 1 / π * ‖x - z‖ * (‖x - y‖⁻¹ + ‖z - y‖⁻¹) := by
  have ax := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have az := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have ix := image_ge hx hy
  have iz := image_ge hz hy
  have hd := abs_log_diff_linear ax az (r := ‖x - z‖) (by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-y) (z-y))
  have hi := abs_log_diff_linear (ax.trans_le ix) (az.trans_le iz) (r := ‖x - z‖) (by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul, Complex.norm_conj, norm_sub_rev z]
    exact mul_le_of_le_one_left (norm_nonneg _) hy)
  have hw := add_le_add (one_div_le_one_div_of_le ax ix) (one_div_le_one_div_of_le az iz)
  simp only [one_div] at hw
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [kernel, kernel, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [neg_sub_neg, add_sub_add_comm, ← neg_sub (log ‖x-y‖), ← neg_sub (log ‖1 - conj y*x‖)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg]
  refine (add_le_add hd hi').trans ?_
  field_simp
  exact le_of_eq (by ring)

@[expose] def radialQuotient (x : ℂ) (r : ℝ) (y : ℂ) : ℝ :=
  (kernel (r • x) y - kernel x y) / (r - 1)

/-- 径向差商的逐点极限。若 $`|x|=1`，$`y\in K\setminus\{x\}`，则
$`\lim_{r\uparrow 1}Q_r(x,y)=-1/(2\pi)`。 -/
theorem radialQuotient_limit {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    Tendsto (fun r ↦ radialQuotient x r y) (𝓝[<] (1 : ℝ)) (𝓝 (-1 / (2 * π))) := by
  have h := ((kernel_smooth hx.le hy hxy).differentiableAt (by simp)).hasFDerivAt
  have hd := (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h' : HasFDerivAt (fun z ↦ kernel z y) (fderiv ℝ (fun z ↦ kernel z y) x)
      ((fun r : ℝ ↦ r • x) 1) := by simpa using h
  have he := (h'.comp_hasDerivAt 1 hd).tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)
  simpa only [one_smul, kernel_normal hx hxy, funext (slope_def_field _ _),
    Function.comp_apply, radialQuotient] using he

/-- 径向差商的两极点估计。若 $`|x|=1`，$`0<r<1` 且 $`y\in K\setminus\{x,rx\}`，则
$`|Q_r(x,y)|\le(|rx-y|^{-1}+|x-y|^{-1})/\pi`。 -/
theorem radialQuotient_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hr : r ∈ Ioo 0 1)
    (hy : ‖y‖ ≤ 1) (hry : r • x ≠ y) (hxy : x ≠ y) :
    |radialQuotient x r y| ≤ 1 / π * (‖r • x - y‖⁻¹ + ‖x - y‖⁻¹) := by
  have hxr : ‖r • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx, mul_one]
    exact hr.2.le
  rw [radialQuotient, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hr.2.ne))]
  refine (kernel_diff_linear hxr hx.le hy hry hxy).trans ?_
  rw [show ‖r • x - x‖ = |r - 1| by
    rw [show r • x - x = (r-1) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, hx, mul_one]]
  exact le_of_eq (by ring)

/-- 圆周上的径向差商估计。若 $`|x|=|y|=1`，$`x\ne y` 且 $`0<r<1`，则
$`|Q_r(x,y)|\le 3/(\pi|x-y|)`。 -/
theorem radialQuotient_arc_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hr : r ∈ Ioo 0 1)
    (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    |radialQuotient x r y| ≤ 3 / π * ‖x - y‖⁻¹ := by
  have hxr : ‖r • x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx, mul_one]
  have ht := norm_sub_norm_le y (r • x)
  rw [hy, hxr, norm_sub_rev y] at ht
  have hh : 0 < ‖r • x - y‖ := (sub_pos.mpr hr.2).trans_le ht
  have h := norm_sub_le_norm_sub_add_norm_sub x (r • x) y
  rw [show x - r • x = (1-r) • x by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr.2),
    hx, mul_one] at h
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine (radialQuotient_le hx hr hy.le (sub_ne_zero.mp (norm_pos_iff.mp hh)) hxy).trans ?_
  have he : ‖r • x - y‖⁻¹ ≤ 2 * ‖x - y‖⁻¹ := by
    field_simp
    linarith
  calc
    _ ≤ 1 / π * (2 * ‖x - y‖⁻¹ + ‖x - y‖⁻¹) :=
      mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    _ = _ := by ring

/-- 径向差商的可测性。任取 $`x\in\mathbb C`、$`r\in\mathbb R`，
函数 $`Q_r(x,\cdot):\mathbb C\to\mathbb R` 为 Borel 可测。 -/
theorem radialQuotient_measurable (x : ℂ) (r : ℝ) : Measurable (radialQuotient x r) := by
  have hk (z : ℂ) : Measurable (fun y ↦ kernel z y) :=
    (((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).add
      (Real.measurable_log.comp ((measurable_const.sub
        (Complex.continuous_conj.measurable.mul measurable_const)).norm))).neg.div_const _)
  exact ((hk _).sub (hk _)).div_const _

/-- 积分势在半径上的差商。设 $`(A,\mu)` 为测度空间，$`Y:A\to K` 满足
源测度条件 $`S(\mu,Y,M)`，即 $`Y` 可测且几乎处处取值于闭盘，
对每个 $`z\in K` 有 $`\mu\{Y=z\}=0`，
$`|z-Y|^{-1/2}\in L^{4/3}(\mu)` 且其范数不超过 $`M\ge0`。若 $`f\in L^4(\mu)`，
$`|x|=1` 且 $`0<r<1`，则
$`(T_Y f(rx)-T_Y f(x))/(r-1)=\int_A Q_r(x,Y) f\,d\mu`。 -/
theorem Source.radial_slope {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Y : α → ℂ} {M : ℝ} (S : Source μ Y M) (f : Lp ℝ 4 μ)
    {x : ℂ} (hx : ‖x‖ = 1) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    slope (fun s : ℝ ↦ potential Y f (diskValue (s • x))) 1 r =
      ∫ a, radialQuotient x r (Y a) * f a ∂μ := by
  have hxr : ‖r • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx, mul_one]
    exact hr.2.le
  rw [slope_def_field, one_smul, potential, potential, ← integral_sub
    (S.integrable f (diskValue (r • x))) (S.integrable f (diskValue x)), ← integral_div]
  simp_rw [diskValue_eq hxr, diskValue_eq hx.le, radialQuotient, ← sub_mul, div_mul_eq_mul_div]

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso true

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann

open Real Filter MeasureTheory Metric Set
open scoped Topology ENNReal

/-- 逆距离的均匀积分估计。存在有限常数 $`C\ge0`，使得对每个 $`|z|\le1`，
$`\||z-\cdot|^{-1}\|_{L^{3/2}(D)}\le C`。 -/
theorem area_inverse_uniform :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      eLpNorm (fun y ↦ ‖z - y‖⁻¹) (3/2) area ≤ C := by
  let B := 2 * volume.real (ball (0 : ℂ) 1) * (2 ^ (1/2 : ℝ) / (1/2))
  refine ⟨ENNReal.ofReal (B ^ (2/3 : ℝ)), ENNReal.ofReal_ne_top, ?_⟩
  intro z hz
  have hs : -(Module.finrank ℝ ℂ : ℝ) < -(3/2:ℝ) := by
    norm_num [Complex.finrank_real_complex]
  have hsub : ball (0:ℂ) 1 ⊆ ball z 2 := by
    intro y hy
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hy])
  have hi := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs z (R := 2)
  let w (y : ℂ) := ‖z - y‖⁻¹
  have hw : AEStronglyMeasurable w area :=
    ((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable
  have he : (fun y ↦ ‖w y‖ ^ (3/2 : ℝ≥0∞).toReal) =
      (fun y : ℂ ↦ ‖z-y‖ ^ (-(3/2) : ℝ)) := by
    funext y
    rw [Real.norm_of_nonneg (by unfold w; positivity),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, rpow_neg (norm_nonneg _)]
    exact inv_rpow (norm_nonneg _) _
  have hmem : MemLp w (3/2) area := by
    rw [← integrable_norm_rpow_iff hw (by norm_num) (by finiteness), he]
    exact hi.mono_set hsub
  have hbound : lpNorm w (3/2) area ≤ B ^ (2/3 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hw, he,
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, inv_div]
    refine rpow_le_rpow (integral_nonneg fun y ↦ by positivity) ?_ (by norm_num)
    refine (setIntegral_mono_set hi (Eventually.of_forall fun y => rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall fun _ => @hsub _)).trans ?_
    rw [TauCeti.integral_norm_sub_rpow_ball hs (by norm_num)]
    norm_num [B, Complex.finrank_real_complex]
  have h' := ENNReal.ofReal_le_ofReal hbound
  change ENNReal.ofReal (eLpNorm w (3/2) area).toReal ≤ _ at h'
  rwa [ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne] at h'

/-- 径向差商的均匀可积性估计。存在有限常数 $`C\ge0`，使得对每个 $`|x|=1`、
$`0<r<1`，$`\|Q_r(x,\cdot)\|_{L^{3/2}(D)}\le C`。 -/
theorem radialQuotient_area_uniform :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : ℂ, ‖x‖ = 1 → ∀ r ∈ Ioo (0 : ℝ) 1,
      eLpNorm (radialQuotient x r) (3/2) area ≤ C := by
  obtain ⟨C, hC, hb⟩ := area_inverse_uniform
  refine ⟨‖1 / π‖ₑ * (C + C), by finiteness, ?_⟩
  intro x hx r hr
  have hxr : ‖r • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hx, mul_one]
    exact hr.2.le
  have hp : 1 ≤ (3/2 : ℝ≥0∞) := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  let w (z y : ℂ) := ‖z-y‖⁻¹
  refine (eLpNorm_mono_ae (g := (1 / π) • (w (r • x) + w x))
    (radialQuotient_measurable x r).aestronglyMeasurable ?_).trans ?_
  · filter_upwards [area_source.no_atom ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩,
      area_source.no_atom ⟨r • x, mem_closedBall_zero_iff.mpr hxr⟩, area_source.support]
      with y hxy hry hy
    exact (radialQuotient_le hx hr hy hry hxy).trans (le_norm_self _)
  rw [eLpNorm_const_smul]
  exact mul_le_mul' le_rfl ((eLpNorm_add_le hp).trans (add_le_add (hb _ hxr) (hb _ hx.le)))

/-- 面积差商的强收敛。对任意 $`|x|=1`，有
$`Q_r(x,\cdot)\to -1/(2\pi)` 于 $`L^{4/3}(D)`，其中 $`r\uparrow1`。 -/
theorem radialQuotient_area_limit {x : ℂ} (hx : ‖x‖ = 1) :
    Tendsto (fun r ↦ eLpNorm (radialQuotient x r - fun _ ↦ -1 / (2 * π)) (4/3) area)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := radialQuotient_area_uniform
  have hp : 1 ≤ (4/3 : ℝ≥0∞) := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  have hpq : (4/3 : ℝ≥0∞) < 3/2 := by
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num
  rw [tendsto_iff_seq_tendsto]
  intro r hr
  let F (n : ℕ) := if r n ∈ Ioo 0 1 then radialQuotient x (r n) else 0
  have hm (n : ℕ) : AEStronglyMeasurable (F n) area := by
    unfold F
    split
    · exact (radialQuotient_measurable _ _).aestronglyMeasurable
    · exact aestronglyMeasurable_const
  have hui : UnifIntegrable F (4/3) area := by
    refine unifIntegrable_of_eLpNorm_le hpq hC fun n ↦ ?_
    unfold F
    split
    · exact hb x hx _ ‹_›
    · simp
  have hq : ∀ᶠ n in atTop, F n = radialQuotient x (r n) := by
    filter_upwards [hr.eventually (Ioo_mem_nhdsLT zero_lt_one)] with n hn
    simp [F, hn]
  refine (tendsto_Lp_finite_of_tendsto_ae hp (by finiteness) hm
      (memLp_const (-1 / (2 * π))) hui ?_).congr' ?_
  · filter_upwards [area_source.no_atom ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩,
      area_source.support] with y hxy hy
    refine ((radialQuotient_limit hx hy hxy).comp hr).congr' ?_
    filter_upwards [hq] with n hn
    simp only [hn, Function.comp_apply, id_eq]
  · filter_upwards [hq] with n hn
    simp only [hn, Function.comp_apply]

/-- 面积势的内侧法向导数。若 $`f\in L^4(D)` 且 $`|x|=1`，则
$`\partial_r^-U_f(rx)|_{r=1}=-(2\pi)^{-1}\int_D f\,dA`。 -/
theorem area_normal (f : Lp ℝ 4 area) {x : ℂ} (hx : ‖x‖ = 1) :
    HasDerivWithinAt (fun r : ℝ ↦ potential id f (diskValue (r • x)))
      (-1 / (2 * π) * ∫ y, f y ∂area) (Iic 1) 1 := by
  let _ := conjugate
  let b : ℂ → ℝ := fun _ ↦ -1 / (2 * π)
  have hpq : (4/3 : ℝ≥0∞) ≤ 3/2 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  obtain ⟨C, hC, hb⟩ := radialQuotient_area_uniform
  have hQ : Tendsto (fun r ↦ 1 * lpNorm (radialQuotient x r - b) (4/3) area * ‖f‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (radialQuotient_area_limit hx)).mul_const ‖f‖
    simpa only [one_mul, ENNReal.toReal_zero, zero_mul, Function.comp_apply,
      toReal_eLpNorm, b] using h
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hm : MemLp (radialQuotient x r) (3/2) area :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((hb _ hx r hr).trans_lt hC.lt_top)
  have hn := hm.mono_exponent hpq
  have hb' : MemLp b (4/3) area := memLp_const _
  have ht := hn.sub hb'
  have h₁ : Integrable (fun y ↦ radialQuotient x r (id y) * f y) area :=
    hn.integrable_mul (Lp.memLp f)
  have h₂ : Integrable (fun y ↦ -1 / (2 * π) * f y) area :=
    hb'.integrable_mul (Lp.memLp f)
  rw [area_source.radial_slope f hx hr, ← integral_const_mul,
    ← integral_sub h₁ h₂,
    ← lpNorm_norm ht.aestronglyMeasurable (4/3)]
  refine integral_bound f ht.norm (by norm_num) ?_
  refine Eventually.of_forall fun y ↦ ?_
  simp only [Pi.sub_apply, ← sub_mul, norm_mul, one_mul, id_eq, b, le_refl]

end GeometricAnalysis.DiskTools.Neumann
end
