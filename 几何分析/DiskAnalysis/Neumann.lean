module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# 圆盘上的 Neumann 核、势函数、平均值与配对
-/

set_option doc.verso false

public noncomputable section

open Real
open scoped ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def kernel (x y : ℂ) : ℝ :=
  -(log ‖x - y‖ + log ‖1 - conj y * x‖) / (2 * π)

@[expose] def weight (x y : ℂ) : ℝ := (√‖x - y‖)⁻¹

theorem log_sub_le {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (h : a - b ≤ r) :
    log a - log b ≤ 2 * √r * (√b)⁻¹ := by
  have hb' := sqrt_pos.mpr hb
  have hs : √a ≤ √b + √r := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt hb.le, sq_sqrt hr, mul_nonneg hb'.le (sqrt_nonneg r)]
  have hl := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr ha) hb')
  rw [log_div (sqrt_pos.mpr ha).ne' hb'.ne', log_sqrt ha.le, log_sqrt hb.le] at hl
  have hd : √a / √b ≤ 1 + √r * (√b)⁻¹ := by
    have H := div_le_div_of_nonneg_right hs hb'.le
    rwa [add_div, div_self hb'.ne', div_eq_mul_inv √r] at H
  linarith

theorem log_diff_le {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a - b| ≤ r) :
    |log a - log b| ≤ 2 * √r * ((√a)⁻¹ + (√b)⁻¹) := by
  have hr := (abs_nonneg _).trans h
  obtain ⟨hab, hba⟩ := abs_sub_le_iff.mp h
  rw [mul_add]
  exact abs_sub_le_iff.mpr
    ⟨(log_sub_le ha hb hr hab).trans (le_add_of_nonneg_left (by positivity)),
     (log_sub_le hb ha hr hba).trans (le_add_of_nonneg_right (by positivity))⟩

theorem image_ge {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ ‖1 - conj y * x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg,
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  exact mul_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg y])

theorem kernel_boundary {x y : ℂ} (hy : ‖y‖ = 1) :
    kernel x y = -log ‖x - y‖ / π := by
  have h := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub x y
  rw [hy, one_pow, sub_self, mul_zero, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
  rw [kernel, h]
  ring

theorem kernel_diff_le {x z y : ℂ} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) (hzy : z ≠ y) :
    |kernel x y - kernel z y| ≤ 2 / π * √‖x - z‖ * (weight x y + weight z y) := by
  have ax := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have az := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have ix := image_ge hx hy
  have iz := image_ge hz hy
  have hd := log_diff_le ax az (r := ‖x - z‖) (by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-y) (z-y))
  have hi := log_diff_le (ax.trans_le ix) (az.trans_le iz) (r := ‖x - z‖) (by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul, Complex.norm_conj, norm_sub_rev z]
    exact mul_le_of_le_one_left (norm_nonneg _) hy)
  have hw := add_le_add
    (one_div_le_one_div_of_le (sqrt_pos.mpr ax) (sqrt_le_sqrt ix))
    (one_div_le_one_div_of_le (sqrt_pos.mpr az) (sqrt_le_sqrt iz))
  simp only [one_div] at hw
  have hi' := hi.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [kernel, kernel, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [neg_sub_neg, add_sub_add_comm, ← neg_sub (log ‖x-y‖), ← neg_sub (log ‖1 - conj y*x‖)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg]
  refine (add_le_add hd hi').trans ?_
  unfold weight
  field_simp
  exact le_of_eq (by ring)

theorem log_abs_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2) : |log a| ≤ 2 * (√a)⁻¹ := by
  have hs : √a ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hu : 1 ≤ 2 * (√a)⁻¹ := by
    rwa [← div_eq_mul_inv, le_div_iff₀ (sqrt_pos.mpr ha), one_mul]
  have hl := log_sub_le (a := 1) (r := 1) one_pos ha zero_le_one (by linarith)
  rw [log_one, sqrt_one, mul_one] at hl
  exact abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos ha]⟩

theorem kernel_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    |kernel x y| ≤ 2 / π * weight x y := by
  have ax := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ix := image_ge hx hy
  have hd := log_abs_le ax ((norm_sub_le _ _).trans (by linarith))
  have hi := log_abs_le (ax.trans_le ix) ((norm_sub_le _ _).trans (by
    rw [norm_one, norm_mul, Complex.norm_conj]
    linarith [mul_le_of_le_one_left (norm_nonneg x) hy]))
  have hw := one_div_le_one_div_of_le (sqrt_pos.mpr ax) (sqrt_le_sqrt ix)
  simp only [one_div] at hw
  rw [kernel, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (div_le_iff₀ (by positivity)).mpr ((abs_add_le _ _).trans ?_)
  refine (add_le_add hd (hi.trans (mul_le_mul_of_nonneg_left hw (by norm_num)))).trans ?_
  unfold weight
  field_simp
  exact le_of_eq (by ring)

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

scoped instance factOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev DiskPoint := ↥(closedBall (0 : ℂ) 1)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℂ} {M : ℝ}

structure Source (μ : Measure α) (Y : α → ℂ) (M : ℝ) : Prop where
  measurable : Measurable Y
  support : ∀ᵐ a ∂μ, ‖Y a‖ ≤ 1
  no_atom : ∀ x : DiskPoint, ∀ᵐ a ∂μ, (x : ℂ) ≠ Y a
  nonneg : 0 ≤ M
  mem : ∀ x : DiskPoint, MemLp (weight x ∘ Y) (4/3) μ
  bound : ∀ x : DiskPoint, lpNorm (weight x ∘ Y) (4/3) μ ≤ M

theorem conjugate : ENNReal.HolderConjugate (4/3) 4 := by
  have h : Real.HolderConjugate (4/3) 4 := Real.holderConjugate_iff.mpr (by norm_num)
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3), ENNReal.ofReal_ofNat]
    using h.ennrealOfReal

attribute [local instance] conjugate

theorem integral_bound (f : Lp ℝ 4 μ) {w F : α → ℝ} (hw : MemLp w (4 / 3) μ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ᵐ a ∂μ, ‖F a‖ ≤ A * w a * ‖f a‖) :
    ‖∫ a, F a ∂μ‖ ≤ A * lpNorm w (4/3) μ * ‖f‖ := by
  have hf := Lp.memLp f
  have hmul := hw.integrable_mul hf
  have hp := eLpNorm_smul_le_mul_eLpNorm (p := 4/3) (q := 4) (r := 1)
    hw.aestronglyMeasurable hf.aestronglyMeasurable
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne) hp
  rw [ENNReal.toReal_mul] at ht
  change lpNorm (w * (f : α → ℝ)) 1 μ ≤ lpNorm w (4/3) μ * ‖f‖ at ht
  rw [lpNorm_one_eq_integral_norm hmul.aestronglyMeasurable] at ht
  refine (norm_integral_le_of_norm_le (hmul.norm.const_mul A) ?_).trans ?_
  · filter_upwards [h] with a ha
    rw [Pi.mul_apply, norm_mul, ← mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_norm_self _) hA) (norm_nonneg _))
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hA

theorem Source.integrable (S : Source μ Y M) (f : Lp ℝ 4 μ) (x : DiskPoint) :
    Integrable (fun a => kernel x (Y a) * f a) μ := by
  have hk : MemLp (fun a => kernel x (Y a)) (4/3) μ := by
    refine ((S.mem x).const_mul (2 / π)).of_le ?_ ?_
    · have hY := S.measurable
      have hc := Complex.continuous_conj.measurable.comp hY
      unfold kernel
      exact (((Real.measurable_log.comp ((measurable_const.sub hY).norm)).add
        (Real.measurable_log.comp
          ((measurable_const.sub (hc.mul measurable_const)).norm))).neg.div_const
        _).aestronglyMeasurable
    · filter_upwards [S.support, S.no_atom x] with a ha hne
      exact (kernel_le (mem_closedBall_zero_iff.mp x.property) ha hne).trans (le_norm_self _)
  exact hk.integrable_mul (Lp.memLp f)

@[expose] def potential (Y : α → ℂ) (f : Lp ℝ 4 μ) (x : DiskPoint) : ℝ :=
  ∫ a, kernel x (Y a) * f a ∂μ

theorem Source.potential_le (S : Source μ Y M) (f : Lp ℝ 4 μ) (x : DiskPoint) :
    ‖potential Y f x‖ ≤ 2 / π * M * ‖f‖ := by
  refine (integral_bound (F := fun a => kernel x (Y a) * f a) f (S.mem x)
    (A := 2 / π) (by positivity) ?_).trans ?_
  · filter_upwards [S.support, S.no_atom x] with a ha hne
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (kernel_le (mem_closedBall_zero_iff.mp x.property) ha hne) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (S.bound x) (by positivity)) (norm_nonneg _)

theorem Source.potential_diff_le (S : Source μ Y M) (f : Lp ℝ 4 μ) (x z : DiskPoint) :
    dist (potential Y f x) (potential Y f z) ≤
      (2 / π * √(dist x z)) * (M + M) * ‖f‖ := by
  rw [dist_eq_norm, potential, potential, ← integral_sub (S.integrable f x) (S.integrable f z)]
  refine (integral_bound f ((S.mem x).add (S.mem z)) (A := 2 / π * √(dist x z))
    (by positivity) ?_).trans ?_
  · filter_upwards [S.support, S.no_atom x, S.no_atom z] with a ha hx hz
    rw [← sub_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Subtype.dist_eq, dist_eq_norm]
    exact kernel_diff_le (mem_closedBall_zero_iff.mp x.property)
      (mem_closedBall_zero_iff.mp z.property) ha hx hz
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (lpNorm_add_le (S.mem x) (ENNReal.HolderConjugate.one_le _ 4)).trans
      (add_le_add (S.bound x) (S.bound z))

theorem Source.continuous (S : Source μ Y M) (f : Lp ℝ 4 μ) : Continuous (potential Y f) := by
  let b (r : ℝ) := 2 / π * √r * (M + M) * ‖f‖
  have hb : Continuous b := by unfold b; fun_prop
  have hzero : Tendsto b (𝓝 0) (𝓝 0) := by simpa [b] using hb.tendsto 0
  exact (Metric.equicontinuous_of_continuity_modulus b hzero
    (fun _ : Unit => potential Y f) (fun x z _ => S.potential_diff_le f x z)).continuous ()

@[expose] def Source.operator (S : Source μ Y M) : Lp ℝ 4 μ →L[ℝ] (DiskPoint →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact ⟨potential Y f, S.continuous f⟩
      map_add' := by
        intro f g
        ext x
        change potential Y (f + g) x = potential Y f x + potential Y g x
        rw [potential, potential, potential, ← integral_add (S.integrable f x) (S.integrable g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with a ha
        rw [ha, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        ext x
        change potential Y (c • f) x = c * potential Y f x
        rw [potential, potential, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with a ha
        rw [ha, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (2 / π * M) (fun f => by
      have hm := S.nonneg
      exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (S.potential_le f))

theorem Source.operator_apply (S : Source μ Y M) (f : Lp ℝ 4 μ) (x : DiskPoint) :
    S.operator f x = ∫ a, kernel x (Y a) * f a ∂μ := rfl

theorem Source.compact (S : Source μ Y M) : IsCompactOperator S.operator := by
  have hm := S.nonneg
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, ?_⟩
  refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0:ℝ) (2 / π * M))
    _ ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    exact mem_closedBall_zero_iff.mpr ((S.potential_le f x).trans
      (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hf)))
  · let b (r : ℝ) := 2 / π * √r * (M + M)
    have hb : Continuous b := by unfold b; fun_prop
    refine Metric.equicontinuous_of_continuity_modulus b ?_ _ ?_
    · simpa [b] using hb.tendsto 0
    · rintro x z ⟨_, f, hf, rfl⟩
      exact (S.potential_diff_le f x z).trans
        (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hf))

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def area : Measure ℂ := volume.restrict (ball 0 1)
@[expose] def arc : Measure ℝ := volume.restrict (Ioc (-π) π)

theorem source_of_moment {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → ℂ}
    {A : ℝ} (hm : Measurable Y) (hs : ∀ᵐ a ∂μ, ‖Y a‖ ≤ 1)
    (hn : ∀ x : DiskPoint, ∀ᵐ a ∂μ, (x : ℂ) ≠ Y a)
    (h : ∀ x : DiskPoint, Integrable (fun a => ‖(x : ℂ) - Y a‖ ^ (-(2/3) : ℝ)) μ ∧
      (∫ a, ‖(x : ℂ) - Y a‖ ^ (-(2/3) : ℝ) ∂μ) ≤ A) :
    Source μ Y (A ^ (3/4 : ℝ)) := by
  have he : ∀ x : DiskPoint,
      (fun a => ‖(weight x ∘ Y) a‖ ^ ((4/3 : ℝ≥0∞).toReal)) =
      fun a => ‖(x : ℂ) - Y a‖ ^ (-(2/3) : ℝ) := by
    intro x
    funext a
    rw [Function.comp_apply, weight, Real.norm_of_nonneg (by positivity),
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
      sqrt_eq_rpow, ← rpow_neg (norm_nonneg _), ← rpow_mul (norm_nonneg _)]
    norm_num
  have hw (x : DiskPoint) : AEStronglyMeasurable (weight x ∘ Y) μ :=
    ((continuous_sqrt.measurable.comp ((measurable_const.sub hm).norm)).inv).aestronglyMeasurable
  have hpos (x : DiskPoint) :
      0 ≤ ∫ a, ‖(x : ℂ) - Y a‖ ^ (-(2/3) : ℝ) ∂μ :=
    integral_nonneg fun _ => by positivity
  let o : DiskPoint := ⟨0, mem_closedBall_self zero_le_one⟩
  refine ⟨hm, hs, hn, Real.rpow_nonneg ((hpos o).trans (h o).2) _, ?_, ?_⟩
  · intro x
    rw [← integrable_norm_rpow_iff (hw x) (by norm_num) (by finiteness), he]
    exact (h x).1
  · intro x
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) (hw x), he x,
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, inv_div]
    exact Real.rpow_le_rpow (hpos x) (h x).2 (by norm_num)

@[expose] def areaBound : ℝ :=
  (2 * volume.real (ball (0 : ℂ) 1) * (2 ^ (4/3 : ℝ) / (4/3))) ^ (3/4 : ℝ)

theorem area_source : Source area id areaBound := by
  unfold areaBound area
  refine source_of_moment measurable_id ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (mem_ball_zero_iff.mp hy).le
  · intro x
    exact ((volume.restrict (ball 0 1)).ae_ne (x : ℂ)).mono (fun _ h => h.symm)
  · intro x
    have hs : -(Module.finrank ℝ ℂ : ℝ) < -(2/3:ℝ) := by
      norm_num [Complex.finrank_real_complex]
    have hsub : ball (0:ℂ) 1 ⊆ ball (x : ℂ) 2 := by
      intro y hy
      rw [mem_ball, dist_eq_norm]
      exact (norm_sub_le _ _).trans_lt (by
        linarith [mem_ball_zero_iff.mp hy, mem_closedBall_zero_iff.mp x.property])
    have hi := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs (x : ℂ) (R := 2)
    refine ⟨hi.mono_set hsub, (setIntegral_mono_set hi
      (Eventually.of_forall fun y => rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun _ => @hsub _)).trans ?_⟩
    rw [TauCeti.integral_norm_sub_rpow_ball hs (by norm_num)]
    norm_num [Complex.finrank_real_complex]

@[expose] def arcMoment : ℝ :=
  (π⁻¹) ^ (-(2/3) : ℝ) *
    (volume.real (ball (0 : ℝ) 1) * ((2 * π) ^ (1/3 : ℝ) / (1/3)))

theorem arc_distance {θ : ℝ} {x : ℂ} (hθ : |θ - x.arg| ≤ π) :
    π⁻¹ * ‖x.arg - θ‖ ≤ ‖x - circleMap 0 1 θ‖ := by
  rw [norm_sub_rev x, Real.norm_eq_abs, abs_sub_comm]
  have hs := Real.mul_abs_le_abs_sin (x := (θ - x.arg)/2)
    (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have h := mul_abs_sin_le_norm_circleMap_zero_sub 1 θ x
  rw [one_mul] at h
  exact (show π⁻¹ * |θ - x.arg| = 2 / π * (|θ - x.arg| / 2) by ring).le.trans (hs.trans h)

theorem arc_moment (x : ℂ) :
    Integrable (fun θ => ‖x - circleMap 0 1 θ‖ ^ (-(2/3) : ℝ)) arc ∧
    (∫ θ, ‖x - circleMap 0 1 θ‖ ^ (-(2/3) : ℝ) ∂arc) ≤ arcMoment := by
  let b := x.arg - π
  let J := Ioc b (b + 2 * π)
  let K := ball x.arg (2 * π)
  let q : ℝ := -(2/3)
  let F (θ : ℝ) := ‖x - circleMap 0 1 θ‖ ^ q
  let B (θ : ℝ) := (π⁻¹) ^ q * ‖x.arg - θ‖ ^ q
  have hp : Function.Periodic F (2 * π) := fun θ => by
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
  have hs : -(Module.finrank ℝ ℝ : ℝ) < q := by norm_num [q]
  have hb : IntegrableOn B K :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs x.arg (R := 2 * π)).const_mul _
  have hB (θ : ℝ) : 0 ≤ B θ := by unfold B; positivity
  have hF (θ : ℝ) : 0 ≤ F θ := by unfold F; positivity
  have hd : ∀ᵐ θ ∂volume.restrict J, F θ ≤ B θ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc),
      (volume.restrict J).ae_ne x.arg] with θ hθ hne
    have hpos : 0 < ‖x.arg - θ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have h := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr pi_pos) hpos)
      (arc_distance (hj θ hθ)) (show q ≤ 0 by unfold q; norm_num)
    rwa [Real.mul_rpow (by positivity) hpos.le] at h
  have hi : IntegrableOn F J := by
    have hmeas : Measurable F := by
      exact (measurable_const.sub (continuous_circleMap 0 1).measurable).norm.pow_const _
    exact (hb.mono_set hsub).mono' hmeas.aestronglyMeasurable
      (hd.mono fun θ h => by rw [Real.norm_of_nonneg (hF θ)]; exact h)
  have hj' : b ≤ b + 2 * π := by linarith [pi_pos]
  have hu : -π ≤ π := by linarith [pi_pos]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hj').mpr hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    (hp.intervalIntegrable (by positivity) hint _ _), ?_⟩
  change (∫ θ in Ioc (-π) π, F θ) ≤ arcMoment
  have hshift := hp.intervalIntegral_add_eq (-π) b
  rw [show -π + 2 * π = π by ring, intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_of_le hj'] at hshift
  rw [hshift]
  refine (integral_mono_ae hi (hb.mono_set hsub) hd).trans
    ((setIntegral_mono_set hb (Eventually.of_forall hB)
      (Eventually.of_forall fun _ => @hsub _)).trans ?_)
  unfold B K arcMoment
  rw [integral_const_mul, TauCeti.integral_norm_sub_rpow_ball hs (by positivity)]
  norm_num [q]

theorem arc_source : Source arc (circleMap 0 1) (arcMoment ^ (3/4 : ℝ)) := by
  refine source_of_moment (continuous_circleMap 0 1).measurable ?_ ?_ (fun x => arc_moment x)
  · exact Eventually.of_forall fun θ => by simp [norm_circleMap_zero]
  · intro x
    have h := (countable_singleton (x : ℂ)).preimage_circleMap 0 (one_ne_zero : (1:ℝ) ≠ 0)
    unfold arc
    exact (h.ae_notMem _).mono fun θ hθ heq => hθ heq.symm

abbrev Data := Lp ℝ 4 area × Lp ℝ 4 arc

@[expose] def T : Data →L[ℝ] (DiskPoint →ᵇ ℝ) :=
  area_source.operator.comp (ContinuousLinearMap.fst ℝ _ _) +
  arc_source.operator.comp (ContinuousLinearMap.snd ℝ _ _)

theorem T_apply (u : Data) (x : DiskPoint) :
    T u x = (∫ y, kernel x y * u.1 y ∂area) +
      ∫ θ, kernel x (circleMap 0 1 θ) * u.2 θ ∂arc := rfl

theorem T_compact : IsCompactOperator T :=
  (area_source.compact.comp_clm (ContinuousLinearMap.fst ℝ _ _)).add
    (arc_source.compact.comp_clm (ContinuousLinearMap.snd ℝ _ _))

@[expose] def sourceSize (u : Data) : ℝ :=
  areaBound * ‖u.1‖ + arcMoment ^ (3/4 : ℝ) * ‖u.2‖

theorem T_norm_le (u : Data) : ‖T u‖ ≤ 2 / π * sourceSize u := by
  have hA := area_source.nonneg
  have hB := arc_source.nonneg
  unfold sourceSize
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro x
  refine (norm_add_le (potential id u.1 x) (potential (circleMap 0 1) u.2 x)).trans ?_
  refine (add_le_add (area_source.potential_le u.1 x)
    (arc_source.potential_le u.2 x)).trans ?_
  exact le_of_eq (by ring)

theorem T_holder (u : Data) (x z : DiskPoint) :
    dist (T u x) (T u z) ≤ 4 / π * sourceSize u * √(dist x z) := by
  refine (dist_add_add_le (potential id u.1 x) (potential (circleMap 0 1) u.2 x)
    (potential id u.1 z) (potential (circleMap 0 1) u.2 z)).trans ?_
  refine (add_le_add (area_source.potential_diff_le u.1 x z)
    (arc_source.potential_diff_le u.2 x z)).trans ?_
  unfold sourceSize
  exact le_of_eq (by ring)

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso true

public noncomputable section

open MeasureTheory Real Set Filter Metric
open scoped ENNReal

namespace GeometricAnalysis.DiskTools.Neumann

scoped instance areaFinite : IsFiniteMeasure area :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

scoped instance arcFinite : IsFiniteMeasure arc :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

abbrev DiskFunction := C(DiskPoint, ℝ)

open scoped Classical in
@[expose] def diskValue (z : ℂ) : DiskPoint :=
  ⟨if z ∈ closedBall (0 : ℂ) 1 then z else 0, by split <;> simp_all⟩

/-- 闭盘截取映射的可测性。映射 $`z\mapsto z\mathbf1_K(z)` 从复平面到 $`K` 可测。 -/
theorem measurable_diskValue : Measurable diskValue := by
  classical
  exact (Measurable.ite measurableSet_closedBall measurable_id measurable_const).subtype_mk

/-- 闭盘截取映射在盘上的值。对 $`z\in\mathbb C`，若 $`|z|\le1`，则 $`z\mathbf1_K(z)=z`。 -/
theorem diskValue_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : (diskValue z : ℂ) = z := by
  simp [diskValue, hz]

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {Y : A → ℂ} {M : ℝ}

namespace Source
variable (S : Source μ Y M)

variable [IsFiniteMeasure μ]

@[expose] def pullbackLp : Lp ℝ 4 (μ.map (diskValue ∘ Y)) →L[ℝ] Lp ℝ 4 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (diskValue ∘ Y)
    ⟨measurable_diskValue.comp S.measurable, rfl⟩).toContinuousLinearMap

end Source
end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def boundaryPoint (θ : ℝ) : DiskPoint :=
  ⟨circleMap 0 1 θ, mem_closedBall_zero_iff.mpr (by simp [norm_circleMap_zero])⟩

theorem kernel_symm (x y : ℂ) : kernel x y = kernel y x := by
  have hi : ‖1 - conj y * x‖ = ‖1 - conj x * y‖ := by
    rw [← Complex.norm_conj (1 - conj y * x)]
    simp [mul_comm]
  rw [kernel, kernel, hi, norm_sub_rev x]

theorem kernel_mean_interior {x : ℂ} (hx : ‖x‖ < 1) :
    (∫ θ, kernel x (circleMap 0 1 θ) ∂arc) = 0 := by
  let g (z : ℂ) := log ‖1 - conj x * z‖
  have hg : InnerProductSpace.HarmonicOnNhd g (closedBall 0 |(1:ℝ)|) := by
    intro z hz
    apply AnalyticAt.harmonicAt_log_norm (f := fun w => 1 - conj x * w) (by fun_prop)
    rw [abs_one] at hz
    have hlt : ‖conj x * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt hx
    exact sub_ne_zero.mpr (fun h => by rw [← h, norm_one] at hlt; exact lt_irrefl _ hlt)
  have h := hg.circleAverage_eq
  have hzero : g 0 = 0 := by simp [g]
  rw [circleAverage_def, hzero, smul_eq_mul] at h
  have hper : Function.Periodic (fun θ => g (circleMap 0 1 θ)) (2 * π) :=
    fun θ => congrArg g (periodic_circleMap 0 1 θ)
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)] at hshift
  have hmean : (∫ θ, g (circleMap 0 1 θ) ∂arc) = 0 :=
    hshift.trans ((mul_eq_zero.mp h).resolve_left (by positivity))
  have he : ∀ θ : ℝ, kernel x (circleMap 0 1 θ) = -g (circleMap 0 1 θ) / π := by
    intro θ
    have hn : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    have hi := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (circleMap 0 1 θ) x
    rw [hn, one_pow, sub_self, zero_mul, sub_eq_zero,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hi
    rw [kernel_boundary hn, norm_sub_rev x, ← hi]
  simp_rw [he]
  rw [integral_div, integral_neg, hmean, neg_zero, zero_div]

theorem kernel_mean {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (∫ θ, kernel (circleMap 0 1 θ) x ∂arc) = 0 := by
  let v := (memLp_const (μ := arc) (p := 4) (1:ℝ)).toLp _
  have he (z : DiskPoint) : potential (circleMap 0 1) v z =
      ∫ θ, kernel z (circleMap 0 1 θ) ∂arc := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (μ := arc) (p := 4) (1:ℝ)).coeFn_toLp] with θ hθ
    change kernel z (circleMap 0 1 θ) * v θ = _
    rw [show v θ = 1 from hθ, mul_one]
  let Z := {z : DiskPoint | potential (circleMap 0 1) v z = 0}
  have hc : IsClosed Z := isClosed_eq (arc_source.continuous v) continuous_const
  have hf : ball (0 : ℂ) 1 ⊆ Subtype.val '' Z := by
    intro y hy
    have h := mem_ball_zero_iff.mp hy
    let z : DiskPoint := ⟨y, mem_closedBall_zero_iff.mpr h.le⟩
    exact ⟨z, (he z).trans (kernel_mean_interior h), rfl⟩
  let z : DiskPoint := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
  have hZ : z ∈ closure Z := closure_subtype.mpr
    (closure_mono hf (by rw [closure_ball _ one_ne_zero]; exact z.property))
  simp_rw [fun θ => kernel_symm (circleMap 0 1 θ) x]
  exact (he z).symm.trans (hc.closure_subset hZ)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {Y : α → ℂ} {M : ℝ}

theorem Source.boundary_integrable (S : Source μ Y M) (f : Lp ℝ 4 μ) :
    Integrable (fun p : ℝ × α => kernel (circleMap 0 1 p.1) (Y p.2) * f p.2)
      (arc.prod μ) := by
  let F (p : ℝ × α) := kernel (circleMap 0 1 p.1) (Y p.2) * f p.2
  have hm : Measurable F := by
    have hy : Measurable (fun p : ℝ × α => Y p.2) := S.measurable.comp measurable_snd
    have hz : Measurable (fun p : ℝ × α => circleMap 0 1 p.1) :=
      (continuous_circleMap 0 1).measurable.comp measurable_fst
    have hc := Complex.continuous_conj.measurable.comp hy
    exact ((((Real.measurable_log.comp (hz.sub hy).norm).add
      (Real.measurable_log.comp ((measurable_const.sub (hc.mul hz)).norm))).neg.div_const
      _).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun θ => S.integrable f (boundaryPoint θ), ?_⟩
  refine (integrable_const (2 / π * M * ‖f‖)).mono'
    hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  refine Eventually.of_forall fun θ => ?_
  let x := boundaryPoint θ
  refine (integral_bound (F := fun a => ‖F (θ, a)‖) f (S.mem x)
    (A := 2 / π) (by positivity) ?_).trans ?_
  · filter_upwards [S.support, S.no_atom x] with a ha hne
    rw [norm_norm]
    unfold F
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (kernel_le (mem_closedBall_zero_iff.mp x.property) ha hne) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (S.bound x) (by positivity)) (norm_nonneg _)

theorem Source.boundary_mean (S : Source μ Y M) (f : Lp ℝ 4 μ) :
    (∫ θ, S.operator f (boundaryPoint θ) ∂arc) = 0 := by
  let F (θ : ℝ) (a : α) := kernel (circleMap 0 1 θ) (Y a) * f a
  have hi : Integrable (Function.uncurry F) (arc.prod μ) := S.boundary_integrable f
  change (∫ θ, ∫ a, F θ a ∂μ ∂arc) = 0
  rw [integral_integral_swap hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [S.support] with a ha
  unfold F
  rw [integral_mul_const, kernel_mean ha, zero_mul]
  rfl

theorem T_boundary_mean (u : Data) :
    (∫ θ, T u (boundaryPoint θ) ∂arc) = 0 := by
  change (∫ θ, area_source.operator u.1 (boundaryPoint θ) +
    arc_source.operator u.2 (boundaryPoint θ) ∂arc) = 0
  have hD : Integrable (fun θ => area_source.operator u.1 (boundaryPoint θ)) arc :=
    (area_source.boundary_integrable u.1).integral_prod_left
  have hS : Integrable (fun θ => arc_source.operator u.2 (boundaryPoint θ)) arc :=
    (arc_source.boundary_integrable u.2).integral_prod_left
  rw [integral_add hD hS, area_source.boundary_mean, arc_source.boundary_mean, add_zero]

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section

open Real Filter MeasureTheory Metric Set
open scoped ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace GeometricAnalysis.DiskTools.Neumann

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Y : α → ℂ} {Z : β → ℂ} {M N : ℝ}

theorem Source.pair_integrable (S : Source μ Y M) (R : Source ν Z N)
    (f : Lp ℝ 4 μ) (g : Lp ℝ 4 ν) :
    Integrable (fun p : α × β => kernel (Y p.1) (Z p.2) * g p.2 * f p.1) (μ.prod ν) := by
  let F (p : α × β) := kernel (Y p.1) (Z p.2) * g p.2 * f p.1
  have hm : Measurable F := by
    have hy : Measurable (fun p : α × β => Y p.1) := S.measurable.comp measurable_fst
    have hz : Measurable (fun p : α × β => Z p.2) := R.measurable.comp measurable_snd
    have hc := Complex.continuous_conj.measurable.comp hz
    exact (((((Real.measurable_log.comp (hy.sub hz).norm).add
      (Real.measurable_log.comp ((measurable_const.sub (hc.mul hy)).norm))).neg.div_const
      _).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_fst))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [S.support] with a ha
    exact (R.integrable g ⟨Y a, mem_closedBall_zero_iff.mpr ha⟩).mul_const (f a)
  · have hf := (Lp.memLp f).integrable (by norm_num)
    refine (hf.norm.const_mul (2 / π * N * ‖g‖)).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [S.support] with a ha
    let x : DiskPoint := ⟨Y a, mem_closedBall_zero_iff.mpr ha⟩
    change ‖∫ b, ‖kernel (Y a) (Z b) * g b * f a‖ ∂ν‖ ≤ _
    simp_rw [norm_mul _ (f a)]
    rw [integral_mul_const, norm_mul, norm_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (integral_bound (F := fun b => ‖kernel (Y a) (Z b) * g b‖) g (R.mem x)
      (A := 2 / π) (by positivity) ?_).trans ?_
    · filter_upwards [R.support, R.no_atom x] with b hb hne
      rw [norm_norm, norm_mul]
      exact mul_le_mul_of_nonneg_right (kernel_le ha hb hne) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (R.bound x) (by positivity)) (norm_nonneg _)

@[expose] def pair (Y : α → ℂ) (f : Lp ℝ 4 μ) (v : DiskPoint →ᵇ ℝ) : ℝ :=
  ∫ a, v (diskValue (Y a)) * f a ∂μ

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem Source.pair_eq (S : Source μ Y M) (R : Source ν Z N)
    (f : Lp ℝ 4 μ) (g : Lp ℝ 4 ν) :
    (fun a => R.operator g (diskValue (Y a)) * f a) =ᵐ[μ]
      (fun a => ∫ b, kernel (Y a) (Z b) * g b * f a ∂ν) := by
  filter_upwards [S.support] with a ha
  rw [R.operator_apply, diskValue_eq ha, integral_mul_const]

theorem Source.pair_symm (S : Source μ Y M) (R : Source ν Z N)
    (f : Lp ℝ 4 μ) (g : Lp ℝ 4 ν) :
    pair Y f (R.operator g) = pair Z g (S.operator f) := by
  rw [pair, pair, integral_congr_ae (S.pair_eq R f g), integral_congr_ae (R.pair_eq S g f)]
  let F (a : α) (b : β) := kernel (Y a) (Z b) * g b * f a
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := S.pair_integrable R f g
  refine (integral_integral_swap hi).trans (integral_congr_ae ?_)
  refine Eventually.of_forall fun b => integral_congr_ae (Eventually.of_forall fun a => ?_)
  dsimp only [F]
  rw [kernel_symm, mul_right_comm]

theorem Source.pair_T (S : Source μ Y M) (f : Lp ℝ 4 μ) (u : Data) :
    pair Y f (T u) =
      pair Y f (area_source.operator u.1) + pair Y f (arc_source.operator u.2) := by
  have ha : Integrable (fun a => area_source.operator u.1 (diskValue (Y a)) * f a) μ :=
    (S.pair_integrable area_source f u.1).integral_prod_left.congr
      (S.pair_eq area_source f u.1).symm
  have hb : Integrable (fun a => arc_source.operator u.2 (diskValue (Y a)) * f a) μ :=
    (S.pair_integrable arc_source f u.2).integral_prod_left.congr
      (S.pair_eq arc_source f u.2).symm
  unfold pair
  rw [← integral_add ha hb]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact add_mul _ _ (f a)

@[expose] def pairing (u : Data) (v : DiskPoint →ᵇ ℝ) : ℝ :=
  pair id u.1 v + pair (circleMap 0 1) u.2 v

theorem T_symm (u v : Data) : pairing u (T v) = pairing v (T u) := by
  unfold pairing
  rw [area_source.pair_T, arc_source.pair_T, area_source.pair_T, arc_source.pair_T]
  rw [area_source.pair_symm area_source u.1 v.1, area_source.pair_symm arc_source u.1 v.2,
    arc_source.pair_symm area_source u.2 v.1, arc_source.pair_symm arc_source u.2 v.2]
  exact add_add_add_comm _ _ _ _

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso true

public noncomputable section

open MeasureTheory Real Set Metric ContinuousLinearMap
namespace GeometricAnalysis.DiskTools.Neumann

@[expose] def TC : Data →L[ℝ] DiskFunction :=
  (ContinuousMap.linearIsometryBoundedOfCompact
    DiskPoint ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L T

@[expose] def boundaryMean : DiskFunction →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (L1.integralCLM ∘L ContinuousMap.toLp 1 (arc.map boundaryPoint) ℝ)

@[expose] def constantDisk : ℝ →L[ℝ] DiskFunction := toSpanSingleton ℝ 1

@[expose] def totalSource : Data →L[ℝ] ℝ :=
  (2 * π)⁻¹ •
    ((setIntegralLp (μ := area) univ IsFiniteMeasure.measure_univ_lt_top ∘L
        fst ℝ (Lp ℝ 4 area) (Lp ℝ 4 arc)) +
     (setIntegralLp (μ := arc) univ IsFiniteMeasure.measure_univ_lt_top ∘L
        snd ℝ (Lp ℝ 4 area) (Lp ℝ 4 arc)))

/-- 圆周均值的积分表示。对每个 $`w\in C`，
$`Pw=(2\pi)^{-1}\int_J w(\gamma(\theta))\,d\theta`。 -/
theorem boundaryMean_apply (w : DiskFunction) :
    boundaryMean w = (2 * π)⁻¹ * ∫ θ, w (boundaryPoint θ) ∂arc := by
  have hm : Measurable boundaryPoint := (continuous_circleMap 0 1).measurable.subtype_mk
  change (2 * π)⁻¹ * L1.integralCLM (ContinuousMap.toLp 1 (arc.map boundaryPoint) ℝ w) = _
  rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae
    (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) _ w),
    integral_map hm.aemeasurable w.continuous.aestronglyMeasurable]

/-- 总源项的积分表示。对每个 $`u=(f,g)\in U`，
$`Mu=(2\pi)^{-1}(\int_D f\,dA+\int_J g\,d\theta)`。 -/
theorem totalSource_apply (u : Data) :
    totalSource u = (2 * π)⁻¹ * ((∫ y, u.1 y ∂area) + ∫ θ, u.2 θ ∂arc) := by
  change (2 * π)⁻¹ *
    (setIntegralLp (𝕜 := ℝ) univ IsFiniteMeasure.measure_univ_lt_top u.1 +
      setIntegralLp (𝕜 := ℝ) univ IsFiniteMeasure.measure_univ_lt_top u.2) = _
  rw [setIntegralLp_apply, setIntegralLp_apply, Measure.restrict_univ, Measure.restrict_univ]

/-- 常值函数的均值。对任意 $`c\in\mathbb R`，$`PJ_0(c)=c`。 -/
theorem boundaryMean_constant (c : ℝ) : boundaryMean (constantDisk c) = c := by
  rw [boundaryMean_apply]
  have h : ∀ θ : ℝ, constantDisk c (boundaryPoint θ) = c := by
    intro θ
    change c * 1 = c
    rw [mul_one]
  simp_rw [h]
  rw [arc, setIntegral_const, volume_real_Ioc_of_le (by linarith [pi_pos]), smul_eq_mul]
  field_simp
  ring

/-- 圆盘势的均值。对任意 $`u\in U`，$`PT_C(u)=0`。 -/
theorem boundaryMean_TC (u : Data) : boundaryMean (TC u) = 0 := by
  rw [boundaryMean_apply]
  change (2 * π)⁻¹ * (∫ θ, T u (boundaryPoint θ) ∂arc) = 0
  rw [T_boundary_mean, mul_zero]

/-- 闭盘连续函数空间中势算子的紧性。$`T_C:U\to C` 是紧算子。 -/
theorem TC_compact : IsCompactOperator TC :=
  T_compact.clm_comp (ContinuousMap.linearIsometryBoundedOfCompact
    DiskPoint ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

end GeometricAnalysis.DiskTools.Neumann
end

set_option doc.verso false

public noncomputable section
namespace GeometricAnalysis.DiskTools.Neumann

open Metric Set Real MeasureTheory

@[expose] def diskExtension (w : DiskFunction) (z : ℂ) : ℝ := w (diskValue z)

theorem continuousOn_diskExtension (w : DiskFunction) :
    ContinuousOn (diskExtension w) (closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine w.continuous.congr ?_
  intro x
  change w x = w (diskValue x)
  rw [show diskValue x = x from Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp x.property))]

end GeometricAnalysis.DiskTools.Neumann
end
