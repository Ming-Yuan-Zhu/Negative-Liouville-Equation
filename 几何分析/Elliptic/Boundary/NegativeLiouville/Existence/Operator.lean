module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import «几何分析».DiskAnalysis.Green

set_option doc.verso true

/-!
# 负曲率标量方程的 Neumann 不动点形式

记 $`C=C(X,\mathbb R)`，$`P:C\to\mathbb R` 为圆周均值，
$`J:\mathbb R\to C` 为常值嵌入，$`M` 为总源项除以 $`2\pi`，
$`T_C` 为归一化的 Neumann 积分算子，$`\gamma(\theta)=e^{i\theta}`，
$`I=(-\pi,\pi]`。边界数据 $`h` 取闭盘上的任意连续延拓。
-/

public noncomputable section

open MeasureTheory Filter Metric Set Real
open GeometricAnalysis.DiskTools GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **连续源项的限制算子**　对满足圆盘核源测度条件的有限测度
$`\mu` 与映射 $`Z:A\to X`，取 $`C\to L^4(\mu)` 的拉回 $`f\mapsto f\circ Z`。 -/
@[expose] def diskSourceLp {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {Z : A → ℂ} {M : ℝ} (S : Source μ Z M) : DiskFunction →L[ℝ] Lp ℝ 4 μ :=
  S.pullbackLp ∘L ContinuousMap.toLp 4 (μ.map (diskValue ∘ Z)) ℝ

/-- **限制算子的代表元**　对满足圆盘核源测度条件的有限测度
$`\mu`、映射 $`Z:A\to X` 及每个 $`f\in C`，拉回在 $`\mu` 几乎处处等于
$`f(Z(a))`。 -/
theorem diskSourceLp_apply {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {Z : A → ℂ} {M : ℝ} (S : Source μ Z M) (f : DiskFunction) :
    diskSourceLp S f =ᵐ[μ] fun a ↦ diskExtension f (Z a) := by
  have hm := measurable_diskValue.comp S.measurable
  refine (Lp.coeFn_compMeasurePreserving _ (show MeasurePreserving (diskValue ∘ Z)
    μ (μ.map (diskValue ∘ Z)) from ⟨hm,rfl⟩)).trans ?_
  exact ae_of_ae_map hm.aemeasurable (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) _ f)

/-- **连续体源**　$`f(K,w)=-2|K|e^w`。 -/
@[expose] def curvatureAreaSource : C(DiskFunction × DiskFunction, DiskFunction) :=
  (⟨fun p ↦ -2 * |p.1.1 p.2| * exp (p.1.2 p.2), by fun_prop⟩ :
    C((DiskFunction × DiskFunction) × DiskPoint, ℝ)).curry

/-- **连续边界源**　$`g(h,w)=2(he^{w/2}-1)`。 -/
@[expose] def curvatureLineSource : C(DiskFunction × DiskFunction, DiskFunction) :=
  (⟨fun p ↦ 2 * (p.1.1 p.2 * exp (p.1.2 p.2 / 2) - 1), by fun_prop⟩ :
    C((DiskFunction × DiskFunction) × DiskPoint, ℝ)).curry

/-- **负曲率方程的源项**　$`N(K,h,w)=(f(K,w),g(h,w)\circ\gamma)\in
L^4(D)\times L^4(I)`。 -/
@[expose] def curvatureSource (K h w : DiskFunction) : Data :=
  (diskSourceLp area_source (curvatureAreaSource (K,w)),
    diskSourceLp arc_source (curvatureLineSource (h,w)))

/-- **源项的几乎处处表达式**　任给 $`K,h,w\in C`，有
$`N_1=-2|K|e^w` 于 $`D` 几乎处处，$`N_2=2(he^{w/2}-1)\circ\gamma`
于 $`I` 几乎处处。 -/
theorem curvatureSource_apply (K h w : DiskFunction) :
    ((curvatureSource K h w).1 =ᵐ[area] fun z ↦
      -2 * density (diskExtension K) (diskExtension w) z) ∧
    ((curvatureSource K h w).2 =ᵐ[arc] fun θ ↦
      2 * (lineDensity (diskExtension h) (diskExtension w) (circleMap 0 1 θ) - 1)) := by
  refine ⟨(diskSourceLp_apply area_source (curvatureAreaSource (K,w))).trans ?_,
    diskSourceLp_apply arc_source (curvatureLineSource (h,w))⟩
  exact Eventually.of_forall fun z ↦ mul_assoc (-2) |K (diskValue z)| (exp (w (diskValue z)))

/-- **负曲率方程的不动点算子**　$`\mathcal T(K,h,w)=J(Pw+MN)+T_CN`。 -/
@[expose] def curvatureOperator (K h w : DiskFunction) : DiskFunction :=
  constantDisk (boundaryMean w + totalSource (curvatureSource K h w)) + TC (curvatureSource K h w)

/-- **不动点的相容性和积分表示**　任给 $`K,h,w\in C`，
$`\mathcal T(K,h,w)=w\iff MN=0\ \land\ w=J(Pw)+T_CN`。 -/
theorem curvatureOperator_fixed_iff (K h w : DiskFunction) :
    curvatureOperator K h w = w ↔ totalSource (curvatureSource K h w) = 0 ∧
      w = constantDisk (boundaryMean w) + TC (curvatureSource K h w) := by
  unfold curvatureOperator
  constructor
  · intro he
    have hb := congrArg boundaryMean he
    rw [map_add,boundaryMean_constant,boundaryMean_TC,add_zero,add_eq_left] at hb
    rw [hb,add_zero] at he
    exact ⟨hb,he.symm⟩
  rintro ⟨hb,he⟩
  rw [hb,add_zero]
  exact he.symm

/-- **不动点满足转置弱式**　若 $`K,h,w\in C` 且 $`\mathcal T(K,h,w)=w`，则
对任意 $`\varphi\in C^2(\mathbb C;\mathbb R)`，
$`\int_D(-2|K|e^w\varphi+w\Delta\varphi)+
\int_Y(2(he^{w/2}-1)\varphi-w\partial_\nu\varphi)=0`。 -/
theorem curvatureOperator_transposition {K h w : DiskFunction}
    (he : curvatureOperator K h w = w) :
    DiskTransposition (diskExtension w) (fun z ↦ -2 * density (diskExtension K) (diskExtension w) z)
      (fun z ↦ 2 * (lineDensity (diskExtension h) (diskExtension w) z - 1)) := by
  obtain ⟨hb,hw⟩ := (curvatureOperator_fixed_iff K h w).mp he
  obtain ⟨hf,hg⟩ := curvatureSource_apply K h w
  exact TC_transposition hb hw hf hg

/-- **总源项等价于质量平衡**　每个 $`K,h,w\in C` 都有
$`MN=0\iff \int_Y he^{w/2}\,ds-\int_D |K|e^w\,dA=2\pi`。 -/
theorem curvatureSource_total_iff (K h w : DiskFunction) :
    totalSource (curvatureSource K h w) = 0 ↔
      (∫ x, lineDensity (diskExtension h) (diskExtension w) x ∂ds) -
        (∫ x, density (diskExtension K) (diskExtension w) x ∂area) = 2 * π := by
  obtain ⟨hf,hg⟩ := curvatureSource_apply K h w
  have hi := int_ds (f := lineDensity (diskExtension h) (diskExtension w))
    (((continuousOn_diskExtension h).mono sphere_subset_closedBall).mul
      (((continuousOn_diskExtension w).mono sphere_subset_closedBall).div_const 2).rexp)
  have hh : (∫ x, lineDensity (diskExtension h) (diskExtension w) x - 1 ∂ds) =
      ∫ θ, lineDensity (diskExtension h) (diskExtension w) (circleMap 0 1 θ) - 1 ∂arc :=
    integral_map (continuous_circleMap 0 1).aemeasurable
      (hi.sub (integrable_const 1)).aestronglyMeasurable
  rw [totalSource_zero_iff,integral_congr_ae hf,integral_congr_ae hg,integral_const_mul,
    integral_const_mul,← hh,integral_sub hi (integrable_const _),integral_const,
    smul_eq_mul,mul_one,ds_length]
  constructor <;> intro he <;> linarith

/-- **不动点满足质量平衡**　若 $`K,h,w\in C` 且 $`\mathcal T(K,h,w)=w`，则
$`\int_Y he^{w/2}\,ds-\int_D |K|e^w\,dA=2\pi`。 -/
theorem curvatureOperator_balance {K h w : DiskFunction}
    (he : curvatureOperator K h w = w) :
    (∫ x, lineDensity (diskExtension h) (diskExtension w) x ∂ds) -
      (∫ x, density (diskExtension K) (diskExtension w) x ∂area) = 2 * π :=
  (curvatureSource_total_iff K h w).mp ((curvatureOperator_fixed_iff K h w).mp he).1

/-- **源项的联合连续性**　$`(K,h,w)\mapsto N(K,h,w)` 是从 $`C^3` 到
$`L^4(D)\times L^4(I)` 的连续映射。 -/
theorem continuous_curvatureSource :
    Continuous (fun p : DiskFunction × DiskFunction × DiskFunction ↦
      curvatureSource p.1 p.2.1 p.2.2) := by
  unfold curvatureSource
  fun_prop

/-- **负曲率不动点算子的联合连续性**　$`(K,h,w)\mapsto\mathcal T(K,h,w)`
是从 $`C^3` 到 $`C` 的连续映射。 -/
theorem continuous_curvatureOperator :
    Continuous (fun p : DiskFunction × DiskFunction × DiskFunction ↦
      curvatureOperator p.1 p.2.1 p.2.2) :=
  (constantDisk.continuous.comp ((boundaryMean.continuous.comp continuous_snd.snd).add
    (totalSource.continuous.comp continuous_curvatureSource))).add
    (TC.continuous.comp continuous_curvatureSource)

/-- **解函数只需上界时的源项界**　对任意 $`R,L\in\mathbb R` 存在 $`B`，若
$`K,h,w\in C`，$`\|K\|,\|h\|\le R` 且 $`w\le L`，则 $`\|N(K,h,w)\|\le B`。 -/
theorem curvatureSource_bounded_of_upper (R L : ℝ) :
    ∃ B : ℝ, ∀ K h w : DiskFunction, ‖K‖ ≤ R → ‖h‖ ≤ R → (∀ x : DiskPoint, w x ≤ L) →
      ‖curvatureSource K h w‖ ≤ B := by
  refine ⟨max (‖diskSourceLp area_source‖ * (2 * R * exp L))
    (‖diskSourceLp arc_source‖ * (2 * (R * exp (L/2) + 1))),?_⟩
  intro K h w hK hh hw'
  have hr := (norm_nonneg _).trans hK
  have ha : ‖curvatureAreaSource (K,w)‖ ≤ 2 * R * exp L := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro x
    change ‖-2 * |K x| * exp (w x)‖ ≤ _
    rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((K.norm_coe_le_norm x).trans hK) (by norm_num))
      (exp_le_exp.mpr (hw' x)) (exp_pos _).le (by positivity)
  have hb : ‖curvatureLineSource (h,w)‖ ≤ 2 * (R * exp (L/2) + 1) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
    intro x
    change ‖(2 : ℝ) * (h x * exp (w x / 2) - 1)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by norm_num)
    rw [norm_one,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact add_le_add (mul_le_mul ((h.norm_coe_le_norm x).trans hh)
      (exp_le_exp.mpr (by linarith [hw' x])) (exp_pos _).le hr) le_rfl
  rw [curvatureSource,Prod.norm_def]
  exact max_le_max ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

/-- **有界集上的源项界**　每个 $`R\in\mathbb R` 都对应某个 $`B`，使得
若 $`K,h,w\in C` 且三者范数均不超过 $`R`，则 $`\|N(K,h,w)\|\le B`。 -/
theorem curvatureSource_bounded (R : ℝ) :
    ∃ B : ℝ, ∀ K h w : DiskFunction, ‖K‖ ≤ R → ‖h‖ ≤ R → ‖w‖ ≤ R →
      ‖curvatureSource K h w‖ ≤ B := by
  obtain ⟨B,hB⟩ := curvatureSource_bounded_of_upper R R
  exact ⟨B,fun K h w hK hh hw ↦ hB K h w hK hh fun x ↦
    (le_abs_self _).trans ((w.norm_coe_le_norm x).trans hw)⟩

/-- **负曲率不动点算子把有界集映为相对紧集**　给定任意指标集 $`S`，
若每个 $`i\in S` 对应的 $`K_i,h_i,w_i\in C` 的范数均不超过 $`R`，则
$`\{\mathcal T(K_i,h_i,w_i):i\in S\}` 在 $`C` 中的闭包紧。 -/
theorem curvatureOperator_compact {ι : Type*} {S : Set ι} {K h w : ι → DiskFunction} {R : ℝ}
    (hK : ∀ i ∈ S, ‖K i‖ ≤ R) (hh : ∀ i ∈ S, ‖h i‖ ≤ R) (hw : ∀ i ∈ S, ‖w i‖ ≤ R) :
    IsCompact (closure ((fun i ↦ curvatureOperator (K i) (h i) (w i)) '' S)) := by
  obtain ⟨B,hB⟩ := curvatureSource_bounded R
  obtain ⟨A,hA,hTA⟩ := TC_compact.image_closedBall_subset_compact B
  let L := ‖boundaryMean‖ * R + ‖totalSource‖ * B
  have hC := (isCompact_closedBall (0 : ℝ) L).image constantDisk.continuous
  have hD := hC.add hA
  apply hD.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hD.isClosed
  rintro _ ⟨i,hi,rfl⟩
  let N := curvatureSource (K i) (h i) (w i)
  have hN : ‖N‖ ≤ B := hB _ _ _ (hK i hi) (hh i hi) (hw i hi)
  have hm : ‖boundaryMean (w i) + totalSource N‖ ≤ L :=
    (norm_add_le _ _).trans (add_le_add
      ((boundaryMean.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw i hi) (norm_nonneg _)))
      ((totalSource.le_opNorm _).trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _))))
  exact ⟨_,⟨_,mem_closedBall_zero_iff.mpr hm,rfl⟩,_,hTA ⟨_,mem_closedBall_zero_iff.mpr hN,rfl⟩,rfl⟩

end GeometricAnalysis.NegativeLiouville
end
