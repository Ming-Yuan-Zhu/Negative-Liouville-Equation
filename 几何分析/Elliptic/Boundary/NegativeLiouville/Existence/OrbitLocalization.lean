module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitClassification

set_option doc.verso true

/-!
# 保势路径不动点集在零参数处的局部化
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ} {K G H : Scalar}

/-- **指数矩对一致范数的连续性**　若 $`\mu` 为集中在闭盘的有限测度，
$`f` 在闭盘连续且 $`d>0`，则映射
$`w\mapsto\int_X f e^{w/d}\,d\mu` 在 $`C(X)` 上连续。 -/
theorem orbit_integral_continuous {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hm : ∀ᵐ z ∂μ, z ∈ X) {f : Scalar} (hf : ContinuousOn f X) {d : ℝ} (hd : 0 < d) :
    Continuous (fun w : DiskFunction ↦ ∫ z, f z * exp (diskExtension w z / d) ∂μ) := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  refine continuous_iff_continuousAt.mpr fun w ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ C * exp ((‖w‖+1)/d)) ?_ ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun v ↦ ?_
    have hi := (hf.mul ((continuousOn_diskExtension v).div_const d).rexp).integrableOn_compact
      (μ := μ) (isCompact_closedBall _ _)
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds
      (show ‖w‖ < ‖w‖+1 by linarith))] with v hv
    filter_upwards [hm] with z hz
    have hle : diskExtension v z ≤ ‖w‖+1 :=
      (le_abs_self _).trans ((v.norm_coe_le_norm (diskValue z)).trans (le_of_lt hv))
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul (hC _ hz) (exp_le_exp.mpr (div_le_div_of_nonneg_right hle hd.le))
      (exp_pos _).le ((norm_nonneg _).trans (hC _ hz))
  · exact Eventually.of_forall fun z ↦ (continuous_const.mul
      ((show Continuous (fun v : DiskFunction ↦ diskExtension v z) from
        continuous_eval_const (diskValue z)).div_const d).rexp).continuousAt

/-- **路径不动点的消参矩**　对 $`b\in\mathbb C`，记
$`R_b(t,w)=\int_D DK[V_b]e^w-(1-t)\int_D DG[V_b]e^w+
2\int_Y DH[V_b]e^{w/2}`。 -/
@[expose] def pathResidual (K G H : Scalar) (b : ℂ) (p : ℝ × DiskFunction) : ℝ :=
  (∫ z, kwDir K b z * exp (diskExtension p.2 z) ∂area) -
    (1-p.1) * (∫ z, kwDir G b z * exp (diskExtension p.2 z) ∂area) +
    2 * (∫ z, kwDir H b z * exp (diskExtension p.2 z / 2) ∂ds)

/-- **消参矩的联合连续性**　若 $`K,G,H` 在闭盘各点附近为 $`C^1`，
则对每个 $`b\in\mathbb C`，$`R_b` 在 $`\mathbb R\times C(X)` 上连续。 -/
theorem pathResidual_continuous (hK : Test K) (hG : Test G) (hH : Test H) (b : ℂ) :
    Continuous (pathResidual K G H b) := by
  have h₁ := orbit_integral_continuous area_mem (kw_deriv_cont hK b) zero_lt_one
  have h₂ := orbit_integral_continuous area_mem (kw_deriv_cont hG b) zero_lt_one
  have h₃ := orbit_integral_continuous (ds_mem.mono fun _ hz ↦ sphere_subset_closedBall hz)
    (kw_deriv_cont hH b) zero_lt_two
  simp only [div_one] at h₁ h₂
  exact ((h₁.comp continuous_snd).sub ((continuous_const.sub continuous_fst).mul
    (h₂.comp continuous_snd))).add (continuous_const.mul (h₃.comp continuous_snd))

/-- **消参矩的原解表示**　若 $`K,G` 在闭盘每点附近为 $`C^1`，$`w\in C(X)`
等于原解 $`s` 的函数，$`t\in\mathbb R,b\in\mathbb C`，则
$`R_b(t,w)=\int_D (DK[V_b]-(1-t)DG[V_b])e^{u_s}+2\int_Y DH[V_b]e^{u_s/2}`。 -/
theorem pathResidual_eq (hK : Test K) (hG : Test G) (H : Scalar) {w : DiskFunction}
    (s : Solution) (hu : EqOn s.u (diskExtension w) X) (t : ℝ) (b : ℂ) :
    pathResidual K G H b (t,w) =
      (∫ z, (kwDir K b z - (1-t)*kwDir G b z)*exp (s.u z) ∂area) +
      2*(∫ z, kwDir H b z * exp (s.u z / 2) ∂ds) := by
  have ha : Integrable (fun z ↦ kwDir K b z * exp (diskExtension w z)) area :=
    int_area ((kw_deriv_cont hK b).mul (continuousOn_diskExtension w).rexp)
  have hb : Integrable (fun z ↦ kwDir G b z * exp (diskExtension w z)) area :=
    int_area ((kw_deriv_cont hG b).mul (continuousOn_diskExtension w).rexp)
  unfold pathResidual
  simp only
  rw [← integral_const_mul (1-t), ← integral_sub ha (hb.const_mul (1-t))]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [area_mem] with z hz
    rw [hu hz]; ring
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [hu (sphere_subset_closedBall hz)]

/-- **正参数不动点在零参数的聚点**　若 $`c<a<2c`，$`K,G,H` 在闭盘每点附近为
$`C^1`，$`H` 在开盘调和，且 $`K_t\le0` 于 $`0<t\le1` 的闭盘。
若 $`(0,w)` 属于 $`\{(t,v):0<t\le1,\ T_t(v)=v\}` 的闭包，
则存在 $`|x|<1` 满足 $`M(x)=0` 且 $`w=U_x` 于闭盘。 -/
theorem initial_cluster (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hn : ∀ t ∈ Ioc (0:ℝ) 1, ∀ z ∈ X, pathK c a K G t z ≤ 0)
    {w : DiskFunction}
    (hw : ((0:ℝ),w) ∈ closure {p : ℝ × DiskFunction | p.1 ∈ Ioc (0:ℝ) 1 ∧
      generalOperatorFamily c a hK hG hH p = p.2}) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ initialVector c a K G H x = 0 ∧
      EqOn (diskExtension w) (orbitProfile c a x) X := by
  let F := generalOperatorFamily c a hK hG hH
  have hw' : F (0,w) = w := by
    refine closure_minimal ?_ (isClosed_eq F.continuous continuous_snd) hw
    exact fun _ hp ↦ hp.2
  obtain ⟨x,hx,hu⟩ := (initial_fixed_iff hca hac hK hG hH w).mp hw'
  obtain ⟨s,_,_,hs,_⟩ := initial_solution hca hac hx
  have he : EqOn s.u (diskExtension w) X := by rw [hs];exact hu.symm
  refine ⟨x,hx,(initialVector_zero_iff hca hac hK hG hH hhar hx s (he.trans hu)).mpr ?_,hu⟩
  intro b
  have hzero : pathResidual K G H b (0,w) = 0 := by
    refine closure_minimal ?_ (isClosed_eq (pathResidual_continuous hK hG hH b)
      (continuous_const (y := (0:ℝ)))) hw
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    obtain ⟨u,hk,hh,hu'⟩ := general_solution hK hG hH (h := pathH c H t)
      (c := c) (a := a) (t := t) (w := v) (fun _ _ ↦ rfl) hv
    have hp := u.kw_path hK hH hG ht.1.ne' hk (fun z _ ↦ congrFun hh z)
      (by rw [hk];exact hn t ht) b
    change pathResidual K G H b (t,v) = 0
    rw [pathResidual_eq hK hG H u hu',hp]
    ring
  rw [pathResidual_eq hK hG H s he] at hzero
  simp only [sub_zero,one_mul] at hzero
  exact hzero

end GeometricAnalysis.NegativeLiouville
end

