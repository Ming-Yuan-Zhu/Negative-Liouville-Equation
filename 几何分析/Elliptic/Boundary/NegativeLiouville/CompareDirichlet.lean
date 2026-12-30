module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskDirichlet
public import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

set_option doc.verso true

/-!
# 圆盘负常曲率度量的 Dirichlet 问题

记 $`D=B_1(0)`、$`X=\overline D`、$`Y=\partial D`，$`C(X)` 配一致范数。
令 $`N_a(w)=2a^2 e^w`，$`a\in\mathbb R`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace TauCeti
open scoped ContDiff Laplacian Distributions
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def diskMetricSource (a : ℝ) (w : DiskFunction) : DiskFunction :=
  (⟨fun t ↦ 2*a^2*exp t, by fun_prop⟩ : C(ℝ, ℝ)).comp w

/-- **指数源项的一致范数估计**　设 $`a,M\in\mathbb R,\ w\in C(X)`，
$`w\le M` 在 $`X` 上成立，则 $`\|N_a(w)\|_\infty\le 2a^2 e^M`。 -/
theorem diskMetricSource_bound {a M : ℝ} {w : DiskFunction}
    (hw : ∀ z : DiskPoint, w z ≤ M) : ‖diskMetricSource a w‖ ≤ 2*a^2*exp M := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
  change ‖2*a^2*exp (w z)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hw z)) (by positivity)

/-- **指数源项合成紧算子**　若 $`A:C(X)\to C(X)` 为紧线性算子，
$`H\in C(X),a\in\mathbb R`，则 $`w\mapsto H+A(N_a(w))` 连续且将
有界集映入相对紧集。 -/
theorem diskMetric_compact (H : DiskFunction) (a : ℝ)
    {A : DiskFunction →L[ℝ] DiskFunction} (hA : IsCompactOperator A) :
    IsCompactMap (fun w ↦ H + A (diskMetricSource a w)) := by
  have hc : Continuous (diskMetricSource a) :=
    (⟨fun t ↦ 2*a^2*exp t, by fun_prop⟩ : C(ℝ, ℝ)).continuous_postcomp
  refine (isCompactMap_const H).add ⟨A.continuous.comp hc,?_⟩
  intro S hs
  obtain ⟨R,hR⟩ := hs.subset_closedBall 0
  have hb : Bornology.IsBounded (diskMetricSource a '' S) := by
    refine (isBounded_closedBall (x := 0) (r := 2*a^2*exp R)).subset ?_
    rintro _ ⟨w,hw,rfl⟩
    refine mem_closedBall_zero_iff.mpr (diskMetricSource_bound fun z ↦ ?_)
    exact (le_norm_self (w z)).trans ((w.norm_coe_le_norm z).trans (mem_closedBall_zero_iff.mp
      (hR hw)))
  change IsCompact (closure ((A ∘ diskMetricSource a) '' S))
  rw [image_comp]
  exact hA.isCompact_closure_image_of_bounded hb

/-- **Dirichlet 同伦方程的内域正则性**　设 $`a,t\in\mathbb R`，
$`w,H,V\in C(X)`，$`H` 在 $`D` 内调和，$`\Delta V=N_a(w)` 在 $`D` 内
分布意义成立，且 $`w=t(H+V)`。则 $`w\in C^\infty(D)` 且
$`\Delta w(z)=2ta^2 e^{w(z)}` 对所有 $`z\in D` 成立。 -/
theorem diskMetric_homotopy {a t : ℝ} {w H V : DiskFunction}
    (hH : HarmonicOnNhd (diskExtension H) (ball (0:ℂ) 1))
    (hV : InteriorWeak (diskExtension V) (fun z ↦ -diskExtension (diskMetricSource a w) z))
    (hw : w = t • (H + V)) :
    ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ (diskExtension w) z ∧
      Δ (diskExtension w) z = t * (2*a^2*exp (diskExtension w z)) := by
  let F : ℂ × ℝ → ℝ := fun z ↦ t * (2*a^2*exp z.2)
  have hF : ContDiffOn ℝ ∞ F (unitOpen ×ˢ univ) := by unfold F; fun_prop
  have hc (U : DiskFunction) : ContinuousOn (diskExtension U) unitOpen :=
    (continuousOn_diskExtension U).mono ball_subset_closedBall
  have heq : ∀ φ : 𝓓(unitOpen, ℝ),
      ∫ z, Δ (φ : Scalar) z * diskExtension w z =
        ∫ z, φ z * F (z, diskExtension w z) := by
    intro φ
    have hh := (weaklyHarmonicOn_iff.mp
      ((harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (hc H)).mp hH)).2 φ
    simp only [smul_eq_mul] at hh
    have hi (U : DiskFunction) :
        Integrable (fun z ↦ Δ (φ : Scalar) z * diskExtension U z) := by
      simpa [TestFunction.laplacianCLM_apply] using
        TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ ℂ (𝓓(unitOpen, ℝ)) φ)
          ((hc U).locallyIntegrableOn unitOpen.isOpen.measurableSet)
    have hg (z : ℂ) : Δ (φ : Scalar) z * diskExtension w z =
        t * (Δ (φ : Scalar) z * diskExtension H z + Δ (φ : Scalar) z * diskExtension V z) := by
      rw [hw]
      change _ * (t * (diskExtension H z + diskExtension V z)) = _
      ring
    simp_rw [hg]
    rw [integral_const_mul, integral_add (hi H) (hi V), hh, zero_add, hV φ,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change t * (φ z * - -(2*a^2*exp (diskExtension w z))) =
      φ z * (t * (2*a^2*exp (diskExtension w z)))
    ring
  have hreg : ContDiffOn ℝ ∞ (diskExtension w) unitOpen := by
    simpa using contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
      (k := ⊤) hF (hc w) heq
  have hpt := eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    (hF.of_le (by simp)) (hc w) heq
  exact fun z hz ↦ ⟨hreg.contDiffAt (unitOpen.isOpen.mem_nhds hz),hpt hz⟩

/-- **Dirichlet 同伦方程的先验界**　设 $`a>0,\ 0\le t\le 1`，
$`A:C(X)\to C(X)` 为连续线性算子，$`w,H\in C(X)`，$`H` 在 $`D` 内调和。
若 $`V=A(N_a(w))` 在 $`Y` 取零值且在 $`D` 内分布意义满足 $`\Delta V=N_a(w)`，
并有 $`w=t(H+V)`，则
$`\|w\|_\infty\le\|H\|_\infty+2\|A\|a^2e^{\|H\|_\infty}`。 -/
theorem diskMetric_homotopy_bound {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0:ℝ) 1)
    {A : DiskFunction →L[ℝ] DiskFunction} {w H : DiskFunction}
    (hH : HarmonicOnNhd (diskExtension H) (ball (0:ℂ) 1))
    (hY : ∀ z ∈ Y, diskExtension (A (diskMetricSource a w)) z = 0)
    (hV : InteriorWeak (diskExtension (A (diskMetricSource a w)))
      (fun z ↦ -diskExtension (diskMetricSource a w) z))
    (hw : w = t • (H + A (diskMetricSource a w))) :
    ‖w‖ ≤ ‖H‖ + ‖A‖ * (2*a^2*exp ‖H‖) := by
  obtain ⟨ht₀,ht₁⟩ := ht
  have hreg := diskMetric_homotopy hH hV hw
  have hup : ∀ z : DiskPoint, w z ≤ ‖H‖ := by
    have hb : ∀ ⦃z : ℂ⦄, z ∈ X → diskExtension w z ≤ ‖H‖ := by
      refine le_of_laplacian_nonneg_le_frontier (isCompact_closedBall _ _)
        (continuousOn_diskExtension w) ?_ ?_ ?_
      · rw [interior_closedBall _ one_ne_zero]
        exact fun z hz ↦ (hreg z hz).1.of_le (by simp)
      · rw [interior_closedBall _ one_ne_zero]
        intro z hz
        rw [(hreg z hz).2]
        exact mul_nonneg ht₀ (mul_nonneg (mul_nonneg zero_le_two (sq_pos_of_pos ha).le)
          (exp_pos _).le)
      · rw [frontier_closedBall _ one_ne_zero]
        intro z hz
        rw [hw]
        change t * (diskExtension H z + diskExtension (A (diskMetricSource a w)) z) ≤ _
        rw [hY z hz, add_zero]
        exact (mul_le_mul_of_nonneg_left ((le_norm_self (diskExtension H z)).trans
          (H.norm_coe_le_norm (diskValue z))) ht₀).trans
          (mul_le_of_le_one_left (norm_nonneg _) ht₁)
    intro z
    have he : diskValue z = z := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp z.property))
    simpa only [diskExtension, he] using hb z.property
  calc
    ‖w‖ = t * ‖H + A (diskMetricSource a w)‖ := by
      exact (congrArg norm hw).trans (by rw [norm_smul, Real.norm_of_nonneg ht₀])
    _ ≤ ‖H + A (diskMetricSource a w)‖ := mul_le_of_le_one_left (norm_nonneg _) ht₁
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (diskMetricSource_bound hup) (norm_nonneg _))))

/-- **圆盘负常曲率 Dirichlet 问题的可解性**　给定 $`a>0` 与在闭盘各点附近
为 $`C^1` 的实函数 $`u`，存在 $`w\in C(X)\cap C^\infty(D)`，使
$`w=u` 在圆周 $`Y` 上成立，且 $`\Delta w(z)=2a^2e^{w(z)}` 对所有
$`z\in D` 成立。 -/
theorem solve_disk_metric (u : Scalar) (hu : Test u) {a : ℝ} (ha : 0 < a) :
    ∃ w : Scalar, ContinuousOn w X ∧ EqOn w u Y ∧
      ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ w z ∧ Δ w z = 2*a^2*exp (w z) := by
  let U : DiskFunction := ⟨_,continuousOn_iff_continuous_domRestrict.mp hu.cont⟩
  obtain ⟨H,hY,hH⟩ := exists_harmonic_disk U
  obtain ⟨A,hA,hs⟩ := exists_linear_dirichlet
  let T : DiskFunction → DiskFunction := fun w ↦ H + A (diskMetricSource a w)
  have hT : IsCompactMap T := diskMetric_compact H a hA
  have hb : Bornology.IsBounded {w | ∃ t ∈ Ioo (0:ℝ) 1, w = t • T w} := by
    refine (isBounded_closedBall (x := 0) (r := ‖H‖ + ‖A‖ * (2*a^2*exp ‖H‖))).subset ?_
    rintro w ⟨t,ht,hw⟩
    exact mem_closedBall_zero_iff.mpr (diskMetric_homotopy_bound ha ⟨ht.1.le,ht.2.le⟩
      hH (hs _).1 (hs _).2 hw)
  obtain ⟨w,hw⟩ := schaeferFixedPoint hT hb
  obtain ⟨h₁,h₂⟩ := hs (diskMetricSource a w)
  refine ⟨diskExtension w,continuousOn_diskExtension _,?_,?_⟩
  · intro z hz
    rw [show w = T w from hw.symm]
    change diskExtension H z + diskExtension (A (diskMetricSource a w)) z = u z
    rw [h₁ z hz,add_zero,hY hz]
    change u (diskValue z) = u z
    rw [diskValue_eq (mem_sphere_zero_iff_norm.mp hz).le]
  · have heq : w = (1:ℝ) • (H + A (diskMetricSource a w)) :=
      hw.symm.trans (one_smul ℝ _).symm
    simpa only [one_mul] using diskMetric_homotopy hH h₂ heq

end GeometricAnalysis.NegativeLiouville
end
