module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

set_option doc.verso true

/-!
# 闭盘测试函数的光滑逼近与弱式延拓
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **闭盘上的测试函数逼近**　若 $`\varphi` 在闭盘 $`X` 每点附近为 $`C^1`，
则存在 $`\varphi_n\in C^2(\mathbb C,\mathbb R)` 使得 $`\varphi_n\to\varphi`
且 $`\nabla\varphi_n\to\nabla\varphi` 在 $`X` 上一致成立。 -/
theorem Test.approx_C2 {φ : Scalar} (hφ : Test φ) :
    ∃ ψ : ℕ → Scalar, (∀ n, ContDiff ℝ 2 (ψ n)) ∧
      TendstoUniformlyOn ψ φ atTop X ∧
      TendstoUniformlyOn (fun n ↦ ∇ (ψ n)) (∇ φ) atTop X := by
  let U := {x | ContDiffAt ℝ 1 φ x}
  have ho : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ hx ↦ ContDiffAt.eventually (show ContDiffAt ℝ 1 φ _ from hx)
      (by decide)
  have hc : ContDiffOn ℝ 1 φ U := fun x hx ↦
    (show ContDiffAt ℝ 1 φ x from hx).contDiffWithinAt
  let r := fun n : ℕ ↦ 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : X ⊆ U := fun x hx ↦ hφ x hx
  choose ψ hψ hcl using fun n ↦
    hc.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt ho (isCompact_closedBall _ _) hu
      (show 0 < r n by unfold r; positivity)
  refine ⟨ψ,fun n ↦ (hψ n).of_le (by simp),?_,?_⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm,dist_eq_norm]
    exact (hcl n x hx).1.trans hn
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [dist_comm,gradient,gradient,LinearIsometryEquiv.dist_map,dist_eq_norm]
    exact (hcl n x hx).2.trans hn

/-- **一致收敛下内积积分的极限**　设有限测度 $`\mu` 集中在紧集
$`Z\subset\mathbb C`，$`f_n,f,g` 在 $`Z` 上连续，取值于实内积空间。
若 $`f_n\to f` 在 $`Z` 上一致成立，则
$`\int\langle g,f_n\rangle\,d\mu\to\int\langle g,f\rangle\,d\mu`。 -/
theorem weak_inner_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℂ} [IsFiniteMeasure μ] {Z : Set ℂ}
    (hZ : IsCompact Z) (hm : ∀ᵐ z ∂μ, z ∈ Z)
    {g f : ℂ → E} {F : ℕ → ℂ → E}
    (hg : ContinuousOn g Z) (hf : ContinuousOn f Z) (hF : ∀ n, ContinuousOn (F n) Z)
    (ht : TendstoUniformlyOn F f atTop Z) :
    Tendsto (fun n ↦ ∫ z, inner ℝ (g z) (F n z) ∂μ) atTop
      (𝓝 (∫ z, inner ℝ (g z) (f z) ∂μ)) := by
  have hi : ∀ p : Scalar, ContinuousOn p Z → Integrable p μ := by
    intro p hp
    have h : IntegrableOn p Z μ := hp.integrableOn_compact hZ
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖*(‖f z‖+1))
    (.of_forall fun n ↦ (hi _ (hg.inner (hF n))).aestronglyMeasurable) ?_
    (hi _ (hg.norm.mul (hf.norm.add continuousOn_const))) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with n hn
    filter_upwards [hm] with z hz
    have h := hn z hz
    rw [dist_comm,dist_eq_norm] at h
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact sub_le_iff_le_add'.mp
      (((abs_le.mp (abs_norm_sub_norm_le (F n z) (f z))).2).trans h.le)
  · filter_upwards [hm] with z hz
    exact tendsto_const_nhds.inner (ht.tendsto_at hz)

/-- **从二阶测试函数延拓至原弱式**　设 $`K,h` 分别在闭盘和圆周连续，$`u`
在闭盘各点附近为 $`C^1`。若对所有 $`\varphi\in C^2(\mathbb C,\mathbb R)`
有 $`\int_D\nabla u\cdot\nabla\varphi=-2\int_D|K|e^u\varphi+
2\int_Y(he^{u/2}-1)\varphi`，则对所有在闭盘各点附近为 $`C^1` 的
$`\varphi`，同一等式成立。 -/
theorem weak_of_C2 {K h u : Scalar} (hK : ContinuousOn K X) (hh : ContinuousOn h Y)
    (hu : Test u)
    (hw : ∀ φ : Scalar, ContDiff ℝ 2 φ →
      (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
        -2 * (∫ x, density K u x * φ x ∂area) +
         2 * (∫ x, (lineDensity h u x - 1) * φ x ∂ds)) :
    ∀ φ : Scalar, Test φ →
      (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
        -2 * (∫ x, density K u x * φ x ∂area) +
         2 * (∫ x, (lineDensity h u x - 1) * φ x ∂ds) := by
  intro φ hφ
  obtain ⟨ψ,hψ,hp,hg⟩ := hφ.approx_C2
  have hψ' : ∀ n, Test (ψ n) := fun n _ _ ↦
    ((hψ n).of_le (show (1:WithTop ℕ∞) ≤ 2 by decide)).contDiffAt
  have hc : ContinuousOn (density K u) X := hK.abs.mul hu.cont.rexp
  have hl : ContinuousOn (fun z ↦ lineDensity h u z - 1) Y :=
    (hh.mul (hu.trace.div_const 2).rexp).sub continuousOn_const
  have h₁ := weak_inner_limit (isCompact_closedBall _ _) area_mem hu.grad hφ.grad
    (fun n ↦ (hψ' n).grad) hg
  have h₂ := weak_inner_limit (isCompact_closedBall _ _) area_mem hc hφ.cont
    (fun n ↦ (hψ' n).cont) hp
  have h₃ := weak_inner_limit (isCompact_sphere _ _) ds_mem hl hφ.trace
    (fun n ↦ (hψ' n).trace) (hp.mono sphere_subset_closedBall)
  simp only [Real.inner_apply] at h₂ h₃
  apply tendsto_nhds_unique h₁
  exact ((h₂.const_mul (-2)).add (h₃.const_mul 2)).congr'
    (.of_forall fun n ↦ (hw _ (hψ n)).symm)

end GeometricAnalysis.NegativeLiouville
end
