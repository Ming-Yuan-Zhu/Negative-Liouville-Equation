module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Jacobi
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 去点邻域的可积性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **去点环带上的统一积分界推出可积性**　设 $`\mu` 为集中于 $`X` 的有限 Borel
测度，$`q\in\mathbb C,R>0,B\in\mathbb R`，$`f\ge0` 在 $`X\setminus\{q\}` 上连续。
若对每个 $`0<t<R` 有 $`\int_{X\cap\{t\le|x-q|\le R\}} f\,d\mu\le B`，
则 $`f\in L^1(\mu)`。 -/
theorem annular_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] {q : ℂ} {R B : ℝ} {f : Scalar}
    (hm : ∀ᵐ x ∂μ, x ∈ X) (hr : 0 < R) (hf : ContinuousOn f (X \ {q}))
    (hp : ∀ x, 0 ≤ f x)
    (hb : ∀ t : ℝ, 0 < t → t < R →
      (∫ x in (X ∩ closedBall q R) \ ball q t, f x ∂μ) ≤ B) : Integrable f μ := by
  let A := X ∩ closedBall q R
  have hA : MeasurableSet A := measurableSet_closedBall.inter measurableSet_closedBall
  let ν := μ.restrict (A \ {q})
  let t (n : ℕ) := 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' (n : ℕ) : 0 < t n := by unfold t; positivity
  have hcov : AECover ν atTop (fun n ↦ (ball q (t n))ᶜ) := by
    refine ⟨?_,fun _ ↦ measurableSet_ball.compl⟩
    filter_upwards [ae_restrict_mem (hA.diff (measurableSet_singleton q))] with x hx
    filter_upwards [ht.eventually_lt_const (dist_pos.mpr (show x ≠ q from hx.2))] with n hn
    exact fun h ↦ hn.not_ge (mem_ball.mp h).le
  have hrw (n : ℕ) : ν.restrict (ball q (t n))ᶜ = μ.restrict (A \ ball q (t n)) := by
    unfold ν
    rw [Measure.restrict_restrict measurableSet_ball.compl]
    congr 1
    ext x
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,fun he ↦ h.2
      ((mem_singleton_iff.mp he).symm ▸ mem_ball_self (ht' n))⟩⟩
  have hi (n : ℕ) : IntegrableOn f (ball q (t n))ᶜ ν := by
    rw [IntegrableOn,hrw]
    exact (hf.mono (show A \ ball q (t n) ⊆ X \ {q} from
      fun x h ↦ ⟨h.1.1,fun he ↦ h.2 ((mem_singleton_iff.mp he).symm ▸ mem_ball_self (ht' n))⟩)
      ).integrableOn_compact (((isCompact_closedBall _ _).inter_right isClosed_closedBall
      ).diff isOpen_ball)
  have hin : IntegrableOn f (A \ {q}) μ := by
    refine hcov.integrable_of_integral_bounded_of_nonneg_ae B hi (ae_of_all _ hp) ?_
    filter_upwards [ht.eventually_lt_const hr] with n hn
    rw [hrw]
    exact hb _ (ht' n) hn
  have hout : IntegrableOn f (X \ ball q R) μ :=
    (hf.mono (sdiff_subset_sdiff (Subset.rfl) (singleton_subset_iff.mpr
      (mem_ball_self hr)))).integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)
  have htX : IntegrableOn f X μ := by
    apply (hout.union (hin.union (integrableOn_singleton (f := f) (x := q)))).mono_set
    intro x hx
    by_cases h : x ∈ ball q R
    · exact Or.inr (by by_cases e : x = q
                       · exact Or.inr (mem_singleton_iff.mpr e)
                       · exact Or.inl ⟨⟨hx,ball_subset_closedBall h⟩,e⟩)
    exact Or.inl ⟨hx,h⟩
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at htX


/-- **环带积分的截断上界**　设 $`q\in\mathbb C,R,t\in\mathbb R`，$`\mu` 为集中于
$`X` 的有限 Borel 测度，$`f\ge0` 在 $`X\setminus\{q\}` 连续，
$`\psi` 是闭支集避开 $`q` 的测试函数且在 $`W=X\cap\{t\le |x-q|\le R\}` 上
$`\psi\ge1`。则 $`\int_W f\,d\mu\le\int f\psi^2\,d\mu`。 -/
theorem annular_compare {μ : Measure ℂ} [IsFiniteMeasure μ] {q : ℂ} {R t : ℝ}
    {f ψ : Scalar} (hm : ∀ᵐ x ∂μ, x ∈ X) (hf : ContinuousOn f (X \ {q}))
    (hp : ∀ x, 0 ≤ f x) (he : Test ψ) (hz : q ∉ tsupport ψ)
    (hb : ∀ x ∈ X, t ≤ dist x q → dist x q ≤ R → 1 ≤ ψ x) :
    (∫ x in (X ∩ closedBall q R) \ ball q t, f x ∂μ) ≤ ∫ x, f x * ψ x^2 ∂μ := by
  let W := (X ∩ closedBall q R) \ ball q t
  have hW : MeasurableSet W :=
    (measurableSet_closedBall.inter measurableSet_closedBall).diff measurableSet_ball
  have hi := (away_cont hf he hz).integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi
  rw [← integral_indicator hW]
  refine integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg fun x _ ↦ hp x)) hi ?_
  filter_upwards with x
  by_cases h : x ∈ W
  · rw [indicator_of_mem h]
    exact le_mul_of_one_le_right (hp x)
      (one_le_pow₀ (hb x h.1.1 (not_lt.mp (mt mem_ball.mpr h.2)) (mem_closedBall.mp h.1.2)))
  rw [indicator_of_notMem h]
  exact mul_nonneg (hp _) (sq_nonneg _)


end GeometricAnalysis.NegativeLiouville
end
