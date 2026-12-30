module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakRegularity
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLimit
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 发散子列上的超临界峰与局部稳定性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {m : ℕ}

/-- **任一爆破点均有去点放大极限**　当 $`K_n\to K<0,h_n\to h>0` 在闭盘、
圆周分别 $`C^1` 收敛且 $`p\in S` 时，存在严格递增的 $`\sigma`、边界近似极大点列
$`y_n` 和上文定义的去点极限 $`v`，满足归一化、局部一致收敛、上界与转置弱式。 -/
theorem extract_peak_limit (cv : Converges s K h) (hp : p ∈ S s) :
    ∃ (σ : ℕ → ℕ) (y : ℕ → ℂ) (v : Scalar), StrictMono σ ∧ PeakLimit (s ∘ σ) y p K h v := by
  obtain ⟨y,hy⟩ := exists_boundaryPeak cv hp
  obtain ⟨σ,v,hσ,hl⟩ := hy.limit_of_equicontinuous cv (hy.equicontinuousOff cv)
  exact ⟨σ,y ∘ σ,v,hσ,hl⟩

/-- **面积无界给出无界去点极限**　若 $`K_n\to K<0,h_n\to h>0` 在闭盘及圆周
分别 $`C^1` 收敛，$`p\in S`，总面积无界，则在一条严格递增子列上面积趋于
无穷且有上述去点极限 $`v`，满足 $`\sup_{X\setminus\{-p\}} |v|=\infty`。 -/
theorem divergent_peak (cv : Converges s K h) (hp : p ∈ S s)
    (hu : ¬ BddAbove (range fun n ↦ (s n).volumeOn X)) :
    ∃ (σ : ℕ → ℕ) (y : ℕ → ℂ) (v : Scalar), StrictMono σ ∧
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop ∧ PeakLimit (s ∘ σ) y p K h v ∧
      ∀ b : ℝ, ∃ x ∈ X, x ≠ -p ∧ b < |v x| := by
  obtain ⟨σ,hσ,hd⟩ := unbounded_subsequence hu
  obtain ⟨τ,y,v,hτ,hl⟩ := extract_peak_limit (cv.subseq hσ) (S_subseq hσ hp)
  have ht := hd.comp hτ.tendsto_atTop
  exact ⟨σ ∘ τ,y,v,hσ.comp hτ,ht,hl,hl.unbounded (cv.subseq (hσ.comp hτ)) ht⟩

/-- **超临界发散峰的稳定性与质量约束**　若 $`K_n\to K<0,h_n\to h>0` 在闭盘及圆周
分别 $`C^1` 收敛，指数至多为 $`m`，$`p\in S_1`，且总面积无界，则有面积趋于无穷的
严格递增子列，具有上述无界峰极限 $`v`。存在 $`R>0` 使支集避开 $`-p` 且在
闭盘上支于 $`B_R(-p)` 的测试函数有 $`Q_{|K(p)|,h(p),v}\ge0`。
若此极限有系数 $`|K(p)|,|K(p)|/h(p)` 的有界正 Jacobi 函数，则其面积和边长有限。 -/
theorem divergent_stable_peak (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hp : p ∈ S₁ s K h) (hu : ¬ BddAbove (range fun n ↦ (s n).volumeOn X)) :
    ∃ (σ : ℕ → ℕ) (y : ℕ → ℂ) (v : Scalar), StrictMono σ ∧
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop ∧ PeakLimit (s ∘ σ) y p K h v ∧
      (∀ b : ℝ, ∃ x ∈ X, x ≠ -p ∧ b < |v x|) ∧
      (∃ R : ℝ, 0 < R ∧ ∀ ψ : Scalar, Test ψ → -p ∉ tsupport ψ →
        X ∩ tsupport ψ ⊆ ball (-p) R → 0 ≤ frozenQ |K p| (h p) v ψ) ∧
      (∀ L g, Jacobi (-p) |K p| (|K p| / h p) L v g →
        Integrable (fun x ↦ exp (v x)) area ∧ Integrable (fun x ↦ exp (v x/2)) ds) := by
  obtain ⟨σ,y,v,hσ,hd,hl,hb⟩ := divergent_peak cv hp.1 hu
  have hi' : ∀ n, ((s ∘ σ) n).IndexLE m := fun n ↦ hi (σ n)
  exact ⟨σ,y,v,hσ,hd,hl,hb,hl.peak.stable_near_puncture (cv.subseq hσ) hp.2.1 hi' hl.pointwise,
    fun _ _ ↦ hl.peak.finite_of_jacobi (cv.subseq hσ) hi' ⟨S_subseq hσ hp.1,hp.2⟩
      hl.reg hl.pointwise⟩

end GeometricAnalysis.NegativeLiouville
end
