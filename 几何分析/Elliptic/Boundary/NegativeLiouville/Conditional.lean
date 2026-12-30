module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Removable
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitInterior
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalRegularityHolder
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 从展开映射到圆盘不共存的条件性结论
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {p : ℂ} {y : ℕ → ℂ}
  {m : ℕ} {c : ℝ} {F : ℂ → ℂ}

/-- **一个可展开的超临界峰即足以排除发散**　设 $`K_n\to K<0,h_n\to h>0`
在闭盘及圆周分别 $`C^1` 收敛，指数至多为 $`m`，$`p\in S_1`。若边界峰
$`y_n` 具有上述去点极限 $`v`，并具有系数 $`|K(p)|,h(p)` 的超临界圆盘展开
$`F`，则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem PeakLimit.bounded_of_developing (hl : PeakLimit s y p K h v)
    (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m) (hp : p ∈ S₁ s K h)
    (d : Developing (-p) |K p| (h p) c v F) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  have hm := hl.peak.finite_of_jacobi cv hi hp hl.reg hl.pointwise d.jacobi
  obtain ⟨_,hb⟩ := d.bounded hm.2
  exact hl.bounded cv hb

/-- **无指数时局部边长界与展开映射足够**　设 $`K_n\to K<0,h_n\to h>0` 在
闭盘及圆周分别 $`C^1` 收敛，边界峰 $`y_n\to p` 具有上述去点极限 $`v` 以及
系数 $`|K(p)|,h(p)` 的圆盘展开。若存在 $`r>0,C\in\mathbb R`，对充分大 $`n`
有 $`\int_{Y\cap B_r(p)}e^{u_n/2}\le C`，则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem PeakLimit.bounded_of_local_length (hl : PeakLimit s y p K h v)
    (cv : Converges s K h) (d : Developing (-p) |K p| (h p) c v F)
    {r C : ℝ} (hr : 0 < r)
    (he : ∀ᶠ n in atTop, (∫ x in U p r, exp ((s n).u x / 2) ∂ds) ≤ C) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨_,hb⟩ := d.bounded (hl.length_of_local hr he).1
  exact hl.bounded cv hb

/-- **有界指数下的条件性不共存**　设 $`K_n\to K<0,h_n\to h>0` 在闭盘及
圆周分别 $`C^1` 收敛，指数至多为 $`m`，$`S_1\ne\varnothing`。假设对每个
$`p\in S_1`，任一严格递增子列上的上述去点峰极限 $`v` 均有系数为
$`|K(p)|,h(p)` 的圆盘展开。则 $`\sup_n\int_D e^{u_n}<\infty`，
$`S_0=\varnothing,\ S=S_1` 且 $`S` 有限。 -/
theorem finite_of_development (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hs : (S₁ s K h).Nonempty)
    (dev : ∀ p ∈ S₁ s K h, ∀ (σ : ℕ → ℕ) (y : ℕ → ℂ) (v : Scalar), StrictMono σ →
      PeakLimit (s ∘ σ) y p K h v → ∃ c F, Developing (-p) |K p| (h p) c v F) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  suffices hb : BddAbove (range fun n ↦ (s n).volumeOn X) from
    ⟨hb,finite_area_conclusions cv hb⟩
  obtain ⟨p,hp⟩ := hs
  by_contra hu
  obtain ⟨σ,y,v,hσ,hd,hl,_⟩ := divergent_peak cv hp.1 hu
  obtain ⟨_,_,d⟩ := dev p hp σ y v hσ hl
  exact not_bddAbove_of_tendsto_atTop hd (hl.bounded_of_developing (cv.subseq hσ)
    (fun n ↦ hi (σ n)) ⟨S_subseq hσ hp.1,hp.2⟩ d)

/-- **无指数下以加权等周界和圆盘展开为条件的不共存**　设 $`K_n\to K<0,h_n\to h>0`
在闭盘及圆周分别 $`C^1` 收敛且 $`p\in S_1`。若任一严格递增子列在 $`p` 处的上述
峰极限均有系数 $`|K(p)|,h(p)` 的圆盘展开，且对所有 $`R,a,\varepsilon>0` 和
$`C^2` 函数 $`\chi`，若 $`\chi=0` 于 $`X\setminus B_R(p)` 且最终在
$`X\cap B_R(p)` 有 $`|K_n|\ge a^2`，则最终有
$`(a-\varepsilon)\int_D\chi^2e^{u_n}\le\int_Y\chi^2e^{u_n/2}+C`（$`C` 与 $`n` 无关）。
在这两项条件下 $`\sup_n\int_D e^{u_n}<\infty`，$`S_0=\varnothing,\ S=S_1`
且 $`S` 有限。 -/
theorem finite_of_development_and_iso (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (dev : ∀ (σ : ℕ → ℕ) (y : ℕ → ℂ) (v : Scalar), StrictMono σ →
      PeakLimit (s ∘ σ) y p K h v → ∃ c F, Developing (-p) |K p| (h p) c v F)
    (iso : ∀ (χ : Scalar) (R a ε : ℝ), ContDiff ℝ 2 χ → 0 < a → 0 < ε →
      0 < R → (∀ x ∈ X, R ≤ dist x p → χ x = 0) →
      (∀ᶠ n in atTop, ∀ x ∈ X, dist x p < R → a^2 ≤ |(s n).K x|) →
      ∃ C : ℝ, ∀ᶠ n in atTop,
        (a - ε) * weightedArea (fun x ↦ χ x ^ 2) (s n).u ≤
          weightedLength (fun x ↦ χ x ^ 2) (s n).u + C) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  suffices hb : BddAbove (range fun n ↦ (s n).volumeOn X) from
    ⟨hb,finite_area_conclusions cv hb⟩
  obtain ⟨r,C,hr,hC⟩ := local_bound_of_weighted_iso cv hp iso
  by_contra hu
  obtain ⟨σ,y,v,hσ,hd,hl,_⟩ := divergent_peak cv hp.1 hu
  obtain ⟨_,_,d⟩ := dev σ y v hσ hl
  exact not_bddAbove_of_tendsto_atTop hd (hl.bounded_of_local_length (cv.subseq hσ) d
    hr (C := C) (hσ.tendsto_atTop.eventually (hC.mono fun _ h ↦ h.2)))

end GeometricAnalysis.NegativeLiouville
end
