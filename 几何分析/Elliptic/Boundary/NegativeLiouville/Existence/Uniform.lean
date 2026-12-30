module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Affine
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWPeak

set_option doc.verso true

/-!
# 常负曲率路径的爆破位置与统一上界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {H K h : Scalar} {c : ℝ} {p : ℂ}

/-- **仿射路径的超临界峰必为调和延拓的临界点**　设弱解列的系数在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，各 $`K_n` 为常数，$`h_n|_Y=(1-r_n)c+r_n H|_Y`，
其中 $`r_n\ne0`，$`H` 在闭盘附近为 $`C^2` 且在开盘调和。
则每个 $`p\in S_1` 都满足 $`\nabla H(p)=0`。 -/
theorem affine_critical (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hH : ∀ z ∈ X, ContDiffAt ℝ 2 H z) (hh : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hk : ∀ n, ∃ t : ℝ, ∀ z ∈ X, (s n).K z = -t)
    (hb : ∀ n, ∃ r : ℝ, r ≠ 0 ∧ EqOn (s n).h (pathH c H r) Y) : ∇ H p = 0 := by
  obtain ⟨σ,y,v,hσ,hl⟩ := extract_peak_limit cv hp.1
  have hT : Test H := fun z hz ↦ (hH z hz).of_le (by decide)
  obtain ⟨A,hA,he⟩ := hl.normalized_ratio (cv.subseq hσ) ⟨S_subseq hσ hp.1,hp.2⟩
  refine kw_peak_critical (s := s ∘ σ) (ρ := fun j ↦ 1-peakScale (s ∘ σ) y j)
    hH hh ?_ ?_ hl.peak.1 hl.peak.2.1 ?_ ?_ hA he
  · intro j a
    obtain ⟨r,hr,hb'⟩ := hb (σ j)
    obtain ⟨t,ht'⟩ := hk (σ j)
    exact (s (σ j)).kw_affine hT ht' (c := c) (fun z hz ↦ hb' hz) hr a
  · obtain ⟨_,M,_,hM,hcoe⟩ := (cv.subseq hσ).bounds
    exact ⟨M+1,by positivity,hcoe.mono fun _ hn _ hz ↦ (hn.2 _ hz).2.trans (by linarith)⟩
  · filter_upwards [hl.peak.2.2.1.eventually_le_const
      (show (0:ℝ) < 1/2 by norm_num)] with n hn
    have hm : 0 < peakScale (s ∘ σ) y n := exp_pos _
    constructor <;> linarith
  simpa only [sub_zero] using hl.peak.2.2.1.const_sub 1

/-- **常负曲率仿射变形的统一先验上界**　设 $`c>1`，$`H` 在闭盘每点光滑，
在单位开盘调和，在圆周上满足 $`H>1` 及
$`\nabla(H+\sqrt{H^2-1})\ne0`。存在实数 $`L`，使所有 $`0<r\le1`、
$`K=-1,h|_Y=(1-r)c+rH|_Y` 的标量弱解均满足 $`u\le L` 于闭盘。 -/
theorem affine_upper (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (hp : ∀ z ∈ Y, 1 < H z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0) :
    ∃ L : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ u : Solution, u.K = (fun _ ↦ -1) →
      EqOn u.h (pathH c H r) Y → ∀ z ∈ X, u.u z ≤ L := by
  by_contra hu
  obtain ⟨s,r,p,cv,hs,he⟩ := affine_failure hc hH hp hu
  have hv : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
  have hgrad := (winding_constant_curvature hv (fun z hz ↦ zero_lt_one.trans (hp z hz))
    (fun z hz ↦ by nlinarith [hp z hz]) hn).1
  apply hgrad p hs.2.1
  refine affine_critical (c := c) cv hs (fun z hz ↦ (hH z hz).of_le (by simp)) hh ?_ ?_
  · exact fun n ↦ ⟨1,fun z _ ↦ congrFun (he n).1 z⟩
  · intro n
    obtain ⟨a,ha,hb⟩ := (he n).2
    exact ⟨a,ha.1.ne',hb⟩

end GeometricAnalysis.NegativeLiouville
end

