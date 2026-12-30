module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathFamily
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWHarmonic
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Ratio
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Location

set_option doc.verso true

/-!
# 常负曲率仿射路径的爆破序列与恒等式
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {H K h : Scalar} {c : ℝ} {p : ℂ}

/-- **仿射路径上界失效产生同列超临界峰**　设 $`c>1`，$`H` 在闭盘每点光滑，
在圆周上 $`H>1`。记 $`H_r=(1-r)c+rH`。若 $`K=-1, h|_Y=H_r|_Y`
且 $`0<r\le1` 的所有标量弱解没有共同上界，则存在 $`r_n\in(0,1]`、
$`r\in[0,1]` 和对应弱解列，系数 $`C^1` 收敛到 $`-1,H_r`，
且该解列上有一点属于 $`S_1`。 -/
theorem affine_failure (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : ∀ z ∈ Y, 1 < H z)
    (hu : ¬ ∃ L : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ u : Solution, u.K = (fun _ ↦ -1) →
      EqOn u.h (pathH c H r) Y → ∀ z ∈ X, u.u z ≤ L) :
    ∃ (s : ℕ → Solution) (r : ℝ) (p : ℂ),
      Converges s (fun _ ↦ -1) (pathH c H r) ∧ p ∈ S₁ s (fun _ ↦ -1) (pathH c H r) ∧
      ∀ n, (s n).K = (fun _ ↦ -1) ∧ ∃ a ∈ Ioc (0 : ℝ) 1, EqOn (s n).h (pathH c H a) Y := by
  push Not at hu
  choose a ha u hk hb z hz hl using fun n : ℕ ↦ hu n
  obtain ⟨r,hr,σ,hσ,ht⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, a n ∈ Icc 0 1 from fun n ↦ ⟨(ha n).1.le,(ha n).2⟩)
  have hh' (x : ℂ) (hx : x ∈ Y) : 1 < pathH c H r x := by
    have h := path_pos hr (sub_pos.mpr hc) (sub_pos.mpr (hh x hx))
    unfold pathH
    linarith
  have cv : Converges (u ∘ σ) (fun _ ↦ -1) (pathH c H r) := by
    refine converges_of_joint (F := fun _ _ ↦ -1) (B := pathH c H) (t := a ∘ σ)
      (fun _ _ ↦ contDiffAt_const) ?_ (fun n ↦ ⟨(ha _).1.le,(ha _).2⟩) hr ht
      (fun _ _ ↦ by norm_num) (fun _ hx ↦ zero_lt_one.trans (hh' _ hx))
      (fun n ↦ hk _) (fun n ↦ hb _)
    exact fun x hx ↦ (pathH_smooth c x.1
      (hH x.2 (sphere_subset_closedBall hx.2))).of_le (by simp)
  obtain ⟨p,hp,τ,hτ,hz'⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (show ∀ n, (z ∘ σ) n ∈ X from fun _ ↦ hz _)
  have htop : Tendsto (fun n ↦ (u n).u (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hl n).le) tendsto_natCast_atTop_atTop
  have hs : p ∈ S ((u ∘ σ) ∘ τ) := ⟨hp,(z ∘ σ) ∘ τ,fun n ↦ hz _,hz',
    htop.comp (hσ.comp hτ).tendsto_atTop⟩
  have hy := (blowup_location (cv.subseq hτ) hs).1
  refine ⟨_,r,p,cv.subseq hτ,⟨hs,hy,?_⟩,fun n ↦ ⟨hk _,_,ha _,hb _⟩⟩
  simpa [ratio] using hh' p hy

end GeometricAnalysis.NegativeLiouville
end

