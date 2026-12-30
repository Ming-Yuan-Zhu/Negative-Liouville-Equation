module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathConvergence
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

set_option doc.verso true

/-!
# 两类路径的联合光滑性与弱解列收敛
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a s : ℝ} {z : ℂ} {t : ℕ → ℝ} {u : ℕ → Solution}

/-- **仿射路径的联合光滑性**　若 $`H` 在 $`z` 处光滑，则任取 $`c,s\in\mathbb R`，
$`(t,x)\mapsto(1-t)c+tH(x)` 在 $`(s,z)` 处光滑。 -/
theorem pathH_smooth (c s : ℝ) (hH : ContDiffAt ℝ ∞ H z) :
    ContDiffAt ℝ ∞ ↿(pathH c H) (s,z) :=
  ((contDiffAt_const.sub contDiffAt_fst).mul contDiffAt_const).add
    (contDiffAt_fst.mul (hH.comp (s,z) contDiffAt_snd))

/-- **曲率路径的联合光滑性**　若 $`K,G` 在 $`z` 处光滑，对任意 $`c,a,s\in\mathbb R`，
$`(t,x)\mapsto (1-t)(a^2-2ac)+tK(x)-t(1-t)G(x)` 在 $`(s,z)` 处光滑。 -/
theorem pathK_smooth (c a s : ℝ) (hK : ContDiffAt ℝ ∞ K z) (hG : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ ↿(pathK c a K G) (s,z) :=
  (pathH_smooth (a^2-2*a*c) s hK).sub
    ((contDiffAt_fst.mul (contDiffAt_const.sub contDiffAt_fst)).mul
      (hG.comp (s,z) contDiffAt_snd))

/-- **仿射路径保调和**　若 $`H` 在单位开盘内调和，$`c,s\in\mathbb R`，
则 $`H_s=(1-s)c+sH` 也在单位开盘内调和。 -/
theorem pathH_harmonic (c s : ℝ) (hH : HarmonicOnNhd H (ball 0 1)) :
    HarmonicOnNhd (pathH c H s) (ball 0 1) := by
  have hc : HarmonicOnNhd (fun _ : ℂ ↦ (1-s)*c) (ball 0 1) :=
    harmonicOnNhd_const _
  exact hc.add (hH.const_smul (c := s))

/-- **保势路径上解列的系数收敛**　设 $`K,G,H` 在闭盘每点光滑，
$`[0,1]\ni t_n\to s\in[0,1]`。若 $`K_s<0` 于闭盘，$`H_s>0` 于圆周，
且弱解列的内部系数为 $`K_{t_n}`，圆周上边界系数为 $`H_{t_n}`，
则系数在闭盘与圆周上分别 $`C^1` 收敛到 $`K_s,H_s`。 -/
theorem converges_path (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x)
    (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hlim : Tendsto t atTop (𝓝 s))
    (hk : ∀ x ∈ X, pathK c a K G s x < 0) (hh : ∀ x ∈ Y, 0 < pathH c H s x)
    (heK : ∀ n, (u n).K = pathK c a K G (t n))
    (heh : ∀ n, EqOn (u n).h (pathH c H (t n)) Y) :
    Converges u (pathK c a K G s) (pathH c H s) := by
  refine converges_of_joint (F := pathK c a K G) (B := pathH c H) ?_ ?_ ht hs hlim hk hh heK heh
  · intro p hp
    exact (pathK_smooth c a p.1 (hK p.2 hp.2) (hG p.2 hp.2)).of_le (by simp)
  · intro p hp
    exact (pathH_smooth c p.1 (hH p.2 (sphere_subset_closedBall hp.2))).of_le (by simp)

/-- **常曲率变形正参数极限的系数收敛**　设 $`H` 在圆周每点光滑且 $`H>1`，
$`[0,1]\ni t_n\to s\in(0,1]`。若弱解列的内部系数为 $`-t_n`，圆周上边界系数为
$`H`，则系数分别 $`C^1` 收敛到 $`-s,H`。 -/
theorem converges_const_path (hH : ∀ x ∈ Y, ContDiffAt ℝ ∞ H x)
    (hh : ∀ x ∈ Y, 1 < H x) (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Ioc 0 1)
    (hlim : Tendsto t atTop (𝓝 s)) (heK : ∀ n, (u n).K = fun _ ↦ -t n)
    (heh : ∀ n, EqOn (u n).h H Y) : Converges u (fun _ ↦ -s) H := by
  refine converges_of_joint (F := fun r _ ↦ -r) (B := fun _ ↦ H) ?_ ?_ ht ⟨hs.1.le,hs.2⟩ hlim
    (fun _ _ ↦ neg_neg_of_pos hs.1) (fun _ hx ↦ zero_lt_one.trans (hh _ hx)) heK heh
  · exact fun _ _ ↦ contDiffAt_fst.neg
  · exact fun p hp ↦ ((hH p.2 hp.2).comp p contDiffAt_snd).of_le (by simp)

/-- **调和延拓保持严格下界**　设 $`H` 在单位开盘调和，在闭盘连续且在圆周
满足 $`H>1`。则 $`H>1` 在整个闭盘上成立。 -/
theorem harmonic_extension_gt_one (hH : HarmonicOnNhd H (ball 0 1)) (hC : ContinuousOn H X)
    (hh : ∀ x ∈ Y, 1 < H x) : ∀ x ∈ X, 1 < H x := by
  obtain ⟨q,hq,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn
    (show Y.Nonempty from ⟨1,by simp [Y]⟩) (hC.mono sphere_subset_closedBall)
  have hq' : HarmonicOnNhd (fun _ : ℂ ↦ H q) (ball 0 1) := harmonicOnNhd_const _
  intro x hx
  exact (hh q hq).trans_le
    (hq'.subharmonicOn.le_of_le_sphere continuousOn_const hH hC (fun _ hy ↦ hmin hy) x hx)

end GeometricAnalysis.NegativeLiouville
end

