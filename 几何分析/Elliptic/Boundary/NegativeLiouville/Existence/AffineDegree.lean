module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Compact
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.AffineDegreeJoin
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Moment

set_option doc.verso true

/-!
# 固定负一曲率的仿射变形与边界绕数

记 $`C=C(X,\mathbb R)`，$`U=\{(z,w)\in\mathbb C\times C:|z|<1,\ \|w\|<1\}`，
$`T_r(w)=\mathcal T(-1,(1-r)c+rH,w)`。
-/

public noncomputable section

open Real Filter Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

variable {H h : Scalar} {c : ℝ}

/-- **负一曲率方程从正参数起点延拓**　设 $`c>1`，$`H` 在闭盘每点光滑，
开盘调和且连续到边界，$`H=h>1` 于圆周。若 $`\nabla\Phi_{-1}` 在圆周
无零点，则对充分大的 $`R` 及每个 $`0<r_0\le1` 成立如下命题。
给定 $`V:X\to\mathbb C` 连续且 $`\operatorname{wind}_Y V\ne0`，
若 $`G:[0,1]\times\partial U\to\mathbb C\times C` 连续，像相对紧，
且对所有 $`t\in[0,1],\ x=(z,w)\in\partial U` 有
$`G(t,x)\ne x`，$`x-G(0,x)=(V(z),w)`，
$`G(1,x)=(0,T_{r_0}(Rw)/R)`，则存在 $`K=-1`、边界系数为 $`h` 的原弱解。 -/
theorem affine_degree_reduction (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y) (hp : ∀ z ∈ Y, 1 < h z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0) :
    let hT : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
    ∀ᶠ R : ℝ in atTop, ∀ r₀ ∈ Ioc (0 : ℝ) 1, ∀ V : ℂ → ℂ, ContinuousOn V X →
      boundaryWinding V ≠ 0 → ∀ G : ℝ → ℂ × DiskFunction → ℂ × DiskFunction,
        ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ sphere 0 1) →
        IsCompact (closure (Function.uncurry G '' (Icc 0 1 ×ˢ sphere 0 1))) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, G t x ≠ x) →
        (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, x - G 0 x = (V x.1,x.2)) →
        (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1,
          G 1 x = (0,R⁻¹ • affineOperator c hT r₀ (R • x.2))) →
        ∃ s : Solution, s.K = (fun _ ↦ -1) ∧ s.h = h := by
  intro hT
  have hp' : ∀ z ∈ Y, 1 < H z := fun z hz ↦ he hz ▸ hp z hz
  obtain ⟨A,hA,hb,_⟩ := affine_compact hc hH hh hp' hn
  filter_upwards [eventually_ge_atTop A] with R hR
  intro r₀ hr V hv hd G hg hkg hng h₀ h₁
  have hsub : Icc r₀ 1 ×ˢ closedBall (0 : DiskFunction) R ⊆
      Icc (0 : ℝ) 1 ×ˢ closedBall 0 R := fun p hp ↦
    ⟨⟨hr.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  let F := affineOperator c hT
  have hcomp : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ closedBall 0 R) ∧
      IsCompact (closure (Function.uncurry F '' (Icc 0 1 ×ˢ closedBall 0 R))) :=
    curvatureOperator_affinePath (constantDisk (-1)) (restrictTest hT) c R
  have hnf (t : ℝ) (ht : t ∈ Icc r₀ 1) (w : DiskFunction) (hw : w ∈ sphere 0 R) :
      F t w ≠ w := by
    intro heq
    exact ((hb t ⟨hr.1.trans_le ht.1,ht.2⟩ w heq).trans_le hR).ne
      (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨w,_,hfix⟩ := exists_fixedPoint_of_radius_winding hr (hA.trans_le hR) hv hd
    (hcomp.1.mono hsub) (hcomp.2.of_isClosed_subset isClosed_closure
      (closure_mono (image_mono hsub))) hnf hg hkg hng h₀ h₁
  have he' : EqOn h (pathH c H 1) Y := by
    intro z hz
    simpa [pathH] using he hz
  obtain ⟨s,hK,hb',_⟩ := affine_solution hT he' hfix
  exact ⟨s,hK,hb'⟩

/-- **反射绕数变号**　若 $`V:Y\to\mathbb C\setminus\{0\}` 连续，则
$`\operatorname{wind}_Y\overline V=-\operatorname{wind}_Y V`。 -/
theorem boundaryWinding_star_comp {V : ℂ → ℂ} (hv : ContinuousOn V Y)
    (hn : ∀ z ∈ Y, V z ≠ 0) :
    boundaryWinding (fun z ↦ star (V z)) = -boundaryWinding V := by
  have hs (z : ℂ) (hz : z ∈ Y) : star (V z) ≠ 0 := by simpa using hn z hz
  rw [boundaryWinding_eq (V := fun z ↦ star (V z)) hv.star hs,boundaryWinding_eq hv hn,
    ← Circle.degree_inv]
  apply Circle.degree_congr
  intro t
  apply Circle.ext
  change _ = ((((boundaryDirection V hv hn).toBasedLoop t)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj,ContinuousMap.toBasedLoop_apply,ContinuousMap.toBasedLoop_apply,
    boundaryDirection_apply,boundaryDirection_apply,norm_star]
  simp

/-- **绕数和起点边界同伦推出负一曲率方程存在性**　设 $`c>1`，$`H` 在闭盘
每点光滑，开盘调和且连续到边界，$`H=h>1` 于圆周，$`\nabla\Phi_{-1}`
在圆周无零点且绕数非零。若对任意大的 $`R`，存在 $`0<r_0\le1`
和连续且像相对紧的 $`G:[0,1]\times\partial U\to\mathbb C\times C`，
满足对所有 $`t\in[0,1],\ x=(z,w)\in\partial U` 有 $`G(t,x)\ne x`，
$`G(1,x)=(0,T_{r_0}(Rw)/R)`，且 $`x-G(0,x)=(V(z),w)`，
其中 $`V=\nabla H` 或 $`V=\overline{\nabla H}`，则存在 $`K=-1`、
边界系数为 $`h` 的原弱解。 -/
theorem affine_exists_of_winding_homotopy
    (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y) (hp : ∀ z ∈ Y, 1 < h z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0)
    (hw : boundaryWinding (∇ (Phi (fun _ ↦ -1) H)) ≠ 0)
    (hbase : let hT : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
      ∃ᶠ R : ℝ in atTop, ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∃ G : ℝ → ℂ × DiskFunction → ℂ × DiskFunction,
        ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ sphere 0 1) ∧
        IsCompact (closure (Function.uncurry G '' (Icc 0 1 ×ˢ sphere 0 1))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, G t x ≠ x) ∧
        (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1,
          G 1 x = (0,R⁻¹ • affineOperator c hT r₀ (R • x.2))) ∧
        ((∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, x - G 0 x = (∇ H x.1,x.2)) ∨
          (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, x - G 0 x = (star (∇ H x.1),x.2)))) :
    ∃ s : Solution, s.K = (fun _ ↦ -1) ∧ s.h = h := by
  let hT : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
  have hd := (orbit_stationary hh hT he hp hn hw).1
  dsimp only at hbase
  obtain ⟨R,hR,r₀,hr,G,hg,hkg,hng,h₁,h₀⟩ :=
    ((affine_degree_reduction hc hH hh he hp hn).and_frequently hbase).exists
  rcases h₀ with h₀|h₀
  · exact hR r₀ hr (∇ H) hT.grad hd G hg hkg hng h₀ h₁
  obtain ⟨hv,hv'⟩ := boundaryWinding_regular hd
  exact hR r₀ hr (fun z ↦ star (∇ H z)) hT.grad.star
    ((boundaryWinding_star_comp hv hv').trans_ne (neg_ne_zero.mpr hd)) G hg hkg hng h₀ h₁

end GeometricAnalysis.NegativeLiouville
end
