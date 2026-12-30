module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Local
public import «几何分析».Elliptic.Boundary.NegativeLiouville.WeakAtoms
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Vacuum
public import «几何分析».Elliptic.Boundary.NegativeLiouville.CriticalDisk

set_option doc.verso true

/-!
# 双原子极限与单点集中
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {r R α β : ℝ}

/-- **曲率面积消失推出指数面积消失**　若圆盘弱解列的系数分别在闭盘、圆周上
$`C^1` 收敛到 $`K<0,h>0`，$`W\subseteq\mathbb C` 且 $`A_n(W)\to0`，
则 $`\int_{D\cap W}e^{u_n}\to0`。 -/
theorem Converges.zero_volume (cv : Converges s K h) {W : Set ℂ}
    (hz : Tendsto (fun n ↦ (s n).A W) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n).volumeOn W) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,hcoeff⟩ := cv.bounds
  have ht := hz.div_const c
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ (exp_pos _).le) ?_
  filter_upwards [hcoeff] with n hn
  rw [le_div_iff₀ hc, mul_comm]
  exact ((s n).compare_A hn.1 W).1

/-- **原子收敛自动给出人工交界衰减**　设圆盘弱解列的系数分别在闭盘、圆周上
$`C^1` 收敛到 $`K<0,h>0`，在 $`B_R(p)` 内两种质量对紧支集测试函数弱收敛到
$`\alpha\delta_p,\beta\delta_p`。对任意 $`0<2r<R`，
$`u_n\to-\infty` 在 $`X\cap\partial B_r(p)` 上一致成立。 -/
theorem Atoms.interface (ha : Atoms s p R α β) (cv : Converges s K h)
    (hr : 0 < r) (hr' : 2*r < R) : InterfaceLow s p r := by
  have hout := (ha.masses cv (by positivity) hr').1
  have hin := (ha.masses cv (half_pos hr) (by linarith)).1
  have ht := hout.sub hin
  rw [sub_self] at ht
  apply interface_of_vacuum cv hr
  apply cv.zero_volume
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  have hsub : U p (r/2) ⊆ U p (2*r) :=
    inter_subset_inter_right _ (ball_subset_ball (by linarith))
  exact (setIntegral_sdiff (measU _ _) (int_area (s n).contA).integrableOn hsub).symm

/-- **局部弱原子信息推出总面积有界与质量差刚性**

设圆盘弱解列的系数分别在闭盘和圆周上 $`C^1` 收敛到 $`K<0,h>0`。
若 $`p\in Y`，两种质量在 $`B_R(p)` 内对紧支集测试函数弱收敛到
$`\alpha\delta_p,\beta\delta_p`，且 $`\beta-\alpha\ge2\pi`，则对任意 $`0<2r<R`，
$`\sup_n\int_D e^{u_n}<\infty`，$`S_0=\varnothing`，$`\beta-\alpha=2\pi`，
且 $`\int_{D\cap E} e^{u_n},A_n(E),B_n(E)` 均趋于零。 -/
theorem Atoms.concentration (ha : Atoms s p R α β) (cv : Converges s K h)
    (hp : p ∈ Y) (hd : 2*π ≤ β - α) (hr : 0 < r) (hr' : 2*r < R) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧ S₀ s K h = ∅ ∧ β - α = 2 * π ∧
    Tendsto (fun n ↦ (s n).volumeOn (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).A (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (E p r)) atTop (𝓝 0) := by
  obtain ⟨hA,hB⟩ := ha.masses cv hr (by linarith)
  have ht := hB.sub hA
  have hδ := (ht.const_sub (2 * π)).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_right (sub_nonpos.mpr hd)] at hδ
  have hd' : Tendsto (fun n ↦ (s n).deficit p r) atTop (𝓝 0) := by
    simpa only [Solution.deficit, sub_sub_eq_add_sub, sub_add_eq_add_sub] using hδ
  obtain ⟨hv,hb,h₁,h₂,hm⟩ := exterior_vanishing cv hp hr (hA.add hB).bddAbove_range
    (ha.interface cv hr hr') hd'
  exact ⟨hb,S₀_empty_of_bounded cv hb,tendsto_nhds_unique ht hm,hv,h₁,h₂⟩

/-- **外区上一致趋于负无穷**　设圆盘弱解列的系数分别在闭盘和圆周上
$`C^1` 收敛到 $`K<0,h>0`。若对某个 $`p\in Y,R>0`，两种质量在 $`B_R(p)` 内
对紧支集测试函数弱收敛到 $`\alpha\delta_p,\beta\delta_p`，且 $`\beta-\alpha\ge2\pi`，
则对每个 $`d>0` 和 $`t\in\mathbb R`，充分大的 $`n` 满足
$`u_n<t` 于 $`X\setminus B_d(p)`。 -/
theorem Atoms.uniform_exterior (ha : Atoms s p R α β) (cv : Converges s K h)
    (hp : p ∈ Y) (hd : 2*π ≤ β - α) (hR : 0 < R) {d : ℝ} (hD : 0 < d) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ x ∈ X, d ≤ dist x p → (s n).u x < t := by
  let r := min (d/2) (R/4)
  have hr : 0 < r := by unfold r; positivity
  have h₁ : r ≤ d/2 := min_le_left _ _
  have h₂ : 2*r < R := by linarith [show r ≤ R/4 from min_le_right _ _]
  have ht := (ha.concentration cv hp hd hr h₂).2.2.2.1
  obtain ⟨_,M,_,hM,hm⟩ := cv.bounds
  obtain ⟨c,hc,hvol⟩ := mass_near_level t hr (show 0 < M+1 by linarith)
  filter_upwards [hm,ht.eventually_lt_const hc] with n hn hu
  intro x hx hdx
  by_contra! h
  refine hu.not_ge (hvol (s n) x _ (fun z hz ↦ (hn.2 z hz).2.trans
    (le_add_of_nonneg_right zero_le_one)) hx h (measE p r) ?_)
  intro z hz
  exact memE.mpr ⟨hz.1, by linarith [mem_ball.mp hz.2,dist_triangle x z p,dist_comm x z]⟩

/-- **单原子条件下爆破点唯一**　若圆盘弱解列的系数在闭盘和圆周上分别 $`C^1`
收敛到 $`K<0,h>0`，$`p\in Y\cap S,R>0`，两种质量在 $`B_R(p)` 内对紧支集
测试函数弱收敛到 $`\alpha\delta_p,\beta\delta_p`，且 $`\beta-\alpha\ge2\pi`，
则 $`S=\{p\}`。 -/
theorem Atoms.unique (ha : Atoms s p R α β) (cv : Converges s K h) (hp : p ∈ Y)
    (hs : p ∈ S s) (hd : 2*π ≤ β - α) (hR : 0 < R) : S s = {p} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr hs)
  rintro z ⟨_,x,hx,hz,hu⟩
  change z = p
  by_contra hne
  have h := dist_pos.mpr hne
  have ht := hz.dist (tendsto_const_nhds (x := p))
  obtain ⟨n,hn,hdx,hux⟩ := ((ha.uniform_exterior cv hp hd hR (half_pos h) 0).and
    ((ht.eventually_const_le (half_lt_self h)).and (hu.eventually (eventually_ge_atTop 0)))).exists
  exact hux.not_gt (hn _ (hx n) hdx)

end GeometricAnalysis.NegativeLiouville
end
