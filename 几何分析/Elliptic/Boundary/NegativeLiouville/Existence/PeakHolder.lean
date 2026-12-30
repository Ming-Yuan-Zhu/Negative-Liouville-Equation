module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularInverse
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PeakBound

import Mathlib.Topology.TietzeExtension

set_option doc.verso true

/-!
# 归一化峰在整个闭圆盘上的一致半阶 Hölder 性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **上有界弱解在闭盘上的统一半阶 Hölder 界**　给定 $`M\ge0,L\in\mathbb R`，
存在 $`C>0`，使每个满足 $`|K|\le M,u\le L` 于闭盘、$`|h|\le M` 于圆周的弱解
都满足 $`|u(x)-u(z)|\le C\sqrt{|x-z|}` 对 $`x,z\in X` 成立。 -/
theorem solution_holder_of_upper {M : ℝ} (hM : 0 ≤ M) (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Solution, (∀ x ∈ X, |u.K x| ≤ M) →
      (∀ x ∈ Y, |u.h x| ≤ M) → (∀ x ∈ X, u.u x ≤ L) →
      ∀ x ∈ X, ∀ z ∈ X, dist (u.u x) (u.u z) ≤ C * √(dist x z) := by
  obtain ⟨B,hB⟩ := curvatureSource_bounded_of_upper M L
  let A := 4 / π * (areaBound * B + arcMoment ^ (3/4 : ℝ) * B)
  refine ⟨|A| + 1,by positivity,?_⟩
  intro u hk hh hu
  let F : C(Y, ℝ) := ⟨Y.domRestrict u.h,continuousOn_iff_continuous_domRestrict.mp u.conth⟩
  obtain ⟨f,hf⟩ := F.exists_restrict_eq isClosed_sphere
  let H := fun z ↦ max (-M) (min M (f z))
  have hH : Continuous H := continuous_const.max (continuous_const.min f.continuous)
  have hhe : EqOn H u.h Y := by
    intro x hx
    have he : f x = u.h x := DFunLike.congr_fun hf (⟨x,hx⟩ : Y)
    unfold H
    rw [he,min_eq_right (abs_le.mp (hh _ hx)).2,max_eq_right (abs_le.mp (hh _ hx)).1]
  obtain ⟨k,hk'⟩ := disk_representative u.regK.continuousOn
  obtain ⟨b,hb'⟩ := disk_representative (hH.continuousOn (s := X))
  obtain ⟨w,hw'⟩ := disk_representative u.reg.cont
  have hE : ∀ g : DiskFunction, ∀ x : DiskPoint, diskExtension g x = g x := by
    intro g x
    unfold diskExtension
    rw [show diskValue x = x from
      Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp x.property))]
  let d := curvatureSource k b w
  have hdb : ‖d‖ ≤ B := by
    refine hB k b w ((ContinuousMap.norm_le _ hM).mpr ?_) ((ContinuousMap.norm_le _ hM).mpr ?_) ?_
    · intro x
      rw [← hE k x,hk' x.property,Real.norm_eq_abs]
      exact hk x x.property
    · intro x
      rw [← hE b x,hb' x.property,Real.norm_eq_abs,abs_le]
      exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    · intro x
      rw [← hE w x,hw' x.property]
      exact hu x x.property
  have hs : 4 / π * sourceSize d ≤ |A| + 1 := by
    rw [Prod.norm_def] at hdb
    refine le_trans (b := A) ?_ (by linarith [le_abs_self A])
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (max_le_iff.mp hdb).1 area_source.nonneg)
        (mul_le_mul_of_nonneg_left (max_le_iff.mp hdb).2 arc_source.nonneg)) (by positivity)
  have he := fixed_of_solution u hk' ((hb'.mono sphere_subset_closedBall).trans hhe) hw'.symm
  have hw := ((curvatureOperator_fixed_iff k b w).mp he).2
  have hv (x : ℂ) (hx : x ∈ X) : u.u x = boundaryMean w * 1 + T d (diskValue x) := by
    rw [← hw' hx]
    exact congrArg (fun q : DiskFunction ↦ q (diskValue x)) hw
  intro x hx z hz
  rw [hv x hx,hv z hz,dist_add_left]
  have ht := T_holder d (diskValue x) (diskValue z)
  rw [Subtype.dist_eq,diskValue_eq (mem_closedBall_zero_iff.mp hx),
    diskValue_eq (mem_closedBall_zero_iff.mp hz)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right hs (sqrt_nonneg _))

/-- **超临界边界峰拉回的全盘一致半阶 Hölder 界**　设 $`K_n,h_n` 在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`p\in S_1`。
若边界峰 $`y_n\to p` 的拉回 $`v_n` 具有去点峰极限 $`v`，则存在 $`C>0`，
使充分大的 $`n` 均有 $`|v_n(x)-v_n(z)|\le C\sqrt{|x-z|}` 对 $`x,z\in X` 成立。 -/
theorem PeakLimit.pulled_holder (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X,
      dist (pulled (s n) (peakParam s y n) x) (pulled (s n) (peakParam s y n) z) ≤
        C * √(dist x z) := by
  obtain ⟨L,hL⟩ := hl.pulled_upper cv hp
  obtain ⟨c,M,hc,hM,hcoe⟩ := cv.bounds
  obtain ⟨C,hC,hb⟩ := solution_holder_of_upper hM L
  refine ⟨C,hC,?_⟩
  filter_upwards [hcoe,hl.peak.map_bound zero_lt_one,hL] with n hn hm hu
  obtain ⟨w,hw,hw',hwu⟩ := pulled_solution (s n) hm.1
  rw [← hwu] at hu ⊢
  refine hb w ?_ ?_ hu
  · rw [hw]
    exact fun _ hx ↦ (hn.1 _ (mob_X hm.1 hx)).2
  · rw [hw']
    intro x hx
    have hb' := hn.2 _ (mob_Y hm.1 hx)
    exact (abs_of_nonneg (hc.le.trans hb'.1)).le.trans hb'.2

/-- **一致半阶 Hölder 估计补上遗漏的一点**　若 $`q\in Y`，$`f_n:X\to\mathbb R`
最终满足统一的 $`1/2` 阶 Hölder 估计，并对每个 $`r>0` 在
$`X\setminus B_r(q)` 上一致收敛到 $`v`，则 $`f_n` 在整个闭盘上一致 Cauchy。 -/
theorem holder_cauchy_disk {q : ℂ} {f : ℕ → Scalar} {C : ℝ} (hq : q ∈ Y)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ X, ∀ z ∈ X, dist (f n x) (f n z) ≤ C * √(dist x z))
    (hu : ∀ r : ℝ, 0 < r → TendstoUniformlyOn f v atTop (X \ ball q r)) :
    UniformCauchySeqOn f atTop X := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  have hc : ContinuousAt (fun r : ℝ ↦ C * √r) 0 := by fun_prop
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc (ε/3) (by positivity)
  have hq' : q ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hq
  obtain ⟨z,hz,hqz⟩ := Metric.mem_closure_iff.mp hq' (δ/2) (half_pos hδ)
  have hn : z ≠ q := fun e ↦ (mem_sphere_zero_iff_norm.mp hq).not_lt
    (mem_ball_zero_iff.mp (e ▸ hz))
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp
    (hu _ (dist_pos.mpr hn)).uniformCauchySeqOn (ε/3) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hb
  refine ⟨max N M,fun m hm n hn' x hx ↦ ?_⟩
  have hmn := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn')
  by_cases h : x ∈ ball q (dist z q)
  · have hdx : dist x z < δ := by
      linarith [dist_triangle x q z,dist_comm z q,mem_ball.mp h]
    have hε' := hsmall (show dist (dist x z) (0:ℝ) < δ by simpa using hdx)
    simp only [sqrt_zero,mul_zero,Real.dist_eq,sub_zero] at hε'
    have hz' := ball_subset_closedBall hz
    have hzz := hmn z ⟨hz',fun h ↦ (lt_irrefl _) (mem_ball.mp h)⟩
    have hm' := (hM m (le_of_max_le_right hm) x hx z hz').trans_lt
      ((le_abs_self _).trans_lt hε')
    have hn'' := (hM n (le_of_max_le_right hn') x hx z hz').trans_lt
      ((le_abs_self _).trans_lt hε')
    linarith [dist_triangle (f m x) (f m z) (f n x),
      dist_triangle (f m z) (f n z) (f n x),dist_comm (f n z) (f n x)]
  exact (hmn x ⟨hx,h⟩).trans (by linarith)

/-- **超临界归一化峰在全闭盘一致收敛**　设 $`K_n,h_n` 在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`p\in S_1`。
若边界峰 $`y_n\to p` 的拉回 $`v_n` 具有去点峰极限 $`v`，则存在
$`V:X\to\mathbb R` 连续、$`C>0`，使 $`V=v` 于 $`X\setminus\{-p\}`，
$`|V(x)-V(z)|\le C\sqrt{|x-z|}` 于 $`X`，且 $`v_n\to V` 在 $`X` 一致收敛。 -/
theorem PeakLimit.full_uniform (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hp : p ∈ S₁ s K h) :
    ∃ (V : Scalar) (C : ℝ), 0 < C ∧ EqOn V v (X \ {-p}) ∧ ContinuousOn V X ∧
      (∀ x ∈ X, ∀ z ∈ X, dist (V x) (V z) ≤ C * √(dist x z)) ∧
      TendstoUniformlyOn (fun n ↦ pulled (s n) (peakParam s y n)) V atTop X := by
  obtain ⟨C,hC,hb⟩ := hl.pulled_holder cv hp
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg p).trans (mem_sphere_zero_iff_norm.mp hp.2.1))
  have hc := holder_cauchy_disk hq hb hl.uniform
  let f := fun n ↦ pulled (s n) (peakParam s y n)
  have hex : ∀ x : ℂ, ∃ a : ℝ, x ∈ X → Tendsto (fun n ↦ f n x) atTop (𝓝 a) := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
      exact ⟨a,fun _ ↦ ha⟩
    exact ⟨0,fun hy ↦ (hx hy).elim⟩
  choose V hV using hex
  have ht : TendstoUniformlyOn f V atTop X := hc.tendstoUniformlyOn_of_tendsto hV
  refine ⟨V,C,hC,fun x hx ↦ tendsto_nhds_unique (hV x hx.1) (hl.pointwise x hx.1 hx.2),
    ?_,?_,ht⟩
  · refine ht.continuousOn (Eventually.frequently ?_)
    filter_upwards [hl.peak.map_bound zero_lt_one] with n hn
    exact (pulled_reg (s n) hn.1).cont
  · intro x hx z hz
    exact le_of_tendsto ((hV x hx).dist (hV z hz)) (hb.mono fun _ h ↦ h x hx z hz)

end GeometricAnalysis.NegativeLiouville
end

