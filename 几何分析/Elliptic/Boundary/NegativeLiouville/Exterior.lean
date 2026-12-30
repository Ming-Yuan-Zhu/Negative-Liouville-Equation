module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Levels
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients

set_option doc.verso true

/-!
# 外部共形面积与曲率质量的消失
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {r : ℝ}

/-- **人工交界上的一致衰减**　对每个 $`t\in\mathbb R`，充分大的 $`n` 满足
$`u_n<t` 于 $`X\cap\partial B_r(p)`。 -/
@[expose] def InterfaceLow (s : ℕ → Solution) (p : ℂ) (r : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᶠ n in atTop, ∀ x ∈ X, dist x p = r → (s n).u x < t

/-- **选取严格截断高度**　若圆盘弱解列在 $`X\cap\partial B_r(p)` 上一致趋于
$`-\infty`，则存在 $`b_n\to-\infty` 使每个 $`n` 都有 $`u_n<b_n` 于该交界。 -/
theorem InterfaceLow.heights (hl : InterfaceLow s p r) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atBot ∧
      ∀ n, ∀ x ∈ X, dist x p = r → (s n).u x < b n := by
  let T := X ∩ sphere p r
  by_cases he : T.Nonempty
  · have hc : IsCompact T := (isCompact_closedBall _ _).inter_right isClosed_sphere
    choose a ha hm using fun n ↦ hc.exists_isMaxOn he ((s n).reg.cont.mono inter_subset_left)
    refine ⟨fun n ↦ (s n).u (a n) + 1, tendsto_atBot.mpr ?_, ?_⟩
    · intro t
      filter_upwards [hl (t - 1)] with n hn
      exact (lt_sub_iff_add_lt.mp (hn _ (ha n).1 (mem_sphere.mp (ha n).2))).le
    · intro n x hx hx'
      exact lt_of_le_of_lt (hm n (show x ∈ T from ⟨hx,mem_sphere.mpr hx'⟩))
        (lt_add_one _)
  · exact ⟨fun n ↦ -(n : ℝ), tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop,
      fun _ x hx hx' ↦ (he ⟨x,hx,mem_sphere.mpr hx'⟩).elim⟩

/-- **外部面积消失**　设 $`K_n\to K<0,h_n\to h>0` 在闭盘、圆周上分别为 $`C^1` 收敛，
$`s_n` 为对应圆盘弱解，$`p\in Y,r>0`。若 $`u_n\to-\infty` 在
$`X\cap\partial B_r(p)` 上一致成立，$`(2\pi-B_n(U)+A_n(U))_+\to0`，
则 $`\int_{D\cap E}e^{u_n}\to0`。 -/
theorem exterior_volume_tendsto_zero (cv : Converges s K h) (hp : p ∈ Y) (hr : 0 < r)
    (hl : InterfaceLow s p r)
    (hd : Tendsto (fun n ↦ (s n).deficit p r) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n).volumeOn (E p r)) atTop (𝓝 0) := by
  obtain ⟨c,M,hc,hM,hcoeff⟩ := cv.bounds
  obtain ⟨b,hb,hlt⟩ := hl.heights
  obtain ⟨C,_,hbound⟩ := exterior_bound hp hr hM
  have ht : Tendsto (fun n ↦ (2 * exp 1 - 1) * area.real univ * exp (b n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hb).const_mul ((2 * exp 1 - 1) * area.real univ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ (exp_pos _).le) ?_
  filter_upwards [hcoeff, ((hd.add ht).const_mul C).eventually_le_const
    (show C * (0 + 0) < 1 / 2 by norm_num)] with n hn hs
  exact hbound _ (fun x hx ↦ (hn.1 x hx).2) (fun x hx ↦ hc.le.trans (hn.2 x hx).1)
    _ (hlt n) hs

/-- **边界质量的非负性**　若圆盘弱解满足 $`h\ge0` 于 $`Y`，则任意 $`W\subseteq\mathbb C`
都有 $`B(W)\ge0`。 -/
theorem Solution.B_nonneg (v : Solution) (hh : ∀ x ∈ Y, 0 ≤ v.h x) (W : Set ℂ) :
    0 ≤ v.B W := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae ds_mem] with x hx
  exact mul_nonneg (hh x hx) (exp_pos _).le

/-- **面积与曲率质量的比较**　设 $`v` 为圆盘弱解，$`c,M\in\mathbb R`，
$`c\le |K|\le M` 于 $`X`，则对每个 $`W\subseteq\mathbb C`，
$`c\int_{D\cap W}e^u\le A(W)\le M\int_{D\cap W}e^u`。 -/
theorem Solution.compare_A (v : Solution) {c M : ℝ}
    (hK : ∀ x ∈ X, c ≤ |v.K x| ∧ |v.K x| ≤ M) (W : Set ℂ) :
    c * v.volumeOn W ≤ v.A W ∧ v.A W ≤ M * v.volumeOn W := by
  have hi := (int_area v.reg.cont.rexp).restrict (s := W)
  have hj := (int_area v.contA).restrict (s := W)
  unfold volumeOn A
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono_ae (hi.const_mul c) hj
    filter_upwards [ae_restrict_of_ae area_mem] with x hx
    exact mul_le_mul_of_nonneg_right (hK x hx).1 (exp_pos _).le
  · apply integral_mono_ae hj (hi.const_mul M)
    filter_upwards [ae_restrict_of_ae area_mem] with x hx
    exact mul_le_mul_of_nonneg_right (hK x hx).2 (exp_pos _).le

/-- **外部两种质量消失与内区质量差极限**　若圆盘弱解列的系数分别在闭盘和圆周上
$`C^1` 收敛到 $`K<0,h>0`，$`p\in Y,r>0`，交界 $`X\cap\partial B_r(p)` 上
$`u_n` 一致趋于 $`-\infty`，且 $`(2\pi-B_n(U)+A_n(U))_+\to0`，
则 $`A_n(E),B_n(E)\to0`，$`B_n(U)-A_n(U)\to2\pi`。 -/
theorem exterior_masses (cv : Converges s K h) (hp : p ∈ Y) (hr : 0 < r)
    (hl : InterfaceLow s p r)
    (hd : Tendsto (fun n ↦ (s n).deficit p r) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n).A (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (U p r) - (s n).A (U p r)) atTop (𝓝 (2 * π)) := by
  obtain ⟨c,M,hc,_,hcoef⟩ := cv.bounds
  have hv := (exterior_volume_tendsto_zero cv hp hr hl hd).const_mul M
  rw [mul_zero] at hv
  have ha : Tendsto (fun n ↦ (s n).A (E p r)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
      (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦
        mul_nonneg (abs_nonneg _) (exp_pos _).le)
      (hcoef.mono fun n hn ↦ ((s n).compare_A hn.1 _).2)
  have hsum := ha.add hd
  rw [add_zero] at hsum
  have hb : Tendsto (fun n ↦ (s n).B (E p r)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (hcoef.mono fun n hn ↦ (s n).B_nonneg (fun x hx ↦ hc.le.trans (hn.2 x hx).1) _) ?_
    filter_upwards with n
    rw [← sub_le_iff_le_add', (s n).exterior_balance]
    exact le_max_left _ _
  refine ⟨ha,hb,?_⟩
  have ht := (hb.sub ha).const_sub (2 * π)
  rw [sub_zero, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [(s n).exterior_balance]
  ring

/-- **局部曲率质量控制局部面积**　若圆盘弱解列的系数在闭盘、圆周上分别
$`C^1` 收敛到 $`K<0,h>0`，$`W\subseteq\mathbb C`，且
$`\sup_n(A_n(W)+B_n(W))<\infty`，则 $`\sup_n\int_{D\cap W}e^{u_n}<\infty`。 -/
theorem Converges.local_volume (cv : Converges s K h) {W : Set ℂ}
    (hb : BddAbove (range fun n ↦ (s n).A W + (s n).B W)) :
    BddAbove (range fun n ↦ (s n).volumeOn W) := by
  obtain ⟨c,M,hc,_,hcoef⟩ := cv.bounds
  obtain ⟨L,hL⟩ := hb
  apply IsBoundedUnder.bddAbove_range
  refine ⟨L / c, eventually_map.mpr ?_⟩
  filter_upwards [hcoef] with n hn
  have hB := (s n).B_nonneg (fun x hx ↦ hc.le.trans (hn.2 x hx).1) W
  have hsum : (s n).A W + (s n).B W ≤ L := hL (mem_range_self n)
  exact (le_div_iff₀ hc).mpr (by linarith only [((s n).compare_A hn.1 W).1, hsum,hB])

/-- **内外面积相加给出总面积界**　对圆盘弱解列和 $`p\in\mathbb C,r\in\mathbb R`，
若 $`\sup_n\int_{D\cap U}e^{u_n}<\infty` 且 $`\int_{D\cap E}e^{u_n}\to0`，
则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem total_volume_bound (hu : BddAbove (range fun n ↦ (s n).volumeOn (U p r)))
    (he : Tendsto (fun n ↦ (s n).volumeOn (E p r)) atTop (𝓝 0)) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := he.bddAbove_range
  refine ⟨a+b, ?_⟩
  rintro _ ⟨n,rfl⟩
  have h₁ : (s n).volumeOn (U p r) ≤ a := ha (mem_range_self n)
  have h₂ : (s n).volumeOn (E p r) ≤ b := hb (mem_range_self n)
  rw [Solution.volumeOn, E, setIntegral_sdiff (measU p r)
    (int_area (s n).reg.cont.rexp).integrableOn inter_subset_left] at h₂
  unfold Solution.volumeOn at *
  linarith

/-- **局部质量与人工交界衰减推出外部消失和全局有界**

设圆盘弱解列的系数满足 $`K_n\to K<0,h_n\to h>0`，分别为 $`X,Y` 上的
$`C^1` 收敛。取 $`p\in Y,r>0`，$`U=X\cap B_r(p),\,E=X\setminus U`。
若 $`\sup_n(A_n(U)+B_n(U))<\infty`，$`u_n\to-\infty` 在
$`X\cap\partial B_r(p)` 上一致成立，$`(2\pi-B_n(U)+A_n(U))_+\to0`，则
$`\int_{D\cap E}e^{u_n}\to0`，$`\sup_n\int_D e^{u_n}<\infty`，
$`A_n(E)\to0`，$`B_n(E)\to0`，且 $`B_n(U)-A_n(U)\to2\pi`。 -/
theorem exterior_vanishing (cv : Converges s K h) (hp : p ∈ Y) (hr : 0 < r)
    (hb : BddAbove (range fun n ↦ (s n).A (U p r) + (s n).B (U p r)))
    (hl : InterfaceLow s p r)
    (hd : Tendsto (fun n ↦ (s n).deficit p r) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (s n).volumeOn (E p r)) atTop (𝓝 0) ∧
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
    Tendsto (fun n ↦ (s n).A (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (U p r) - (s n).A (U p r)) atTop (𝓝 (2 * π)) := by
  have he := exterior_volume_tendsto_zero cv hp hr hl hd
  exact ⟨he, total_volume_bound (cv.local_volume hb) he, exterior_masses cv hp hr hl hd⟩

end GeometricAnalysis.NegativeLiouville
end
