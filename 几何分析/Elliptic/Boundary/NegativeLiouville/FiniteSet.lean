module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Coefficients
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Selection
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLower
public import Mathlib.Data.Set.Card

set_option doc.verso true

/-!
# 有限面积区域中的爆破点计数

设 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，$`Y=\partial D`。
以下 $`s_n=(K_n,h_n,u_n)` 为圆盘弱解列，$`K_n\to K<0` 于 $`C^1(X)`，
$`h_n\to h>0` 于 $`C^1(Y)`。记 $`V_n(W)=\int_{D\cap W} e^{u_n}`，
$`S` 为沿整列定义的爆破集。
-/

public noncomputable section
open Filter Metric Set Real MeasureTheory
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {W : Set ℂ}

/-- **每个爆破点的统一面积下界**

在上述圆盘弱解列与系数收敛条件下，存在 $`c>0`，使得对任意 $`p\in S`
和 $`p` 在 $`X` 中的任意相对邻域 $`V`，当 $`n` 充分大时，$`V_n(V)\ge c`。 -/
theorem Converges.mass_at_blowup (cv : Converges s K h) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S s, ∀ V ∈ 𝓝[X] p, ∀ᶠ n in atTop, c ≤ (s n).volumeOn V := by
  obtain ⟨_, M, _, hM, hcoeff⟩ := cv.bounds
  obtain ⟨c, hc, hm⟩ := peak_mass (show 0 < M + 1 by linarith)
  refine ⟨c, hc, ?_⟩
  intro p hp V hV
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
  obtain ⟨y, R, hy, hyp, _, hl, hR, _, hup⟩ := select_peak hp
  have hd := hl.add (tendsto_iff_dist_tendsto_zero.mp hyp)
  filter_upwards [hcoeff, hup, hR.eventually (eventually_ge_atTop 1),
    hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)),
    hd.eventually (gt_mem_nhds (by simpa using hr : (0 : ℝ) + 0 < r))]
    with n hn hmax hR' hsize hdist
  let l := exp (-(s n).u (y n) / 2)
  have hlR : l ≤ R n * l := le_mul_of_one_le_left (exp_pos _).le hR'
  have hlow := hm (s n) (y n) l (hy n) rfl hsize
    (fun x hx => (hn.2 x hx).2.trans (le_add_of_nonneg_right zero_le_one))
    (fun x hx hxy => hmax x hx (hxy.trans hlR))
  refine hlow.trans (setIntegral_mono_set (int_area (s n).reg.cont.rexp).restrict
    (Eventually.of_forall fun _ => (exp_pos _).le) ?_)
  filter_upwards [area_mem] with x hx
  intro hx'
  exact hsub ⟨mem_ball.mpr ((dist_triangle x (y n) p).trans_lt
    ((add_lt_add_left (mem_ball.mp hx') _).trans hdist)), hx⟩

/-- **有限多个爆破点的面积计数**

在上述圆盘弱解列与系数收敛条件下，存在 $`c>0`，对每个 Borel 集
$`W\subseteq\mathbb C`，若它在 $`S\cap W` 的每一点都是相对于 $`X` 的邻域，
则每个满足 $`m\le\#(S\cap W)` 的 $`m\in\mathbb N` 都有
$`mc\le V_n(W)` 对充分大的 $`n` 成立，允许 $`\#(S\cap W)=\infty`。 -/
theorem Converges.count_blowup (cv : Converges s K h) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Set ℂ, MeasurableSet W →
      (∀ p ∈ S s ∩ W, W ∈ 𝓝[X] p) → ∀ m : ℕ, m ≤ (S s ∩ W).encard →
      ∀ᶠ n in atTop, m * c ≤ (s n).volumeOn W := by
  obtain ⟨c, hc, hmass⟩ := cv.mass_at_blowup
  refine ⟨c, hc, ?_⟩
  intro W hW hopen m hm
  obtain ⟨p, hp, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).mp hm
  have hd : Pairwise (Function.onFun Disjoint (fun i => 𝓝 (p i))) :=
    fun _ _ hij => disjoint_nhds_nhds.mpr (hinj.ne hij)
  obtain ⟨r, hr, hdis⟩ := hd.exists_mem_filter_basis_of_disjoint fun i =>
    Metric.nhds_basis_ball (x := p i)
  let V := fun i => ball (p i) (r i) ∩ W
  have hV (i) : V i ∈ 𝓝[X] (p i) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (hr i))) (hopen _ (hp i))
  have hmeas (i) : MeasurableSet (V i) := measurableSet_ball.inter hW
  have hpair : Pairwise (Function.onFun Disjoint V) :=
    fun _ _ hij => (hdis hij).mono inter_subset_left inter_subset_left
  have hall : ∀ᶠ n in atTop, ∀ i, c ≤ (s n).volumeOn (V i) :=
    eventually_all.mpr fun i => hmass _ (hp i).1 _ (hV i)
  filter_upwards [hall] with n hn
  have hi := int_area (s n).reg.cont.rexp
  calc
    _ = ∑ _ : Fin m, c := by simp
    _ ≤ ∑ i, (s n).volumeOn (V i) := Finset.sum_le_sum (fun i _ => hn i)
    _ = (s n).volumeOn (⋃ i, V i) :=
      (integral_iUnion_fintype hmeas hpair (fun _ => hi.integrableOn)).symm
    _ ≤ _ := setIntegral_mono_set hi.restrict
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hx => (iUnion_subset fun _ => inter_subset_right) hx)

/-- **局部爆破点无穷多时的面积发散**

在上述圆盘弱解列与系数收敛条件下，设 $`W\subseteq\mathbb C` 是 Borel 集，
在 $`S\cap W` 的每一点都是相对于 $`X` 的邻域。
若 $`S\cap W` 是无限集，则 $`V_n(W)\to+\infty`。 -/
theorem volume_diverges_of_infinite (cv : Converges s K h) (hW : MeasurableSet W)
    (hopen : ∀ p ∈ S s ∩ W, W ∈ 𝓝[X] p) (hinf : (S s ∩ W).Infinite) :
    Tendsto (fun n => (s n).volumeOn W) atTop atTop := by
  obtain ⟨c, hc, hcount⟩ := cv.count_blowup
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (b / c)
  filter_upwards [hcount W hW hopen m (by rw [hinf.encard_eq]; exact le_top)] with n hn
  exact ((div_lt_iff₀ hc).mp hm).le.trans hn

/-- **开集内面积有界时爆破点有限**

在上述圆盘弱解列与系数收敛条件下，对任意开集 $`W\subseteq\mathbb C`，
若 $`\sup_n V_n(W)<\infty`，则 $`S\cap W` 有限。 -/
theorem S_inter_finite_of_bounded (cv : Converges s K h) (hW : IsOpen W)
    (hb : BddAbove (range fun n => (s n).volumeOn W)) : (S s ∩ W).Finite := by
  by_contra hinf
  exact not_bddAbove_of_tendsto_atTop (volume_diverges_of_infinite cv hW.measurableSet
    (fun _ hp => mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hp.2)) hinf) hb

/-- **总面积有界时爆破集有限**

在上述圆盘弱解列与系数收敛条件下，若 $`\sup_n V_n(X)<\infty`，则 $`S` 有限。 -/
theorem S_finite_of_bounded (cv : Converges s K h)
    (hb : BddAbove (range fun n => (s n).volumeOn X)) : (S s).Finite := by
  by_contra hinf
  have heq : S s ∩ X = S s := inter_eq_self_of_subset_left (fun _ hx => hx.1)
  have hi : (S s ∩ X).Infinite := by rwa [heq]
  exact not_bddAbove_of_tendsto_atTop (volume_diverges_of_infinite cv measurableSet_closedBall
    (fun _ _ => self_mem_nhdsWithin) hi) hb

end GeometricAnalysis.NegativeLiouville
end
