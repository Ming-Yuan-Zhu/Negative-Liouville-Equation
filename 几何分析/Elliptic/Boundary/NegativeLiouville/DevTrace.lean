module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars

set_option doc.verso true

/-!
# 负曲率开盘展开映射到去点闭盘的延拓

记 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，$`Y=\partial D`。
-/

public noncomputable section
open Real Filter Metric Set InnerProductSpace
open scoped Topology NNReal
namespace GeometricAnalysis.NegativeLiouville

/-- **导数有局部控制时的去点闭盘延拓**

设 $`E` 是实 Banach 空间，$`q\in Y`，$`b:\mathbb C\to\mathbb R` 在
$`X\setminus\{q\}` 上连续。若 $`f:\mathbb C\to E` 在 $`D` 内可微，
且 $`\|Df\|\le b` 于 $`D`，则从 $`D` 内取极限给出
$`X\setminus\{q\}` 上的连续且局部 Lipschitz 延拓。 -/
theorem devTrace_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℂ → E} {q : ℂ} {b : Scalar} (hq : q ∈ Y)
    (hb : ContinuousOn b (X \ {q}))
    (hf : ∀ z ∈ ball (0:ℂ) 1, DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ b z) :
    let G := extendFrom (ball (0:ℂ) 1) f
    ContinuousOn G (X \ {q}) ∧ EqOn G f (ball (0:ℂ) 1) ∧
    LocallyLipschitzOn (X \ {q}) G := by
  intro G
  let D := ball (0:ℂ) 1
  let S := X \ {q}
  have hcl : closure D = X := closure_ball _ one_ne_zero
  have hds : D ⊆ S := by
    intro z hz
    refine ⟨ball_subset_closedBall hz,?_⟩
    rintro (rfl : z = q)
    exact (mem_ball.mp hz).ne (mem_sphere.mp hq)
  have hsd : S ⊆ closure D := by rw [hcl]; exact sdiff_subset
  have he : EqOn G f D := fun _ hz ↦ extendFrom_extends
    (fun x hx ↦ (hf x hx).1.continuousAt.continuousWithinAt) _ hz
  have hl (x : ℂ) (hx : x ∈ S) :
      ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧ closure (ball x r ∩ D) ⊆ S ∧
        LipschitzOnWith K f (ball x r ∩ D) := by
    have hnear : ∀ᶠ z in 𝓝[S] x, b z < b x + 1 :=
      (hb x hx).tendsto.eventually_lt_const (lt_add_one _)
    obtain ⟨d,hd,hbound⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let r := min d (dist q x / 2)
    have hr : 0 < r := lt_min hd (half_pos (dist_pos.mpr (Ne.symm hx.2)))
    refine ⟨r,(b x + 1).toNNReal,hr,?_,?_⟩
    · intro z hz
      obtain ⟨h₁,h₂⟩ := closure_inter_subset_inter_closure _ _ hz
      refine ⟨hcl.le h₂,?_⟩
      rintro (rfl : z = q)
      have hq' := mem_closedBall.mp (closure_ball_subset_closedBall h₁)
      exact (half_lt_self (dist_pos.mpr (Ne.symm hx.2))).not_ge (hq'.trans (min_le_right _ _))
    have hcv : Convex ℝ (ball x r ∩ D) := (convex_ball x r).inter (convex_ball _ _)
    refine hcv.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_
    · exact fun z hz ↦ (hf z hz.2).1
    intro z hz
    have hu : b z < b x + 1 :=
      hbound ⟨ball_subset_ball (min_le_left _ _) hz.1,hds hz.2⟩
    exact NNReal.coe_le_coe.mp (((hf z hz.2).2.trans hu.le).trans (Real.le_coe_toNNReal _))
  have hc : ContinuousOn G S := by
    apply continuousOn_extendFrom hsd
    intro x hx
    obtain ⟨r,K,hr,_,hL⟩ := hl x hx
    have := mem_closure_iff_nhdsWithin_neBot.mp (hsd hx)
    apply cauchy_map_iff_exists_tendsto.mp
    refine (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hL.uniformContinuousOn
      (le_principal_iff.mpr ?_)
    rw [inter_comm]
    exact inter_mem_nhdsWithin D (ball_mem_nhds _ hr)
  refine ⟨hc,he,?_⟩
  intro x hx
  obtain ⟨r,K,hr,hsub,hL⟩ := hl x hx
  have hg : LipschitzOnWith K G (ball x r ∩ D) := by
    intro a ha b hb'
    rw [he ha.2,he hb'.2]
    exact hL ha hb'
  refine ⟨K,ball x r ∩ S,?_,?_⟩
  · rw [inter_comm]
    exact inter_mem_nhdsWithin S (ball_mem_nhds _ hr)
  exact (hg.closure (hc.mono hsub)).mono
    ((inter_subset_inter_right _ hsd).trans isOpen_ball.inter_closure)

/-- **双曲度量恒等式的微分估计**　给定 $`\kappa>0,\ a\in\mathbb R`，
若 $`F:\mathbb C\to\mathbb C` 在 $`z\in\mathbb C` 复可微且满足
$`|F(z)|<1,\ \kappa e^a=4|F'(z)|^2/(1-|F(z)|^2)^2`，
则 $`F,\log(1-|F|^2)` 在 $`z` 实可微且两者的微分范数均不超过
$`\sqrt{\kappa e^a}`。 -/
theorem devTrace_bound {κ a : ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hk : 0 < κ) (hf : DifferentiableAt ℂ F z)
    (hb : ‖F z‖ < 1) (hm : κ * exp a = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) :
    (DifferentiableAt ℝ F z ∧ ‖fderiv ℝ F z‖ ≤ √(κ * exp a)) ∧
    let L := fun x ↦ log (1 - ‖F x‖^2)
    DifferentiableAt ℝ L z ∧ ‖fderiv ℝ L z‖ ≤ √(κ * exp a) := by
  have hd : 0 < 1-‖F z‖^2 := by nlinarith [norm_nonneg (F z)]
  have he : √(κ * exp a) * (1-‖F z‖^2) = 2*‖deriv F z‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),mul_pow]
    linarith only [(eq_div_iff (by positivity : (1-‖F z‖^2)^2 ≠ 0)).mp hm]
  have hu : ‖deriv F z‖ ≤ √(κ * exp a) := by
    have ht := mul_le_of_le_one_right (sqrt_nonneg (κ * exp a)) (sub_le_self 1 (sq_nonneg ‖F z‖))
    linarith [norm_nonneg (deriv F z)]
  have hF := hf.restrictScalars ℝ
  have hj (w : ℂ) : ‖fderiv ℝ F z w‖ = ‖deriv F z‖ * ‖w‖ := by
    rw [hf.fderiv_restrictScalars_eq_smul_deriv ℝ,norm_smul,mul_comm]
  have hL := (hF.hasFDerivAt.norm_sq.const_sub 1).log hd.ne'
  refine ⟨⟨hF,?_⟩,hL.differentiableAt,?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
      (hj w).trans_le (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  rw [hL.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖(1-‖F z‖^2)⁻¹ * -((2:ℕ) • inner ℝ (F z) (fderiv ℝ F z w))‖ ≤ _
  rw [nsmul_eq_mul,Nat.cast_ofNat,norm_mul,norm_neg,norm_inv,Real.norm_of_nonneg hd.le,
    inv_mul_le_iff₀ hd,norm_mul,Real.norm_of_nonneg zero_le_two,Real.norm_eq_abs,
    ← mul_assoc,mul_comm (1-‖F z‖^2),he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hj]
  exact mul_le_of_le_one_left (by positivity) hb.le

variable {q : ℂ} {κ : ℝ} {v : Scalar} {F : ℂ → ℂ}

/-- **开盘展开映射及其双曲因子的局部 Lipschitz 延拓**

取 $`q\in Y,\ \kappa>0`。设 $`v:\mathbb C\to\mathbb R` 在
$`X\setminus\{q\}` 上连续，$`F:\mathbb C\to\mathbb C` 在 $`D` 全纯且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。
令 $`G` 为从 $`D` 内取极限得到的延拓。则 $`G=F` 于 $`D`，
$`G` 在 $`X\setminus\{q\}` 上连续且 $`|G|<1`，并且
$`G` 和 $`\log(1-|G|^2)` 在该集合上局部 Lipschitz。 -/
theorem extend_disk_metric_lipschitz (hq : q ∈ Y) (hk : 0 < κ)
    (hv : ContinuousOn v (X \ {q})) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) :
    let G := extendFrom (ball (0:ℂ) 1) F
    ContinuousOn G (X \ {q}) ∧ EqOn G F (ball (0:ℂ) 1) ∧ (∀ z ∈ X, z ≠ q → ‖G z‖ < 1) ∧
      LocallyLipschitzOn (X \ {q}) G ∧
      LocallyLipschitzOn (X \ {q}) (fun z ↦ log (1 - ‖G z‖^2)) := by
  intro G
  let D := ball (0:ℂ) 1
  let S := X \ {q}
  let L := extendFrom D (fun z ↦ log (1 - ‖F z‖^2))
  have hds : D ⊆ S := by
    intro z hz
    refine ⟨ball_subset_closedBall hz,?_⟩
    rintro (rfl : z = q)
    exact (mem_ball.mp hz).ne (mem_sphere.mp hq)
  have hsd : S ⊆ closure D := by
    rw [show closure D = X from closure_ball _ one_ne_zero]
    exact sdiff_subset
  have h (x : ℂ) (hx : x ∈ D) :=
    devTrace_bound hk (hf x hx).differentiableAt (hm x hx).1 (hm x hx).2
  have hb : ContinuousOn (fun z ↦ √(κ * exp (v z))) S := (continuousOn_const.mul hv.rexp).sqrt
  obtain ⟨hG,he,hl⟩ := devTrace_extend (f := F) hq hb fun z hz ↦ (h z hz).1
  obtain ⟨hL,he',hl'⟩ := devTrace_extend (f := fun z ↦ log (1 - ‖F z‖^2)) hq hb
    fun z hz ↦ (h z hz).2
  have hpos : EqOn (fun z ↦ exp (L z)) (fun z ↦ 1-‖G z‖^2) S := by
    refine EqOn.of_subset_closure ?_ hL.rexp (continuousOn_const.sub (hG.norm.pow 2)) hds hsd
    intro z hz
    change exp (L z) = 1 - ‖G z‖^2
    have h₁ : L z = log (1 - ‖F z‖^2) := he' hz
    rw [h₁,show G z = F z from he hz,exp_log (by nlinarith [(hm z hz).1,norm_nonneg (F z)])]
  refine ⟨hG,he,?_,hl,?_⟩
  · intro z hz hn
    have ht : 0 < 1-‖G z‖^2 := (exp_pos (L z)).trans_eq (hpos ⟨hz,hn⟩)
    nlinarith
  intro z hz
  obtain ⟨K,T,hT,hk'⟩ := hl' hz
  refine ⟨K,T ∩ S,inter_mem hT self_mem_nhdsWithin,?_⟩
  intro x hx y hy
  have heq (a : ℂ) (ha : a ∈ S) : log (1-‖G a‖^2) = L a := by
    rw [← show exp (L a) = 1-‖G a‖^2 from hpos ha,log_exp]
  dsimp only
  rw [heq _ hx.2,heq _ hy.2]
  exact hk' hx.1 hy.1

/-- **开盘展开映射到去点闭盘的连续延拓及严格模界**

取 $`q\in Y,\ \kappa>0`，设 $`v:\mathbb C\to\mathbb R` 在
$`X\setminus\{q\}` 上连续，$`F:\mathbb C\to\mathbb C` 在 $`D` 全纯且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。则存在
$`G:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 上连续且 $`|G|<1`，
并满足 $`G=F` 于 $`D`。 -/
theorem extend_disk_metric (hq : q ∈ Y) (hk : 0 < κ)
    (hv : ContinuousOn v (X \ {q})) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) :
    ∃ G : ℂ → ℂ, ContinuousOn G (X \ {q}) ∧ EqOn G F (ball (0:ℂ) 1) ∧
      ∀ z ∈ X, z ≠ q → ‖G z‖ < 1 := by
  obtain ⟨hG,he,hb,_⟩ := extend_disk_metric_lipschitz hq hk hv hf hm
  exact ⟨_,hG,he,hb⟩

end GeometricAnalysis.NegativeLiouville
end
