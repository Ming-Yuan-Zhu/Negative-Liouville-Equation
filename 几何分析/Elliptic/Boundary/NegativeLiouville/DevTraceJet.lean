module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevTrace
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 开盘展开映射的一阶和二阶导数延拓

记 $`D=B_1(0)\subset\mathbb C`，$`X=\overline D`，$`Y=\partial D`。
对实函数 $`v`，$`P_v=(v_x-i v_y)/2` 表示相对于闭盘的 Wirtinger 导数。
-/

public noncomputable section
open Real Filter Metric Set InnerProductSpace
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.NegativeLiouville

@[expose] def devSlope (v : Scalar) (z : ℂ) :=
  ((fderivWithin ℝ v X z 1 : ℂ) - Complex.I * (fderivWithin ℝ v X z Complex.I : ℂ))/2

variable {q z : ℂ} {κ : ℝ} {v : Scalar} {F G J : ℂ → ℂ}

/-- **开盘导数在去点闭盘上的连续延拓给出相对复导数**

令 $`q\in Y`，$`G,J:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 上连续。
设 $`G` 在 $`D` 上全纯且 $`G'=J`。则对每个 $`z\in X\setminus\{q\}`，
$`G` 相对于 $`X` 的复导数为 $`J(z)`。 -/
theorem devTrace_deriv (hq : q ∈ Y) (hG : ContinuousOn G (X \ {q}))
    (hJ : ContinuousOn J (X \ {q})) (hd : ∀ z ∈ ball (0:ℂ) 1, HasDerivAt G (J z) z)
    (hz : z ∈ X) (hne : z ≠ q) : HasDerivWithinAt G (J z) X z := by
  let D := ball (0:ℂ) 1
  let r := dist q z / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne.symm)
  let V := ball z r ∩ D
  have hoc : IsOpen V := isOpen_ball.inter isOpen_ball
  have hcv : Convex ℝ V := (convex_ball z r).inter (convex_ball _ _)
  have hs : closure V ⊆ X \ {q} := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := closure_inter_subset_inter_closure (ball z r) D hx
    refine ⟨closure_ball_subset_closedBall h₂,?_⟩
    rintro (rfl : x = q)
    exact (half_lt_self (dist_pos.mpr hne.symm)).not_ge
      (mem_closedBall.mp (closure_ball_subset_closedBall h₁))
  have hz' : z ∈ X \ {q} := ⟨hz,hne⟩
  have hv : V ⊆ X \ {q} := subset_closure.trans hs
  have hh : HasFDerivWithinAt G (ContinuousLinearMap.mul ℝ ℂ (J z)) (closure V) z := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun x hx ↦ ((hd x hx.2).differentiableAt.restrictScalars ℝ).differentiableWithinAt)
        hcv hoc (fun x hx ↦ (hG x (hs hx)).mono hv) ?_
    refine ((ContinuousLinearMap.mul ℝ ℂ).continuous.continuousAt.tendsto.comp
      ((hJ z hz').mono hv).tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [((hd x hx.2).hasFDerivAt.restrictScalars ℝ).fderiv]
    ext1 w
    exact mul_comm _ _
  have he : HasFDerivWithinAt G (ContinuousLinearMap.mul ℂ ℂ (J z)) (closure V) z :=
    hh.of_restrictScalars ℝ rfl
  have ht := he.hasDerivWithinAt
  rw [ContinuousLinearMap.mul_apply',mul_one] at ht
  apply ht.mono_of_mem_nhdsWithin
  rw [Metric.mem_nhdsWithin_iff]
  refine ⟨r,hr,?_⟩
  rw [← show closure D = X from closure_ball _ one_ne_zero]
  exact isOpen_ball.inter_closure

/-- **双曲度量恒等式的方向导数**　设 $`\kappa>0`，
$`F:\mathbb C\to\mathbb C` 在 $`D` 上全纯，且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。
若 $`v:\mathbb C\to\mathbb R` 在 $`z\in D` 可微，则对所有 $`a\in\mathbb C` 有
$`2\Re(aF''/F')=Dv[a]-4\Re(\bar F aF')/(1-|F|^2)` 于 $`z`。 -/
theorem devTrace_direction (hk : 0 < κ) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2)
    (hz : z ∈ ball (0:ℂ) 1) (hv : DifferentiableAt ℝ v z) (a : ℂ) :
    2 * (a * deriv (deriv F) z / deriv F z).re =
      fderivWithin ℝ v X z a - 4 * (conj (F z) * a * deriv F z).re / (1-‖F z‖^2) := by
  have hd (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) : 0 < 1 - ‖F x‖^2 := by
    nlinarith [(hm x hx).1,norm_nonneg (F x)]
  have he : (fun x ↦ log (‖deriv F x‖^2)) =ᶠ[𝓝 z]
      fun x ↦ log (κ/4) + v x + 2 * log (1 - ‖F x‖^2) := by
    filter_upwards [isOpen_ball.eventually_mem hz] with x hx
    have hu := (eq_div_iff (pow_ne_zero _ (hd x hx).ne')).mp (hm x hx).2
    rw [show ‖deriv F x‖^2 = κ/4 * exp (v x) * (1-‖F x‖^2)^2 by linarith only [hu],
      log_mul (by positivity) (pow_ne_zero _ (hd x hx).ne'),
      log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,Nat.cast_ofNat]
  have hn : ‖deriv F z‖^2 ≠ 0 := by
    intro h
    have hh := (hm z hz).2
    rw [h,mul_zero,zero_div] at hh
    exact (mul_pos hk (exp_pos _)).ne' hh
  have h₁ := (hf z hz).differentiableAt.restrictScalars ℝ
  have h₂ := (hf z hz).deriv.differentiableAt.restrictScalars ℝ
  have ht := (he.fderiv_eq (𝕜 := ℝ))
  rw [(h₂.hasFDerivAt.norm_sq.log hn).fderiv,
    ((hv.hasFDerivAt.const_add (log (κ/4))).fun_add
      (((h₁.hasFDerivAt.norm_sq.const_sub 1).log (hd z hz).ne').const_mul 2)).fderiv] at ht
  have h := DFunLike.congr_fun ht a
  change (‖deriv F z‖^2)⁻¹ * ((2:ℕ) • inner ℝ (deriv F z) (fderiv ℝ (deriv F) z a)) =
    fderiv ℝ v z a + 2 * ((1-‖F z‖^2)⁻¹ * -((2:ℕ) • inner ℝ (F z) (fderiv ℝ F z a))) at h
  rw [(hf z hz).differentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ,
    (hf z hz).deriv.differentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Complex.inner,
    Complex.inner,mul_comm (a * deriv F z) (conj (F z)),← mul_assoc (conj (F z))] at h
  have hdiv (b c : ℂ) : (b / c).re = (b * conj c).re / ‖c‖^2 := by
    rw [Complex.div_re,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [hdiv,fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz)
    ball_subset_closedBall)]
  linear_combination h

/-- **开盘展开映射的二阶导数公式**　取 $`\kappa>0`，
设 $`F:\mathbb C\to\mathbb C` 在 $`D` 上全纯，且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。
若 $`v:\mathbb C\to\mathbb R` 在 $`z\in D` 可微，则在该点有
$`F''=F'(P_v-2\bar F F'/(1-|F|^2))`。 -/
theorem devTrace_second (hk : 0 < κ) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2)
    (hz : z ∈ ball (0:ℂ) 1) (hv : DifferentiableAt ℝ v z) :
    deriv (deriv F) z = deriv F z *
      (devSlope v z - 2 * (conj (F z) * deriv F z) / ((1-‖F z‖^2:ℝ):ℂ)) := by
  have h₁ := devTrace_direction hk hf hm hz hv 1
  have h₂ := devTrace_direction hk hf hm hz hv Complex.I
  have hne : deriv F z ≠ 0 := by
    intro h
    have h' := (hm z hz).2
    simp [h] at h'
    exact hk.ne h'.symm
  rw [one_mul,mul_one] at h₁
  rw [mul_div_assoc,Complex.I_mul_re,mul_comm (conj (F z)) Complex.I,mul_assoc Complex.I,
    Complex.I_mul_re] at h₂
  rw [mul_comm (deriv F z),← div_eq_iff hne]
  let p := conj (F z) * deriv F z
  change _ = devSlope v z - 2 * p / ((1-‖F z‖^2:ℝ):ℂ)
  apply Complex.ext
  · rw [Complex.sub_re,Complex.div_ofReal_re,two_mul p,Complex.add_re,devSlope]
    simp only [Complex.div_ofNat_re,Complex.sub_re,Complex.I_mul_re,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,sub_zero]
    unfold p
    linear_combination h₁ / 2
  · rw [Complex.sub_im,Complex.div_ofReal_im,two_mul p,Complex.add_im,devSlope]
    simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.I_mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_sub]
    unfold p
    linear_combination -h₂ / 2

/-- **开盘展开映射二阶导数的范数界**　取 $`\kappa>0`，
设 $`F:\mathbb C\to\mathbb C` 在 $`D` 上全纯，且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。
若 $`v:\mathbb C\to\mathbb R` 在 $`z\in D` 可微，则在该点有
$`\|D F'\|\le\sqrt{\kappa e^v}(|P_v|+\sqrt{\kappa e^v})`。 -/
theorem devTrace_second_bound (hk : 0 < κ) (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2)
    (hz : z ∈ ball (0:ℂ) 1) (hv : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ (deriv F) z‖ ≤ √(κ*exp (v z)) * (‖devSlope v z‖ + √(κ*exp (v z))) := by
  let M := √(κ*exp (v z))
  have hp : 0 ≤ M := sqrt_nonneg _
  have hd : 0 < 1-‖F z‖^2 := by nlinarith [(hm z hz).1,norm_nonneg (F z)]
  have he : M * (1-‖F z‖^2) = 2*‖deriv F z‖ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    unfold M
    rw [mul_pow,sq_sqrt (by positivity),mul_pow]
    linarith only [(eq_div_iff (by positivity : (1-‖F z‖^2)^2 ≠ 0)).mp (hm z hz).2]
  have hu : ‖deriv F z‖ ≤ M := by
    have ht := mul_le_of_le_one_right hp (sub_le_self 1 (sq_nonneg ‖F z‖))
    linarith [norm_nonneg (deriv F z)]
  have hd₂ : ‖deriv (deriv F) z‖ ≤ M * (‖devSlope v z‖ + M) := by
    rw [devTrace_second hk hf hm hz hv,norm_mul]
    refine mul_le_mul hu ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) (norm_nonneg _) hp
    rw [norm_div,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg hd.le,Complex.norm_ofNat,div_le_iff₀ hd,he]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hm z hz).1.le)
      zero_le_two
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  rw [(hf z hz).deriv.differentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ,norm_smul,
    mul_comm ‖a‖]
  exact mul_le_mul_of_nonneg_right hd₂ (norm_nonneg _)

/-- **双曲度量的开盘展开映射具有连续到边界的二阶导数**

取 $`q\in Y,\ \kappa>0`，设 $`v:\mathbb C\to\mathbb R` 在
$`X\setminus\{q\}` 各点相对于 $`X` 为 $`C^1`，
$`F:\mathbb C\to\mathbb C` 在 $`D` 全纯且
$`|F|<1,\ \kappa e^v=4|F'|^2/(1-|F|^2)^2` 于 $`D`。
则存在 $`G,J,L:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 上连续，
$`G=F` 于 $`D`，且每个 $`z\in X\setminus\{q\}` 均满足
$`|G|<1,\ \kappa e^v=4|J|^2/(1-|G|^2)^2`，相对于 $`X` 有
$`G'=J,\ J'=L` 和
$`2\Re(zL/J)=Dv[z]-4\Re(\bar G zJ)/(1-|G|^2)`。 -/
theorem extend_disk_jet (hq : q ∈ Y) (hk : 0 < κ)
    (hv : ∀ z ∈ X, z ≠ q → ContDiffWithinAt ℝ 1 v X z)
    (hf : AnalyticOnNhd ℂ F (ball (0:ℂ) 1))
    (hm : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ < 1 ∧
      κ * exp (v z) = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2) :
    ∃ G J L : ℂ → ℂ, ContinuousOn G (X \ {q}) ∧ ContinuousOn J (X \ {q}) ∧
      ContinuousOn L (X \ {q}) ∧ EqOn G F (ball (0:ℂ) 1) ∧
      ∀ z ∈ X, z ≠ q → ‖G z‖ < 1 ∧ κ * exp (v z) = 4 * ‖J z‖^2 / (1-‖G z‖^2)^2 ∧
        HasDerivWithinAt G (J z) X z ∧ HasDerivWithinAt J (L z) X z ∧
        2 * (z * L z / J z).re = fderivWithin ℝ v X z z -
          4 * (conj (G z) * z * J z).re / (1-‖G z‖^2) := by
  let D := ball (0:ℂ) 1
  let S := X \ {q}
  have hds : D ⊆ S := by
    intro z hz
    refine ⟨ball_subset_closedBall hz,?_⟩
    rintro (rfl : z = q)
    exact (mem_ball.mp hz).ne (mem_sphere.mp hq)
  have hsd : S ⊆ closure D := by
    rw [show closure D = X from closure_ball _ one_ne_zero]
    exact sdiff_subset
  have hcv : ContinuousOn v S :=
    fun z hz ↦ (hv z hz.1 hz.2).continuousWithinAt.mono sdiff_subset
  have hdv (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℝ v z :=
    ((hv z (hds hz).1 (hds hz).2).differentiableWithinAt one_ne_zero).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hcd : ContinuousOn (fderivWithin ℝ v X) S := fun z hz ↦
    ((hv z hz.1 hz.2).continuousWithinAt_fderivWithin
      (TauCeti.uniqueDiffOn_closedBall _ zero_lt_one) one_ne_zero hz.1).mono sdiff_subset
  have hP : ContinuousOn (devSlope v) S :=
    ((hcd.clm_apply continuousOn_const).ofReal.sub
      (continuousOn_const.mul (hcd.clm_apply continuousOn_const).ofReal)).div_const _
  obtain ⟨G,hG,hgf,hb⟩ := extend_disk_metric hq hk hcv hf hm
  let M := fun x ↦ √(κ * exp (v x))
  have hM : ContinuousOn M S := (continuousOn_const.mul hcv.rexp).sqrt
  let J := extendFrom D (deriv F)
  have hj : ContinuousOn J S ∧ EqOn J (deriv F) D ∧ LocallyLipschitzOn S J :=
    devTrace_extend hq (hM.mul (hP.norm.add hM)) fun z hz ↦
      ⟨(hf z hz).deriv.differentiableAt.restrictScalars ℝ,
        devTrace_second_bound hk hf hm hz (hdv z hz)⟩
  obtain ⟨hJ,hjf,_⟩ := hj
  have hc : ContinuousOn (fun z ↦ 1-‖G z‖^2) S := continuousOn_const.sub (hG.norm.pow 2)
  have hp (z : ℂ) (hz : z ∈ S) : 0 < 1-‖G z‖^2 := by
    nlinarith [hb z hz.1 hz.2,norm_nonneg (G z)]
  let L := fun z ↦ J z * (devSlope v z - 2*(conj (G z)*J z)/((1-‖G z‖^2:ℝ):ℂ))
  have hL : ContinuousOn L S := hJ.mul (hP.sub ((continuousOn_const.mul
    (hG.conj.mul hJ)).div hc.ofReal (fun z hz ↦ Complex.ofReal_ne_zero.mpr (hp z hz).ne')))
  have hlf : EqOn L (deriv (deriv F)) D := by
    intro z hz
    unfold L
    rw [hgf hz,hjf hz,devTrace_second hk hf hm hz (hdv z hz)]
  have hm' : EqOn (fun z ↦ κ * exp (v z)) (fun z ↦ 4 * ‖J z‖^2 / (1-‖G z‖^2)^2) S := by
    refine EqOn.of_subset_closure ?_ (continuousOn_const.mul hcv.rexp)
      ((continuousOn_const.mul (hJ.norm.pow 2)).div (hc.pow 2)
        (fun z hz ↦ pow_ne_zero _ (hp z hz).ne')) hds hsd
    intro z hz
    dsimp only
    rw [hgf hz,hjf hz]
    exact (hm z hz).2
  have hn (z : ℂ) (hz : z ∈ S) : J z ≠ 0 := by
    intro he
    have ht := hm' hz
    simp [he] at ht
    exact hk.ne ht.symm
  have hdg (z : ℂ) (hz : z ∈ D) : HasDerivAt G (J z) z := by
    rw [hjf hz]
    exact (hf z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (isOpen_ball.eventually_mem hz |>.mono fun _ h ↦ hgf h)
  have hdj (z : ℂ) (hz : z ∈ D) : HasDerivAt J (L z) z := by
    rw [hlf hz]
    exact (hf z hz).deriv.differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (isOpen_ball.eventually_mem hz |>.mono fun _ h ↦ hjf h)
  have he : EqOn (fun z ↦ 2 * (z * L z / J z).re)
      (fun z ↦ fderivWithin ℝ v X z z - 4 * (conj (G z) * z * J z).re / (1-‖G z‖^2)) S := by
    refine EqOn.of_subset_closure ?_
      (continuousOn_const.mul (((continuousOn_id.mul hL).div hJ hn).re))
      ((hcd.clm_apply continuousOn_id).sub ((continuousOn_const.mul
        ((hG.conj.mul continuousOn_id).mul hJ).re).div hc (fun z hz ↦ (hp z hz).ne'))) hds hsd
    intro z hz
    dsimp only
    rw [hgf hz,hjf hz,hlf hz]
    exact devTrace_direction hk hf hm hz (hdv z hz) z
  exact ⟨G,J,L,hG,hJ,hL,hgf,fun z hz hne ↦ ⟨hb z hz hne,hm' ⟨hz,hne⟩,
    devTrace_deriv hq hG hJ hdg hz hne,devTrace_deriv hq hJ hL hdj hz hne,he ⟨hz,hne⟩⟩⟩

end GeometricAnalysis.NegativeLiouville
end
