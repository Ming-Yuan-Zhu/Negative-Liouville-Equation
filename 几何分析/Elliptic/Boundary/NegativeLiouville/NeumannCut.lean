module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option doc.verso true

/-!
# 圆盘上满足齐次 Neumann 条件的边界截断
-/

public noncomputable section
open Real Filter Metric Set InnerProductSpace
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {p : ℂ} {r : ℝ}

/-- **反演不变距离平方的法向导数**

对 $`p\in Y=\partial D`，函数 $`F(x)=|x-p|^2/(1+|x|^2)` 在复平面上为 $`C^2`，
且每个 $`x\in Y` 满足 $`\partial_\nu F(x)=0`。 -/
theorem neumann_gauge (hp : p ∈ Y) :
    let F := fun x : ℂ ↦ ‖x-p‖^2 / (1+‖x‖^2)
    ContDiff ℝ 2 F ∧ ∀ x ∈ Y, fderiv ℝ F x x = 0 := by
  intro F
  have hF : ContDiff ℝ 2 F := ((contDiff_id.sub contDiff_const).norm_sq ℝ).div
    (contDiff_const.add (contDiff_norm_sq ℝ)) (fun _ ↦ by positivity)
  refine ⟨hF, ?_⟩
  intro x hx
  have he : (fun z : ℂ ↦ F z * (1+‖z‖^2)) = (fun z : ℂ ↦ ‖z-p‖^2) := by
    ext z
    exact div_mul_cancel₀ _ (by positivity)
  have h := congrArg (fun f : Scalar ↦ fderiv ℝ f x x) he
  have h₁ := (hF.differentiable (by decide) x).hasFDerivAt.fun_mul
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1)
  have h₂ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq
  simp only [id_eq] at h₂
  change fderiv ℝ (fun z : ℂ ↦ F z * (1+‖z‖^2)) x x =
    fderiv ℝ (fun z : ℂ ↦ ‖z-p‖^2) x x at h
  rw [h₁.fderiv, h₂.fderiv] at h
  change ‖x-p‖^2 / (1+‖x‖^2) * ((2:ℕ) • inner ℝ x x) + (1+‖x‖^2) * fderiv ℝ F x x =
    (2:ℕ) • inner ℝ (x-p) x at h
  rw [norm_sub_sq_real,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm p x,
    mem_sphere_zero_iff_norm.mp hp, mem_sphere_zero_iff_norm.mp hx, two_smul, two_smul] at h
  norm_num at h
  linarith only [h]

/-- **满足齐次 Neumann 条件的边界平方截断**

若 $`p\in Y=\partial D`，$`r>0`，则存在 $`\chi,\eta\in C^2(\mathbb C,\mathbb R)`
满足 $`\eta=\chi^2`，$`0\le\chi\le 1` 于 $`X=\overline D`，
$`\partial_\nu\eta=0` 于 $`Y`，$`X\cap\operatorname{supp}\eta\subseteq B_r(p)`
（闭支集），$`\eta=0` 于 $`X\setminus B_r(p)`，
$`\eta=1` 于 $`X\cap\overline B_{r/4}(p)`。 -/
theorem neumann_cut (hp : p ∈ Y) (hr : 0 < r) :
    ∃ χ η : Scalar, ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 η ∧ η = (fun x ↦ χ x ^ 2) ∧
      (∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ Y, fderiv ℝ η x x = 0) ∧
      X ∩ tsupport η ⊆ ball p r ∧ (∀ x ∈ X, r ≤ dist x p → η x = 0) ∧
      (∀ x ∈ X, dist x p ≤ r/4 → η x = 1) := by
  let F := fun x : ℂ ↦ ‖x-p‖^2 / (1+‖x‖^2)
  let b : ContDiffBump (0 : ℝ) := ⟨(r/4)^2, r^2/4, by positivity, by nlinarith [sq_pos_of_pos hr]⟩
  let χ := b ∘ F
  let η := fun x ↦ χ x ^ 2
  obtain ⟨hF,hN⟩ := neumann_gauge hp
  have hχ : ContDiff ℝ 2 χ := b.contDiff.comp hF
  have hη : ContDiff ℝ 2 η := hχ.pow 2
  have hzero (x : ℂ) (hx : x ∈ X) (hd : r ≤ dist x p) : x ∉ tsupport η := by
    have h : b.rOut < F x := by
      change r^2/4 < ‖x-p‖^2 / (1+‖x‖^2)
      rw [dist_eq_norm] at hd
      refine (lt_div_iff₀ (by positivity : 0 < 1 + ‖x‖^2)).mpr ?_
      have hx' := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) (n := 2)
      nlinarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg r),
        sq_pos_of_pos hr, pow_le_pow_left₀ hr.le hd 2]
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuousAt_const.eventually_lt (hF.continuous.continuousAt) h] with y hy
    have he : χ y = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hy.le.trans (le_abs_self _))
    simp [η, he]
  refine ⟨χ,η,hχ,hη,rfl,fun _ _ ↦ ⟨b.nonneg,b.le_one⟩,?_,?_,?_,?_⟩
  · intro x hx
    let g : ℝ → ℝ := fun t ↦ b t ^ 2
    have hg : ContDiff ℝ 2 g := b.contDiff.pow 2
    change fderiv ℝ (g ∘ F) x x = 0
    rw [fderiv_comp x (hg.differentiable (by decide) _) (hF.differentiable (by decide) _),
      ContinuousLinearMap.comp_apply, hN x hx, map_zero]
  · exact fun x hx ↦ mem_ball.mpr (lt_of_not_ge fun hd ↦ hzero x hx.1 hd hx.2)
  · exact fun x hx hd ↦ image_eq_zero_of_notMem_tsupport (hzero x hx hd)
  · intro x _ hd
    have he : χ x = 1 := by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ F x by unfold F; positivity)]
      rw [dist_eq_norm] at hd
      exact (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    simp [η,he]

end GeometricAnalysis.NegativeLiouville
end
