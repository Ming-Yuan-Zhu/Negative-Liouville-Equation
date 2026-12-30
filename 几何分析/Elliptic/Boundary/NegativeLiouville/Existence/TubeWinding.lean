module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TubeExpansion
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingContinuation

set_option doc.verso true

/-!
# 管状邻域的绕数延拓
-/

public noncomputable section
open Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "E" => V × ℂ

/-- **管状邻域中的非零绕数与终点不动点**　设 $`V` 为实赋范空间，
$`E=V\times\mathbb C`，$`U=\{(z,y)\in\mathbb C\times E:|z|<1,\|y\|<1\}`，
$`a,C>0`，$`M:\mathbb C\to\mathbb C` 满足 $`\operatorname{wind}_Y M\ne0`。
设 $`W:\mathbb C\to E` 在 $`X` 上满足 $`\|W\|\le C-1` 且在 $`Y` 上满足
$`W_2=aM`。设 $`K:(0,1]\times\overline U\to\mathbb C\times E` 连续，
在 $`[s,1]\times\overline U` 的像对每个 $`s\in(0,1]` 相对紧，
且对 $`0<t\le1`，$`K_t` 在 $`\partial U` 无不动点。
若恒有 $`K_1(t,z,y)=z+(K_2(t,z,y))_2` 且 $`K_2(t,z,y)` 当 $`t\downarrow0`
时在 $`\overline U` 上一致趋于 $`-W(z)/C`，则存在 $`x\in U` 使 $`K(1,x)=x`。 -/
theorem tube_winding {K : ℝ → ℂ × E → ℂ × E} {M : ℂ → ℂ} {W : ℂ → E} {C a : ℝ}
    (ha : 0 < a) (hc : 0 < C) (hw : boundaryWinding M ≠ 0)
    (hb : ∀ z ∈ X, ‖W z‖ ≤ C-1) (hm : ∀ z ∈ Y, (W z).2 = a • M z)
    (hk : ContinuousOn (Function.uncurry K) (Ioc 0 1 ×ˢ closedBall 0 1))
    (hcomp : ∀ s ∈ Ioc (0 : ℝ) 1,
      IsCompact (closure (Function.uncurry K '' (Icc s 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (he : ∀ t, ∀ z y, (K t (z,y)).1 = z + (K t (z,y)).2.2)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ X, ∀ y ∈ closedBall (0:E) 1,
      ‖(K t (z,y)).2 + C⁻¹ • W z‖ < ε) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  have hca := div_pos hc ha
  refine exists_fixedPoint_of_winding_asymptotics (b := fun _ _ ↦ C/a) hw hk hcomp hn
    (Eventually.of_forall fun _ _ _ ↦ hca) ?_ ?_
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hu (ε/(C/a)) (div_pos hε hca)] with t h
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    have h₂ := h z (sphere_subset_closedBall hz) y hy
    have hs : ‖(K t (z,y)).2.2 + C⁻¹ • (W z).2‖ < ε/(C/a) :=
      (le_max_right _ _).trans_lt h₂
    have h₁ := (lt_div_iff₀' hca).mp hs
    rw [← Real.norm_of_nonneg hca.le,← norm_smul,smul_add,hm z hz,smul_smul,smul_smul,
      show C/a*C⁻¹*a = 1 by field_simp,one_smul] at h₁
    change dist (M z) ((C/a) • (z - (K t (z,y)).1)) < ε
    rw [he,show z - (z + (K t (z,y)).2.2) = -(K t (z,y)).2.2 by abel,
      smul_neg,dist_eq_norm,sub_neg_eq_add,add_comm]
    exact h₁
  filter_upwards [hu C⁻¹ (inv_pos.mpr hc)] with t h z hz y hy
  have hs := h z hz y (sphere_subset_closedBall hy)
  have hb' := mul_le_mul_of_nonneg_left (hb z hz) (inv_pos.mpr hc).le
  have ht := norm_sub_le ((K t (z,y)).2 + C⁻¹ • W z) (C⁻¹ • W z)
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le] at ht
  rw [mul_sub,inv_mul_cancel₀ hc.ne',mul_one] at hb'
  linarith only [ht,hs,hb']

end GeometricAnalysis.NegativeLiouville
end
