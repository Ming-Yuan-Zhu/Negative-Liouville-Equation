module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Operator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option doc.verso true

/-!
# 紧算子的横向估计与圆盘的归一化
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **附加线性观测的紧算子估计**　设 $`E,V` 为实赋范空间，$`L:E\to E` 为紧线性算子，
$`J:E\to V` 为连续线性算子。若 $`Lv=v,Jv=0` 仅有零解，则存在
$`d>0` 使任意 $`v\in E` 满足 $`d\|v\|\le\|v-Lv\|+\|Jv\|`。 -/
theorem compact_slice_bound {L : E →L[ℝ] E} (hL : IsCompactOperator L)
    (J : E →L[ℝ] V) (hj : ∀ v, L v = v → J v = 0 → v = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ v : E, d * ‖v‖ ≤ ‖v - L v‖ + ‖J v‖ := by
  by_contra! h
  have hm (d : ℝ) (hd : 0 < d) :
      ∃ v : E, ‖v‖ = 1 ∧ ‖v - L v‖ + ‖J v‖ < d := by
    obtain ⟨v,hv⟩ := h d hd
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr (by intro he; simp [he] at hv)
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (norm_pos_iff.mp hp),?_⟩
    rw [map_smul,map_smul,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hp).le,← mul_add,inv_mul_lt_iff₀ hp,mul_comm]
    exact hv
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose v hv hb using fun n ↦ hm (d n) (hd n)
  have ht₁ : Tendsto (fun n ↦ v n - L (v n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hb n).le) ht
  have ht₂ : Tendsto (fun n ↦ J (v n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hb n).le) ht
  have hc := hL.isCompact_closure_image_closedBall 1
  obtain ⟨y,_,σ,hσ,hs⟩ := hc.tendsto_subseq (x := fun n ↦ L (v n))
    (fun n ↦ subset_closure ⟨v n,mem_closedBall_zero_iff.mpr (hv n).le,rfl⟩)
  have he : Tendsto (v ∘ σ) atTop (𝓝 y) := by
    simpa [Function.comp_def] using (ht₁.comp hσ.tendsto_atTop).add hs
  have hy := hj y (tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp he) hs)
    (tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp he) (ht₂.comp hσ.tendsto_atTop))
  have hn : ‖y‖ = 1 := tendsto_nhds_unique he.norm
    (tendsto_const_nhds.congr fun n ↦ (hv (σ n)).symm)
  simp [hy] at hn

/-- **非线性算子在归一化条件下的两点估计**　设 $`E,V` 为实赋范空间，
$`F:E\to E,P:E\to V` 在 $`x` 处严格可微，导数为 $`L,J`。
若 $`L` 紧且 $`Lv=v,Jv=0` 仅有零解，则存在 $`d>0`，当 $`u,v`
均充分靠近 $`x` 时有
$`d\|u-v\|\le\|(u-F(u))-(v-F(v))\|+\|P(u)-P(v)\|`。 -/
theorem compact_slice_local {L : E →L[ℝ] E} {J : E →L[ℝ] V} {F : E → E} {P : E → V}
    {x : E} (hF : HasStrictFDerivAt F L x) (hP : HasStrictFDerivAt P J x)
    (hL : IsCompactOperator L) (hj : ∀ v, L v = v → J v = 0 → v = 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : E × E in 𝓝 (x,x),
      d * ‖p.1-p.2‖ ≤ ‖(p.1-F p.1)-(p.2-F p.2)‖ + ‖P p.1-P p.2‖ := by
  obtain ⟨d,hd,h⟩ := compact_slice_bound hL J hj
  have he : 0 < d/4 := by positivity
  refine ⟨d/2,by positivity,?_⟩
  filter_upwards [hF.isLittleO.bound he,hP.isLittleO.bound he] with p hf hp
  have hu := norm_add_le ((p.1-F p.1)-(p.2-F p.2)) (F p.1-F p.2-L (p.1-p.2))
  rw [show (p.1-F p.1)-(p.2-F p.2)+(F p.1-F p.2-L (p.1-p.2)) =
    p.1-p.2-L (p.1-p.2) by abel] at hu
  have hv := norm_sub_le (P p.1-P p.2) (P p.1-P p.2-J (p.1-p.2))
  rw [sub_sub_cancel] at hv
  linarith only [hu,hv,hf,hp,h (p.1-p.2)]

/-- **反指数的对径差**　对 $`z\in X` 定义
$`P_z(u)=e^{-u(z)/2}-e^{-u(-z)/2}`。 -/
@[expose] def sliceValue (z : ℂ) (u : DiskFunction) :=
  exp (-diskExtension u z / 2) - exp (-diskExtension u (-z) / 2)

/-- **四点归一化映射**　对 $`u\in C(X)` 置 $`P(u)=(P_1(u),P_i(u))`。 -/
@[expose] def orbitSlice (u : DiskFunction) := (sliceValue 1 u,sliceValue Complex.I u)

/-- **反指数对径差的严格微分**　给定 $`u\in C(X), z\in X`，$`P_z` 在 $`u`
严格可微，其微分作用于 $`v` 为
$`-(e^{-u(z)/2}v(z)-e^{-u(-z)/2}v(-z))/2`。盘外取圆心值。 -/
theorem sliceValue_derivative (u : DiskFunction) (z : ℂ) :
    ∃ J : DiskFunction →L[ℝ] ℝ, HasStrictFDerivAt (sliceValue z) J u ∧
      ∀ v, J v = -(exp (-diskExtension u z / 2) * diskExtension v z -
        exp (-diskExtension u (-z) / 2) * diskExtension v (-z)) / 2 := by
  let L := fun y : ℂ ↦ (-1/2:ℝ) •
    (ContinuousMap.evalCLM ℝ (diskValue y) : DiskFunction →L[ℝ] ℝ)
  have h (y : ℂ) : HasStrictFDerivAt (fun v ↦ exp (-diskExtension v y / 2))
      (exp (-diskExtension u y / 2) • L y) u := by
    have he : (fun v ↦ -diskExtension v y / 2) = (L y : DiskFunction → ℝ) := by
      funext v
      change -diskExtension v y / 2 = (-1/2) * diskExtension v y
      ring
    have hL : HasStrictFDerivAt (fun v ↦ -diskExtension v y / 2) (L y) u := by
      rw [he]
      exact (L y).hasStrictFDerivAt
    exact hL.exp
  refine ⟨_,(h z).sub (h (-z)),fun v ↦ ?_⟩
  change exp (-diskExtension u z / 2) * ((-1/2) * diskExtension v z) -
    exp (-diskExtension u (-z) / 2) * ((-1/2) * diskExtension v (-z)) = _
  ring

/-- **四点归一化微分的核**　映射 $`P` 在每个 $`u\in C(X)` 严格可微，
$`DP(u)v=0` 当且仅当 $`e^{-u/2}v` 在 $`\pm1`、$`\pm i` 两组对径点分别等值。 -/
theorem orbitSlice_derivative (u : DiskFunction) :
    ∃ J : DiskFunction →L[ℝ] (ℝ × ℝ), HasStrictFDerivAt orbitSlice J u ∧
      ∀ v, J v = 0 ↔ ∀ z ∈ ({1,Complex.I} : Set ℂ),
        exp (-diskExtension u z / 2) * diskExtension v z =
          exp (-diskExtension u (-z) / 2) * diskExtension v (-z) := by
  obtain ⟨J,hJ,he⟩ := sliceValue_derivative u 1
  obtain ⟨Q,hQ,hf⟩ := sliceValue_derivative u Complex.I
  refine ⟨_,hJ.prodMk hQ,fun v ↦ ?_⟩
  change (J v,Q v) = ((0:ℝ),0) ↔ _
  simp only [Prod.mk.injEq,mem_insert_iff,mem_singleton_iff,forall_eq_or_imp,
    ↓forallImpEq,forall_const,he,hf,div_eq_zero_iff,neg_eq_zero,sub_eq_zero]
  norm_num

end GeometricAnalysis.NegativeLiouville
end

