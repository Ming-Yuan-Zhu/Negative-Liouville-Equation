module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelSolve
import «几何分析».DiskAnalysis.Auxiliary

set_option doc.verso true

/-!
# 横向线性化的 Fredholm 性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


open ContinuousLinearMap
local notation "𝓔" => DiskFunction × ℂ

/-- **增广线性化的紧扰动结构**　取 $`E=C(\overline D)\times\mathbb C`，设
$`A:E\to E` 有界实线性，第一分量为 $`v-Lv-Bb`，其中 $`L` 紧且
$`B:\mathbb C\to C(\overline D)` 有界实线性。则 $`I-A` 紧。 -/
theorem vertical_compact {A : 𝓔 →L[ℝ] 𝓔} {L : DiskFunction →L[ℝ] DiskFunction}
    {B : ℂ →L[ℝ] DiskFunction} (hL : IsCompactOperator L)
    (he : ∀ v b, (A (v,b)).1 = v - (L v + B b)) :
    IsCompactOperator (ContinuousLinearMap.id ℝ 𝓔 - A) := by
  let P := ContinuousLinearMap.fst ℝ DiskFunction ℂ
  let Q := ContinuousLinearMap.snd ℝ DiskFunction ℂ
  let i := inl ℝ DiskFunction ℂ
  let j := inr ℝ DiskFunction ℂ
  let S := L ∘L P + B ∘L Q
  let T := Q - Q ∘L A
  have hs : IsCompactOperator S := (hL.comp_clm P).add
    ((isCompactOperator_of_locallyCompactSpace_rng B).comp_clm Q)
  have ht := isCompactOperator_of_locallyCompactSpace_dom T
  have h : ContinuousLinearMap.id ℝ 𝓔 - A = i ∘L S + j ∘L T := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,b⟩
    apply Prod.ext
    · change v - (A (v,b)).1 = L v + B b + 0
      rw [he,sub_sub_cancel,add_zero]
    · change b - (A (v,b)).2 = 0 + (b - (A (v,b)).2)
      rw [zero_add]
  rw [h]
  exact (hs.clm_comp i).add (ht.clm_comp j)

/-- **横向偏导算子**　给定 $`D:\mathbb R\times E\to E` 有界实线性，
记 $`D_v y=D(0,y)`。 -/
@[expose] def verticalPart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ℝ × E →L[ℝ] E) : E →L[ℝ] E :=
  D ∘L inr ℝ ℝ E

/-- **横向逆的响应公式**　设 $`D:\mathbb R\times E\to E` 有界实线性，
$`D_v` 可逆。则 $`D(1,-D_v^{-1}D(1,0))=0`。 -/
theorem vertical_response {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℝ × E →L[ℝ] E} (hi : (verticalPart D).IsInvertible) :
    D (1,-(verticalPart D).inverse (D (1,0))) = 0 := by
  let y := (verticalPart D).inverse (D (1,0))
  have he : D (0,y) = D (1,0) := hi.self_apply_inverse _
  change D (1,-y) = 0
  rw [show ((1:ℝ),-y) = ((1:ℝ),(0:E)) - (0,y) by simp,map_sub,he,sub_self]

end GeometricAnalysis.NegativeLiouville
end

