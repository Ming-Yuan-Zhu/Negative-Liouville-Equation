module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskHarmonic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

set_option doc.verso true

/-!
# 圆盘零边值 Poisson 问题的紧解算子

记 $`D=B_1(0)\subset\mathbb C,\ X=\overline D,\ Y=\partial D`。
在 $`C(X,\mathbb R)` 上取一致范数，闭盘上的函数在盘外取圆心值。
-/

public noncomputable section
open Filter Metric Set InnerProductSpace MeasureTheory ContinuousLinearMap
open scoped Laplacian Distributions
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **圆盘零边值 Poisson 解算子的紧性**　存在紧连续线性算子
$`A:C(X,\mathbb R)\to C(X,\mathbb R)`，使得每个 $`f\in C(X,\mathbb R)` 都满足
$`Af=0` 于 $`Y` 且 $`\Delta(Af)=f` 于 $`D` 的分布意义下，即对任意
$`\varphi\in C_c^\infty(D)` 有 $`\int_D Af\,\Delta\varphi=\int_D f\varphi`。 -/
theorem exists_linear_dirichlet :
    ∃ A : DiskFunction →L[ℝ] DiskFunction, IsCompactOperator A ∧
      ∀ f : DiskFunction, (∀ x ∈ Y, diskExtension (A f) x = 0) ∧
        InteriorWeak (diskExtension (A f)) (fun x ↦ -(diskExtension f x)) := by
  obtain ⟨P,hP⟩ := exists_harmonic_projection
  let L : DiskFunction →L[ℝ] Lp ℝ 4 area :=
    area_source.pullbackLp ∘L ContinuousMap.toLp 4 _ ℝ
  let U : DiskFunction →L[ℝ] Data := L.prod 0
  let B := TC ∘L U
  let A := (P - ContinuousLinearMap.id ℝ DiskFunction) ∘L B
  refine ⟨A,(TC_compact.comp_clm U).clm_comp (P - ContinuousLinearMap.id ℝ DiskFunction),?_⟩
  intro f
  have hB : InteriorWeak (diskExtension (B f)) (diskExtension f) := by
    refine interiorWeak_of_representation (u := U f) ?_ ?_
    · change TC (U f) = constantDisk (boundaryMean (TC (U f))) + TC (U f)
      rw [boundaryMean_TC,map_zero,zero_add]
    · have hm := measurable_diskValue
      refine (Lp.coeFn_compMeasurePreserving _ (show MeasurePreserving diskValue
        area (area.map diskValue) from ⟨hm, rfl⟩)).trans ?_
      exact ae_of_ae_map hm.aemeasurable
        (ContinuousMap.coeFn_toLp (p := 4) (𝕜 := ℝ) (area.map diskValue) f)
  have he (x : ℂ) : diskExtension (A f) x =
      diskExtension (P (B f)) x - diskExtension (B f) x := rfl
  refine ⟨fun x hx ↦ by rw [he,(hP (B f)).1 hx,sub_self],?_⟩
  intro φ
  have hi (u : DiskFunction) : Integrable (fun x ↦ Δ (φ : ℂ → ℝ) x * diskExtension u x) :=
    φ.integrable_laplacian_smul le_top
      (((continuousOn_diskExtension u).mono ball_subset_closedBall).locallyIntegrableOn
        measurableSet_ball)
  have hp : (∫ x, Δ (φ : ℂ → ℝ) x * diskExtension (P (B f)) x) = 0 :=
    (hP (B f)).2.1.integral_laplacian_smul_eq_zero (Ω := unitOpen) φ
  simp only [he,mul_sub,neg_neg]
  rw [integral_sub (hi _) (hi _),hp,hB φ,zero_sub]
  simp only [mul_neg, integral_neg, neg_neg]

end GeometricAnalysis.NegativeLiouville
end
