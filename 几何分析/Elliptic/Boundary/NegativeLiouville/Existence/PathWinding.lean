module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathFamily
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Winding

set_option doc.verso true

/-!
# 保势路径上的边界绕数
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a s : ℝ}

/-- **开参数段保持绕数**　设 $`s>0`，$`\nabla\Phi` 于圆周的绕数非零。
若 $`\nabla\Phi_s=s\nabla\Phi` 于圆周，则 $`\nabla\Phi_s` 在圆周无零点且
其绕数等于 $`\nabla\Phi` 的绕数。 -/
theorem path_winding (hs : 0 < s) (hw : boundaryWinding (∇ (Phi K H)) ≠ 0)
    (he : ∀ x ∈ Y, ∇ (Phi (pathK c a K G s) (pathH c H s)) x = s • ∇ (Phi K H) x) :
    (∀ x ∈ Y, ∇ (Phi (pathK c a K G s) (pathH c H s)) x ≠ 0) ∧
    boundaryWinding (∇ (Phi (pathK c a K G s) (pathH c H s))) =
      boundaryWinding (∇ (Phi K H)) := by
  obtain ⟨hc,hn⟩ := boundaryWinding_regular hw
  refine ⟨fun x hx ↦ ?_,?_⟩
  · rw [he x hx]
    exact smul_ne_zero hs.ne' (hn x hx)
  · exact (boundaryWinding_congr (W := fun x ↦ s • ∇ (Phi K H) x)
      (fun x hx ↦ he x hx)).trans (boundaryWinding_smul hc hn continuousOn_const (fun _ _ ↦ hs))

/-- **非退化负曲率变形的正参数段**　设 $`K,H` 在闭盘每点光滑，$`K<0` 于闭盘，
$`H>\sqrt{|K|}` 于圆周，$`c<a<2c`，$`\nabla\Phi` 的圆周绕数非零。
则存在闭盘每点光滑的 $`G`，对 $`s\in[0,1]` 有 $`K_s<0` 于闭盘、
$`\sqrt{|K_s|}<H_s` 于圆周，且当 $`s>0` 时，$`\nabla\Phi_s` 在圆周无零点，
绕数等于 $`\nabla\Phi` 的绕数。 -/
theorem exists_winding_path (hca : c < a) (hac : a < 2 * c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ G : Scalar, (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ X, pathK c a K G s x < 0) ∧
      (∀ x ∈ Y, √|pathK c a K G s x| < pathH c H s x) ∧
      (0 < s → (∀ x ∈ Y, ∇ (Phi (pathK c a K G s) (pathH c H s)) x ≠ 0) ∧
        boundaryWinding (∇ (Phi (pathK c a K G s) (pathH c H s))) =
          boundaryWinding (∇ (Phi K H))) := by
  obtain ⟨G,hG,h⟩ := exists_negative_path hca hac hK hH hk hh
  refine ⟨G,hG,fun s hs ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs
  exact ⟨h₁,fun x hx ↦ (h₂ x hx).1,fun hp ↦ path_winding hp hw (fun x hx ↦ (h₂ x hx).2.2)⟩

end GeometricAnalysis.NegativeLiouville
end

