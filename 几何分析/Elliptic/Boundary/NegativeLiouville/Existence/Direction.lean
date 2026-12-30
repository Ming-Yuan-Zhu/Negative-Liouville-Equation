module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Strip
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingDegree
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralCoef
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option doc.verso true

/-!
# 圆周上与共轭映射同绕数的判据
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a d : ℝ} {H : Scalar}

/-- **以两条坐标轴为分界的负一绕数判据**　设 $`V:Y\to\mathbb C` 连续，
在 $`z=x+iy` 满足 $`xy\ne0` 处有 $`xy\langle V(z),iz\rangle<0`，
在 $`xy=0` 处有 $`(x^2-y^2)\langle V(z),z\rangle>0`。则
$`V` 处处不为零且其绕数为 $`-1`。 -/
theorem winding_axes {V : ℂ → ℂ} (hc : ContinuousOn V Y)
    (ht : ∀ z ∈ Y, z.re*z.im ≠ 0 → z.re*z.im * inner ℝ (V z) (z*Complex.I) < 0)
    (hr : ∀ z ∈ Y, z.re*z.im = 0 → 0 < (z.re^2-z.im^2) * inner ℝ (V z) z) :
    (∀ z ∈ Y, V z ≠ 0) ∧ boundaryWinding V = -1 := by
  let F := fun t : ℝ ↦ fun z ↦ (1-t) • V z + t • star z
  have hF : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Y) := by
    have hh : ContinuousOn (fun p : ℝ × ℂ ↦ V p.2) (Icc 0 1 ×ˢ Y) :=
      hc.comp continuousOn_snd (fun _ h ↦ h.2)
    exact ((continuousOn_const.sub continuousOn_fst).smul hh).add
      (continuousOn_fst.smul continuousOn_snd.star)
  have hn (t : ℝ) (hs : t ∈ Icc 0 1) (z : ℂ) (hz : z ∈ Y) : F t z ≠ 0 := by
    intro he
    have eq (w : ℂ) : (1-t)*inner ℝ (V z) w + t*inner ℝ (star z) w = 0 := by
      simpa only [F,inner_add_left,real_inner_smul_left,inner_zero_left] using
        congrArg (fun x ↦ inner ℝ x w) he
    by_cases h : z.re*z.im = 0
    · have hne : z.re^2-z.im^2 ≠ 0 := left_ne_zero_of_mul (hr z hz h).ne'
      have heq : inner ℝ (star z) z = z.re^2-z.im^2 := by
        simp [Complex.inner]; ring
      have hx := eq z
      rw [heq] at hx
      have hpos := path_pos hs (hr z hz h) (sq_pos_of_ne_zero hne)
      exact hpos.ne' (by linear_combination (z.re^2-z.im^2)*hx)
    · have heq : inner ℝ (star z) (z*Complex.I) = -2*(z.re*z.im) := by
        simp [Complex.inner]; ring
      have hx := eq (z*Complex.I)
      rw [heq] at hx
      have hpos := path_pos hs (neg_pos.mpr (ht z hz h))
        (mul_pos zero_lt_two (sq_pos_of_ne_zero h))
      exact hpos.ne' (by linear_combination -(z.re*z.im)*hx)
  have h₀ : F 0 = V := by ext x; simp [F]
  have h₁ : F 1 = fun z ↦ star z := by ext x; simp [F]
  have hw := boundaryWinding_homotopy hF hn
  rw [h₀,h₁,boundaryWinding_star] at hw
  exact ⟨h₀ ▸ hn 0 (left_mem_Icc.mpr zero_le_one),hw⟩

end GeometricAnalysis.NegativeLiouville
end

