module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Critical
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.GeneralDegree
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.HarmonicExtensionWinding

set_option doc.verso true

/-!
# 绕数问题的紧性与有限维度判据
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open Module TauCeti
variable {K H h : Scalar} {c a : ℝ}

/-- **保势路径的无指数紧性与有限维度判据**　设 $`c<a<2c`，$`K,H` 在闭盘每点光滑，
$`K<0` 于闭盘，$`H` 在开盘调和，$`H=h>\sqrt{|K|}` 于圆周，
$`\nabla\Phi` 的边界绕数非零。存在闭盘附近光滑的路径修正 $`G`，圆周附近
$`G` 等于规定修正项。记 $`T(t,w)` 为该路径的曲率算子。正参数的全部不动点
在 $`C(X)` 中相对紧。对充分大的 $`R` 和任意 $`0<r\le1`，存在 $`\delta>0`
使从 $`r` 到 $`1` 的半径 $`R` 球面位移至少为 $`\delta`。若有限维子空间
$`M\subset C(X)`、连续 $`P:C(X)\to M` 和同调定向 $`o` 满足
$`\|P(y)-y\|\le\delta` 于 $`\overline{T([r,1]\times\overline B_R)}`，
且 $`\deg_o(I-P T(r,\cdot),B_M(0,R),0)\ne0`，则有系数恰为 $`K,h` 的原弱解，
在开盘光滑且满足经典方程和外法向边界条件。 -/
theorem winding_degree_criterion (hca : c < a) (hac : a < 2*c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < h x)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    let h₁ : Test K := fun x hx ↦ (hK x hx).of_le (by simp)
    let h₂ : Test H := fun x hx ↦ (hH x hx).of_le (by simp)
    ∃ (G : Scalar) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x),
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      let F := generalOperatorFamily c a h₁ (fun x hx ↦ (hG x hx).of_le (by simp)) h₂
      IsCompact (closure {w | ∃ r ∈ Ioc (0:ℝ) 1, F (r,w) = w}) ∧
      ∀ᶠ R : ℝ in atTop, ∀ r ∈ Ioc (0:ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
        (∀ t ∈ Icc r 1, ∀ w, ‖w‖ = R → δ ≤ dist (F (t,w)) w) ∧
        ∀ (M : Submodule ℝ DiskFunction) [FiniteDimensional ℝ M] (P : C(DiskFunction,M))
          (o : HomologicalOrientation M M (finrank ℝ M)),
          (∀ y ∈ closure (F '' (Icc r 1 ×ˢ closedBall 0 R)), dist (P y : DiskFunction) y ≤ δ) →
          projectedDegree F P o r R ≠ 0 →
            ∃ s : Solution, s.K = K ∧ s.h = h ∧
              (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * K x * exp (s.u x)) ∧
              (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * h x * exp (s.u x / 2)) := by
  intro h₁ h₂
  obtain ⟨G,L,hG,hg,_,_,hu⟩ := winding_path_upper hca hac hK hH hk
    (fun x hx ↦ (hh x hx).trans_eq (he hx)) (boundaryWinding_regular hw).2 hhar
  let h₃ : Test G := fun x hx ↦ (hG x hx).of_le (by simp)
  obtain ⟨R₀,_,hR,hcomp⟩ := general_compact h₁ h₃ h₂ hu
  refine ⟨G,hG,hg,hcomp,?_⟩
  have hsm : ContDiffOn ℝ ∞ K (ball 0 1) :=
    fun x hx ↦ (hK x (ball_subset_closedBall hx)).contDiffWithinAt
  have ht := general_projected_degree_reduction h₁ h₃ h₂ hsm
    (fun _ hx ↦ (hk _ (ball_subset_closedBall hx)).le) he hu
  let F := generalOperatorFamily c a h₁ h₃ h₂
  filter_upwards [ht,eventually_ge_atTop R₀] with R hdeg hR'
  intro r hr
  obtain ⟨δ,hδ,hp⟩ := hdeg r hr
  have hb (t : ℝ) (ht' : t ∈ Icc r 1) (w : DiskFunction) (hw' : F (t,w) = w) : ‖w‖ < R :=
    (hR t ⟨hr.1.trans_le ht'.1,ht'.2⟩ _ hw').trans_le hR'
  obtain ⟨_,η,hη,hgap⟩ := fixed_graph_gap hr.1 F.continuous hb
    (curvatureOperator_diskPath (restrictTest h₁) (restrictTest h₃) (restrictTest h₂) c a r R).2
  exact ⟨min δ η,lt_min hδ hη,fun t ht w hw ↦ (min_le_right _ _).trans (hgap t ht w hw),
    fun M _ P o h ↦ hp M P o fun y hy ↦ (h y hy).trans (min_le_left _ _)⟩

end GeometricAnalysis.NegativeLiouville
end

