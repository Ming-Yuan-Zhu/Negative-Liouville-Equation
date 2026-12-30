module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathBlend
public import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option doc.verso true

/-!
# 负曲率变形的光滑拼接
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a s : ℝ} {z : ℂ}

/-- **圆周附近的超临界开集**　若 $`K,H` 在闭盘各点连续，$`K<0` 于闭盘，
$`H>\sqrt{|K|}` 于圆周，则每个圆周点都有一个开邻域，
在其中 $`K<0` 且 $`H>\sqrt{|K|}`。 -/
theorem supercritical_neighborhood (hK : ∀ x ∈ X, ContinuousAt K x)
    (hH : ∀ x ∈ X, ContinuousAt H x) (hk : ∀ x ∈ X, K x < 0)
    (hh : ∀ x ∈ Y, √|K x| < H x) (hz : z ∈ Y) :
    ∀ᶠ x in 𝓝 z, K x < 0 ∧ √|K x| < H x := by
  have hx := sphere_subset_closedBall hz
  exact ((hK z hx).eventually_lt continuousAt_const (hk z hx)).and
    ((hK z hx).abs.sqrt.eventually_lt (hH z hx) (hh z hz))

/-- **修正项的光滑拼接**　设 $`K,H` 在闭盘每点光滑，$`K<0` 于闭盘，
$`H>\sqrt{|K|}` 于圆周。对 $`c,a\in\mathbb R`，存在闭盘每点光滑的实函数 $`G`，
在整个圆周的邻域等于 $`G_0=(\Phi-a)^2-2(\Phi-a)(H-c)`，且对每个 $`x\in X`，
存在 $`r\in[0,1]`，使 $`G(x)=rG_0(x)` 且 $`r\ne0\Rightarrow\sqrt{|K(x)|}<H(x)`。 -/
theorem exists_path_correction (c a : ℝ)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x) :
    ∃ G : Scalar, (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      ∀ x ∈ X, ∃ r ∈ Icc (0 : ℝ) 1,
        (r ≠ 0 → √|K x| < H x) ∧ G x = r * pathCorrection c a K H x := by
  let S := {x | K x < 0 ∧ √|K x| < H x}
  have hys : Y ⊆ interior S := fun _ hx ↦ mem_interior_iff_mem_nhds.mpr
    (supercritical_neighborhood (fun z hz ↦ (hK z hz).continuousAt)
      (fun z hz ↦ (hH z hz).continuousAt) hk hh hx)
  obtain ⟨U,hu,hyu,hus⟩ := normal_exists_closure_subset isClosed_sphere isOpen_interior hys
  obtain ⟨V,hv,hyv,hvu⟩ := normal_exists_closure_subset isClosed_sphere hu hyu
  obtain ⟨r,hr,hval,hsupp,hplateau⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu isClosed_closure hvu
  have hsub : tsupport r ⊆ S := by
    rw [tsupport,hsupp]
    exact hus.trans interior_subset
  refine ⟨fun x ↦ r x * pathCorrection c a K H x,?_,?_,?_⟩
  · intro x hx
    by_cases hmem : x ∈ tsupport r
    · obtain ⟨hk',hh'⟩ := hsub hmem
      have hp := smooth_Phi (hH x hx) (hK x hx) (Phi_bounds hk' hh').1
      refine hr.contDiffAt.mul ?_
      have hd := hp.sub (contDiffAt_const (c := a))
      exact (hd.pow 2).sub ((contDiffAt_const.mul hd).mul
        ((hH x hx).sub (contDiffAt_const (c := c))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hmem] with z hz
      simp [show r z = 0 from hz]
  · intro x hx
    filter_upwards [hv.mem_nhds (hyv hx)] with z hz
    simp [(hplateau z).mp (subset_closure hz)]
  · intro x _
    refine ⟨r x,hval ⟨x,rfl⟩,fun hn ↦ ?_,rfl⟩
    exact (hsub (subset_closure (show x ∈ Function.support r from hn))).2

/-- **势变形的梯度缩放**　若 $`K,H` 在 $`z` 处连续，$`K(z)<0` 且
$`H(z)>\sqrt{|K(z)|}`，并且 $`G=(\Phi-a)^2-2(\Phi-a)(H-c)` 在 $`z` 的某邻域上成立，
则对 $`c<a<2c`，$`s\in[0,1]`，有 $`\nabla\Phi_s(z)=s\nabla\Phi(z)`。 -/
theorem gradient_path (hca : c < a) (hac : a < 2 * c) (hs : s ∈ Icc 0 1)
    (hK : ContinuousAt K z) (hH : ContinuousAt H z)
    (hk : K z < 0) (hh : √|K z| < H z) (he : G =ᶠ[𝓝 z] pathCorrection c a K H) :
    ∇ (Phi (pathK c a K G s) (pathH c H s)) z = s • ∇ (Phi K H) z := by
  have hp : Phi (pathK c a K G s) (pathH c H s) =ᶠ[𝓝 z] pathH a (Phi K H) s := by
    filter_upwards [he,hK.eventually_lt continuousAt_const hk,hK.abs.sqrt.eventually_lt hH hh]
      with y hy hyK hyH
    exact (path_branch hca hac hs hyK hyH hy).2.2
  rw [hp.gradient_eq]
  change ∇ (fun y ↦ (1-s)*a + (s • Phi K H) y) z = _
  rw [TauCeti.gradient_const_add,TauCeti.gradient_const_smul,conj_trivial]

/-- **严格负曲率的保势路径**　设 $`K,H` 在闭盘每点光滑，$`K<0` 于闭盘，
$`H>\sqrt{|K|}` 于圆周，$`c<a<2c`。存在闭盘每点光滑的 $`G`，使
$`K_s=(1-s)(a^2-2ac)+sK-s(1-s)G`，$`H_s=(1-s)c+sH` 在每个 $`s\in[0,1]`
满足 $`K_s<0` 于闭盘，$`\sqrt{|K_s|}<H_s` 于圆周，
且圆周上 $`\Phi_s=(1-s)a+s\Phi,\ \nabla\Phi_s=s\nabla\Phi`。 -/
theorem exists_negative_path (hca : c < a) (hac : a < 2 * c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x) :
    ∃ G : Scalar, (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ x ∈ X, pathK c a K G s x < 0) ∧
      ∀ x ∈ Y, √|pathK c a K G s x| < pathH c H s x ∧
        Phi (pathK c a K G s) (pathH c H s) x = pathH a (Phi K H) s x ∧
        ∇ (Phi (pathK c a K G s) (pathH c H s)) x = s • ∇ (Phi K H) x := by
  obtain ⟨G,hG,he,hm⟩ := exists_path_correction c a hK hH hk hh
  refine ⟨G,hG,fun s hs ↦ ⟨fun x hx ↦ ?_,fun x hx ↦ ?_⟩⟩
  · obtain ⟨r,hr,hr',hr''⟩ := hm x hx
    exact path_negative hca hac hs hr (hk x hx) hr' hr''
  · have hy := sphere_subset_closedBall hx
    obtain ⟨_,h₁,h₂⟩ := path_branch hca hac hs (hk x hy) (hh x hx) (he x hx).eq_of_nhds
    exact ⟨h₁,h₂,gradient_path hca hac hs (hK x hy).continuousAt (hH x hy).continuousAt
      (hk x hy) (hh x hx) (he x hx)⟩

end GeometricAnalysis.NegativeLiouville
end

