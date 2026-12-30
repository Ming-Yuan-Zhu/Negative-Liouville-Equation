module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.SliceTangent
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.StripWinding

set_option doc.verso true

/-!
# 负曲率处方问题的原数据与度判据
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open Module TauCeti
variable {K h H : Scalar}

/-- **余弦型处方的非零绕数与经典解**　若 $`0<a\le1/2,d\ge0`，
$`K(z)=-1-d\cos(a\Re z)`，且圆周上
$`h(z)=(\cos(a\Re z)+d)/a+\Re z\sin(a\Re z)`，则 $`K<0` 于闭盘且
$`h>\sqrt{|K|}` 于圆周。存在光滑调和延拓 $`H`，边界势梯度处处非零、绕数为
$`-1`。存在系数恰为 $`K,h` 的原弱解 $`u=-2\log((\cos(a\Re z)+d)/a)`，
在开盘光滑并逐点满足 $`-\Delta u=2Ke^u`，在圆周满足
$`\partial_\nu u+2=2he^{u/2}`。 -/
theorem strip_classical {a d : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d)
    (hk : K = stripK a d) (hh : EqOn h (stripH a d) Y) :
    (∀ z ∈ X, K z < 0) ∧ (∀ z ∈ Y, √|K z| < h z) ∧
    (∃ H : Scalar, ContDiff ℝ ∞ H ∧ HarmonicContOnCl H (ball (0:ℂ) 1) ∧ EqOn h H Y ∧
      (∀ z ∈ Y, ∇ (Phi K H) z ≠ 0) ∧ boundaryWinding (∇ (Phi K H)) = -1) ∧
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ s.u = (fun z ↦ -2 * log (stripFactor a d z)) ∧
      (∀ z ∈ ball 0 1, ContDiffAt ℝ ∞ s.u z ∧ -Δ s.u z = 2 * K z * exp (s.u z)) ∧
      (∀ z ∈ Y, fderiv ℝ s.u z z + 2 = 2 * h z * exp (s.u z / 2)) := by
  obtain ⟨s,hs,hs',hu⟩ := strip_solution ha ha' hd hk hh
  subst K
  obtain ⟨hK,_,hn,hb,⟨H,hH,hhar,htr,hg⟩,_⟩ := strip_existence ha ha' hd
  refine ⟨hn,fun z hz ↦ (hb z hz).trans_eq (hh hz).symm,
    ⟨H,hH,hhar,hh.trans htr,hg⟩,s,hs,hs',hu,?_⟩
  have he := s.classical (by rw [hs]; exact hK.contDiffOn)
    (by rw [hs];exact fun z hz ↦ (hn z (ball_subset_closedBall hz)).le)
    (H := H) (fun _ _ ↦ hH.contDiffAt.of_le (by simp)) (by rw [hs'];exact hh.trans htr)
  rw [hs,hs'] at he
  exact he

/-- **从常高斯曲率负一出发的原数据约化**　设 $`K` 在闭盘每点光滑且严格负，
$`h` 的圆周迹光滑且大于 $`\sqrt{|K|}`，$`H` 是闭盘各点附近为 $`C^1` 的调和延拓，
$`\operatorname{wind}_Y\nabla\Phi(K,H)\ne0`。取 $`c=5/4,a=2`。
存在同迹的光滑调和延拓 $`H'` 和圆周附近为规定值的光滑修正 $`G`，
使保势路径从 $`(-1,5/4)` 到 $`(K,H')`，正参数不动点集的闭包紧，
且一阶矩 $`M` 在充分靠近单位圆的各内圆上的绕数等于原绕数。
存在 $`C>0`，对充分大的 $`R` 和充分小正参数 $`r`，所有 $`T_r(v)=v`
满足 $`\|v-R_0(v)\|_\infty\le Cr`，其中 $`R_0(v)=-2\log q_{P(v)}`。
另有 $`\delta>0`，对任意有限维子空间 $`N\subset C(X)`、连续 $`Q:C(X)\to N`
与同调定向 $`o`，若 $`\|Q(y)-y\|\le\delta` 于
$`\overline{T([r,1]\times\overline B_R)}` 且
$`\deg_o(I-QT_r,B_N(0,R),0)\ne0`，则存在原弱解 $`s=(K,h,u)`，
开盘内光滑并逐点满足 $`-\Delta u=2Ke^u` 及圆周上的
$`\partial_\nu u+2=2he^{u/2}`。 -/
theorem unit_base_reduction (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x)
    (hreg : ContDiff ℝ ∞ (h ∘ circleMap 0 1)) (hk : ∀ x ∈ X, K x < 0)
    (hh : ∀ x ∈ Y, √|K x| < h x) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    let h₁ : Test K := fun x hx ↦ (hK x hx).of_le (by simp)
    ∃ (V G : Scalar) (hV : ContDiff ℝ ∞ V) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x),
      HarmonicContOnCl V (ball (0:ℂ) 1) ∧ EqOn h V Y ∧
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection (5/4) 2 K V) ∧
      pathK (5/4) 2 K G 0 = (fun _ ↦ -1) ∧ pathH (5/4) V 0 = (fun _ ↦ 5/4) ∧
      pathK (5/4) 2 K G 1 = K ∧ pathH (5/4) V 1 = V ∧
      (∃ r₀ ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo r₀ 1,
        boundaryWinding (fun z ↦ initialVector (5/4) 2 K G V (r • z)) =
          boundaryWinding (∇ (Phi K H))) ∧
      let F := generalOperatorFamily (5/4) 2 h₁ (fun x hx ↦ (hG x hx).of_le (by simp))
        (fun _ _ ↦ hV.contDiffAt.of_le (by simp))
      IsCompact (closure {w | ∃ r ∈ Ioc (0:ℝ) 1, F (r,w) = w}) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∀ v, F (r,v) = v → ‖v-sliceFamily (c := 5/4) (a := 2)
          (by norm_num) (by norm_num) (orbitSlice v)‖ ≤ C*r) ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (N : Submodule ℝ DiskFunction) [FiniteDimensional ℝ N] (Q : C(DiskFunction,N))
            (o : HomologicalOrientation N N (finrank ℝ N)),
            (∀ y ∈ closure (F '' (Icc r 1 ×ˢ closedBall 0 R)), dist (Q y : DiskFunction) y ≤ δ) →
            projectedDegree F Q o r R ≠ 0 →
              ∃ s : Solution, s.K = K ∧ s.h = h ∧
                (∀ z ∈ ball 0 1, ContDiffAt ℝ ∞ s.u z ∧ -Δ s.u z = 2 * K z * exp (s.u z)) ∧
                (∀ z ∈ Y, fderiv ℝ s.u z z + 2 = 2 * h z * exp (s.u z / 2)) := by
  intro h₁
  have hca : (5/4:ℝ) < 2 := by norm_num
  have hac : (2:ℝ) < 2*(5/4) := by norm_num
  obtain ⟨V,hV,hv,he'⟩ := harmonic_extension_global hreg
  let h₂ : Test V := fun _ _ ↦ hV.contDiffAt.of_le (by simp)
  have hdeg := (harmonic_extension_winding h₁ hH h₂ hhar hv he he' hh).2
  have hw' := hdeg.symm.trans_ne hw
  obtain ⟨G,hG,hg,hc,hd⟩ := winding_degree_criterion hca hac hK
    (fun _ _ ↦ hV.contDiffAt) hk hh hv he' hw'
  let h₃ : Test G := fun x hx ↦ (hG x hx).of_le (by simp)
  obtain ⟨h₀,h₀',h₄,h₅⟩ := path_endpoints (5/4) 2 K V G
  norm_num at h₀
  refine ⟨V,G,hV,hG,hv,he',hg,h₀,h₀',h₄,h₅,?_,hc,?_⟩
  · obtain ⟨r₀,hr₀,hr⟩ := (initialVector_winding hca hac h₁ h₃ h₂ hk
      (fun z hz ↦ (hh z hz).trans_eq (he' hz)) hg hw').1
    exact ⟨r₀,hr₀,fun r h ↦ (hr r h).1.trans hdeg.symm⟩
  obtain ⟨C,hC,h⟩ := compact_perturbation_bound hca hac h₁ h₃ h₂ hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hd] with R hR
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr hr₀ hr₁
  have ht : r ∈ Ioc (0:ℝ) 1 := ⟨hr₀,le_of_lt hr₁⟩
  obtain ⟨δ,hδ,_,hfinal⟩ := hR r ht
  refine ⟨?_,δ,hδ,hfinal⟩
  intro v hfix
  have hm := hr v (subset_closure ⟨r,ht,hfix⟩)
  change generalOperator (5/4) 2 h₁ h₃ h₂ r v = v at hfix
  rwa [hfix,sub_self,norm_zero,add_zero,abs_of_pos ht.1] at hm

end GeometricAnalysis.NegativeLiouville
end

