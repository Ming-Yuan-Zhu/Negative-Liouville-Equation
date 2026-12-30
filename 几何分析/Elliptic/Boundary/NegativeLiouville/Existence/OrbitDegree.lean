module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitLocalization
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitKernel
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingProduct

set_option doc.verso true

/-!
# 起点的约化度与正参数解集的定位
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open Module TauCeti TopologicalSpace
variable {c a : ℝ} {K G H : Scalar}

/-- **一阶矩模型的乘积度**　设 $`c<a<2c`，$`K,G,H` 在闭盘每点附近为
$`C^1`，$`K<0` 于闭盘，$`H>\sqrt{|K|}` 于圆周，$`G` 在圆周附近等于规定修正，
且 $`\nabla\Phi` 在圆周的绕数非零。存在 $`0<r_0<1`，使
对每个 $`r_0<r<1`，$`M(rz)` 在闭盘上有全平面连续延拓 $`V`，
它在 $`|z|\ge1` 无零点。对任意有限维实赋范空间 $`E` 及乘积定向，
$`(z,y)\mapsto(V(z),y)` 在 $`\mathbb C\times E` 的开单位球上关于零点的度
等于 $`\operatorname{wind}_Y\nabla\Phi`。 -/
theorem initial_product_degree (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hk : ∀ p ∈ X, K p < 0) (hh : ∀ p ∈ Y, √|K p| < H p)
    (he : ∀ p ∈ Y, G =ᶠ[𝓝 p] pathCorrection c a K H)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ r₀ ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∃ V : C(ℂ,ℂ),
      EqOn V (fun z ↦ initialVector c a K G H (r • z)) X ∧
      (∀ z, 1 ≤ ‖z‖ → V z ≠ 0) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (o₁ : HomologicalOrientation ℂ ℂ 2) (o₂ : HomologicalOrientation E E (finrank ℝ E))
        (U : Opens (ℂ × E)), (U : Set (ℂ × E)) = ball 0 1 →
        let o := o₁.prod Complex.finrank_real_complex o₂
        (o.comap U.isOpenEmbedding').localDegree o
          (by rw [finrank_prod,Complex.finrank_real_complex])
          ((V.prodMap (ContinuousMap.id E)).restrict U) 0 = boundaryWinding (∇ (Phi K H)) := by
  obtain ⟨r₀,hr₀,hr⟩ := (initialVector_winding hca hac hK hG hH hk hh he hw).1
  refine ⟨r₀,hr₀,?_⟩
  intro r hr'
  obtain ⟨hdeg,hne⟩ := hr r hr'
  let W := fun z : ℂ ↦ initialVector c a K G H (r • z)
  have hc : ContinuousOn W X := by
    refine (initialVector_cont hca hac hK hG hH).comp (f := fun z ↦ r • z)
      (by fun_prop) ?_
    intro z hz
    have h := hr₀.1.trans hr'.1
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg h.le]
    exact (mul_le_of_le_one_right h.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr'.2
  let V : C(ℂ,ℂ) := ⟨W ∘ radialRetraction 1,hc.comp_continuous
    (lipschitzWith_radialRetraction zero_le_one).continuous
    (radialRetraction_mem_closedBall zero_le_one)⟩
  have ha : EqOn V W X := fun z hz ↦ congrArg W
    (radialRetraction_of_norm_le (mem_closedBall_zero_iff.mp hz))
  have hn (z : ℂ) (hz : 1 ≤ ‖z‖) : V z ≠ 0 := by
    apply hne (radialRetraction 1 z)
    rw [mem_sphere_zero_iff_norm,norm_radialRetraction zero_le_one,min_eq_right hz]
  refine ⟨V,ha,hn,?_⟩
  intro E _ _ _ o₁ o₂ U hu
  exact (product_degree_eq_winding o₁ o₂ hu hn).trans
    ((boundaryWinding_congr (ha.mono sphere_subset_closedBall)).trans hdeg)

/-- **正参数不动点向平衡轨道的局部化**　若 $`c<a<2c`，$`K,H` 在闭盘每点光滑，
$`H` 在开盘调和，$`K<0` 于闭盘，$`H>\sqrt{|K|}` 于圆周且
$`\operatorname{wind}_Y\nabla\Phi\ne0`，则存在圆周附近取规定值的光滑修正 $`G`，
使 $`K_t<0` 于 $`0\le t\le1` 的闭盘，正参数全部不动点的闭包紧。
轨道集 $`Z=\{U_x:|x|<1,M(x)=0\}\subset C(X)` 非空，且每个包含 $`Z` 的
开集 $`U` 包含所有充分小正参数的全部不动点。 -/
theorem winding_localization (hca : c < a) (hac : a < 2*c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ p ∈ X, K p < 0) (hh : ∀ p ∈ Y, √|K p| < H p)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1))
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    let h₁ : Test K := fun x hx ↦ (hK x hx).of_le (by simp)
    let h₂ : Test H := fun x hx ↦ (hH x hx).of_le (by simp)
    ∃ (G : Scalar) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x),
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ X, pathK c a K G t z < 0) ∧
      let F := generalOperatorFamily c a h₁ (fun x hx ↦ (hG x hx).of_le (by simp)) h₂
      let Z := {w : DiskFunction | ∃ x : ℂ, ‖x‖ < 1 ∧ initialVector c a K G H x = 0 ∧
        EqOn (diskExtension w) (orbitProfile c a x) X}
      IsCompact (closure {w | ∃ r ∈ Ioc (0:ℝ) 1, F (r,w) = w}) ∧ Z.Nonempty ∧
      ∀ U : Set DiskFunction, IsOpen U → Z ⊆ U →
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w, F (r,w) = w → w ∈ U := by
  intro h₁ h₂
  obtain ⟨G,L,hG,hg,hn,_,hu⟩ := winding_path_upper hca hac hK hH hk hh
    (boundaryWinding_regular hw).2 hhar
  let h₃ : Test G := fun x hx ↦ (hG x hx).of_le (by simp)
  obtain ⟨_,_,_,hc⟩ := general_compact h₁ h₃ h₂ hu
  refine ⟨G,hG,hg,hn,hc,?_,?_⟩
  · obtain ⟨x,hx,he⟩ := (initialVector_winding hca hac h₁ h₃ h₂ hk hh hg hw).2
    obtain ⟨s,_,_,hv,_⟩ := initial_solution hca hac (mem_ball_zero_iff.mp hx)
    obtain ⟨w,hw'⟩ := disk_representative s.reg.cont
    exact ⟨w,x,mem_ball_zero_iff.mp hx,he,by rw [← hv];exact hw'⟩
  intro U hU hZU
  let F := generalOperatorFamily c a h₁ h₃ h₂
  let A := {p : ℝ × DiskFunction | p.1 ∈ Ioc (0:ℝ) 1 ∧ F p = p.2}
  have hcomp : IsCompact (closure A) := by
    refine ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_Icc.prod isClosed_closure))
    exact fun p h ↦ ⟨⟨h.1.1.le,h.1.2⟩,subset_closure ⟨p.1,h.1,h.2⟩⟩
  have hcl := ((hcomp.inter_right (hU.isClosed_compl.preimage continuous_snd)).image
    continuous_fst).isClosed
  have hne : (0:ℝ) ∉ Prod.fst '' (closure A ∩ Prod.snd ⁻¹' Uᶜ) := by
    rintro ⟨⟨t,w⟩,⟨hp,hout⟩,rfl⟩
    exact hout (hZU (initial_cluster hca hac h₁ h₃ h₂ hhar
      (fun t ht z hz ↦ (hn t ⟨ht.1.le,ht.2⟩ z hz).le) hp))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hne),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr hr₀ hr₁
  intro w hw'
  by_contra hout
  exact hr ⟨(r,w),⟨subset_closure ⟨⟨hr₀,le_of_lt hr₁⟩,hw'⟩,hout⟩,rfl⟩

end GeometricAnalysis.NegativeLiouville
end

