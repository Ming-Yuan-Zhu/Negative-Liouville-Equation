module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Winding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Isolating
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Winding
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import Mathlib.Topology.TietzeExtension

set_option doc.verso true

/-!
# 有限维空间中绕数沿恒等因子的延拓
-/

public noncomputable section

open Filter Metric Set Module TauCeti TopologicalSpace
open scoped Topology unitInterval

namespace GeometricAnalysis.NegativeLiouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {n : ℕ}

/-- **有限维单位球上的边界同伦不变性**　设 $`E` 为 $`n` 维实赋范空间，
$`o` 为同调定向，$`U=B_1(0)\subset E`，$`f,g:E\to E` 连续。
若 $`H:[0,1]\times\partial U\to E\setminus\{0\}` 连续，
$`H(0,\cdot)=f|_{\partial U}, H(1,\cdot)=g|_{\partial U}`，则
$`\deg_o(f,U,0)=\deg_o(g,U,0)`。 -/
theorem unitBall_degree_homotopy (o : HomologicalOrientation E E n) (hd : finrank ℝ E = n)
    {U : Opens E} (hu : (U : Set E) = ball 0 1) {f g : C(E, E)} {H : ℝ → E → E}
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ sphere 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E) 1, H t x ≠ 0)
    (h₀ : ∀ x ∈ sphere (0 : E) 1, H 0 x = f x)
    (h₁ : ∀ x ∈ sphere (0 : E) 1, H 1 x = g x) :
    (o.comap U.isOpenEmbedding').localDegree o hd (f.restrict U) 0 =
      (o.comap U.isOpenEmbedding').localDegree o hd (g.restrict U) 0 := by
  have hfr : frontier (U : Set E) = sphere 0 1 := by rw [hu,frontier_ball _ one_ne_zero]
  have hcu : IsCompact (closure (U : Set E)) := by
    rw [hu,closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have : TietzeExtension.{0} E := TietzeExtension.of_homeo
    ((finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph)
  let S : Set (ℝ × E) := Icc 0 1 ×ˢ sphere 0 1
  have hs : IsClosed S := isClosed_Icc.prod isClosed_sphere
  obtain ⟨G,hg⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨S.domRestrict (Function.uncurry H),continuousOn_iff_continuous_domRestrict.mp hc⟩ : C(S,E))
  have hG (t : I) (x : E) (hx : x ∈ sphere (0 : E) 1) : G (t,x) = H t x :=
    DFunLike.congr_fun hg (⟨(t,x),t.property,hx⟩ : S)
  let K : (G.curry 0).Homotopy (G.curry 1) :=
    { toFun := fun p ↦ G (p.1,p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have hbound (t : I) (b : C(E,E)) (hb : ∀ x ∈ sphere (0 : E) 1, H t x = b x) :
      (o.comap U.isOpenEmbedding').localDegree o hd (b.restrict U) 0 =
        (o.comap U.isOpenEmbedding').localDegree o hd ((G.curry t).restrict U) 0 := by
    refine o.localDegree_restrict_eq_of_norm_sub_lt o hd hd hcu ?_
    intro x hx
    rw [hfr] at hx
    have he : (G.curry t) x = b x := (hG t x hx).trans (hb x hx)
    have hne : b x ≠ 0 := (hb x hx).symm.trans_ne (hn t t.property x hx)
    rw [he,sub_self,norm_zero,sub_zero]
    exact add_pos (norm_pos_iff.mpr hne) (norm_pos_iff.mpr hne)
  rw [hbound 0 f h₀,hbound 1 g h₁]
  refine o.localDegree_restrict_eq_of_homotopy o hd hd hcu K ?_
  intro t x hx
  rw [hfr] at hx
  exact (hG t x hx).trans_ne (hn t t.property x hx)

/-- **平面向量场沿恒等因子延拓的局部度**　设 $`E` 为有限维实赋范空间，
$`o_1,o_2` 分别为 $`\mathbb C,E` 的同调定向，$`V:\mathbb C\to\mathbb C`
连续且在 $`|z|\ge1` 时不为零。赋予 $`\mathbb C\times E` 乘积定向，在
$`U=\{(z,y): |z|<1,\ \|y\|<1\}` 上有
$`\deg((z,y)\mapsto(V(z),y),U,0)=\operatorname{wind}_Y V`。 -/
theorem product_degree_eq_winding (o₁ : HomologicalOrientation ℂ ℂ 2)
    (o₂ : HomologicalOrientation E E (finrank ℝ E)) {U : Opens (ℂ × E)}
    (hu : (U : Set (ℂ × E)) = ball 0 1) {V : C(ℂ, ℂ)}
    (hn : ∀ z, 1 ≤ ‖z‖ → V z ≠ 0) :
    let o := o₁.prod Complex.finrank_real_complex o₂
    (o.comap U.isOpenEmbedding').localDegree o
      (by rw [finrank_prod,Complex.finrank_real_complex])
      ((V.prodMap (ContinuousMap.id E)).restrict U) 0 = boundaryWinding V := by
  let o := o₁.prod Complex.finrank_real_complex o₂
  have hd : finrank ℝ (ℂ × E) = 2 + finrank ℝ E := by rw [finrank_prod,Complex.finrank_real_complex]
  have hc : ContinuousOn V Y := V.continuous.continuousOn
  have hy : ∀ z ∈ Y, V z ≠ 0 := fun z hz ↦ hn z (mem_sphere_zero_iff_norm.mp hz).ge
  have hsub : V.prodMap (ContinuousMap.id E) ⁻¹' {(0 : ℂ × E)} ⊆ U := by
    intro x hx
    change (V x.1,x.2) = ((0 : ℂ),(0 : E)) at hx
    obtain ⟨hv,hw⟩ := Prod.mk.inj hx
    rw [hu,mem_ball_zero_iff,Prod.norm_def,hw,norm_zero,max_lt_iff]
    exact ⟨lt_of_not_ge fun h ↦ hn _ h hv,zero_lt_one⟩
  have hv : o₁.localDegree o₁ Complex.finrank_real_complex V 0 = boundaryWinding V := by
    rw [boundaryWinding_eq hc hy]
    exact o₁.localDegree_eq_degree_toBasedLoop zero_lt_one hn
      (fun ζ ↦ by simp [boundaryDirection_apply])
  refine (o.localDegree_restrict_eq_localDegree o hd hd hsub).trans ?_
  have h := o₁.localDegree_prodMap o₁ o₂ o₂ Complex.finrank_real_complex rfl
    Complex.finrank_real_complex rfl V (ContinuousMap.id E) 0
  simpa only [Prod.fst_zero,Prod.snd_zero,hv,o₂.localDegree_id,mul_one] using h

/-- **绕数判据在有限维乘积球上的延拓**　设 $`E` 为有限维实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`。若 $`V:X\to\mathbb C` 连续且
$`\operatorname{wind}_Y V\ne0`，$`F:\overline U\to\mathbb C\times E` 连续，
$`H:[0,1]\times\partial U\to(\mathbb C\times E)\setminus\{0\}` 连续，
且在 $`\partial U` 上有 $`H(0,(z,y))=(V(z),y)` 与 $`H(1,x)=F(x)`，
则 $`F` 在 $`U` 中有零点。 -/
theorem exists_zero_of_product_winding {V : ℂ → ℂ} {F : ℂ × E → ℂ × E}
    {H : ℝ → ℂ × E → ℂ × E} (hv : ContinuousOn V X)
    (hd : boundaryWinding V ≠ 0) (hf : ContinuousOn F (closedBall 0 1))
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ sphere 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, H t x ≠ 0)
    (h₀ : ∀ x ∈ sphere (0 : ℂ × E) 1, H 0 x = (V x.1,x.2))
    (h₁ : ∀ x ∈ sphere (0 : ℂ × E) 1, H 1 x = F x) :
    ∃ x ∈ ball (0 : ℂ × E) 1, F x = 0 := by
  let U : Opens (ℂ × E) := ⟨ball 0 1,isOpen_ball⟩
  let v : C(ℂ, ℂ) := ⟨V ∘ radialRetraction 1,
    hv.comp_continuous (lipschitzWith_radialRetraction zero_le_one).continuous
      (radialRetraction_mem_closedBall zero_le_one)⟩
  let f : C(ℂ × E, ℂ × E) := ⟨F ∘ radialRetraction 1,
    hf.comp_continuous (lipschitzWith_radialRetraction zero_le_one).continuous
      (radialRetraction_mem_closedBall zero_le_one)⟩
  have hvn (z : ℂ) (hz : 1 ≤ ‖z‖) : v z ≠ 0 := by
    apply (boundaryWinding_regular hd).2 (radialRetraction 1 z)
    rw [mem_sphere_zero_iff_norm,norm_radialRetraction zero_le_one,min_eq_right hz]
  have heq : boundaryWinding v = boundaryWinding V := by
    apply boundaryWinding_congr
    intro z hz
    exact congrArg V (radialRetraction_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le)
  obtain ⟨o₁⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := ℂ)
    Complex.finrank_real_complex
  obtain ⟨o₂⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E)
    (show finrank ℝ E = finrank ℝ E from rfl)
  let o := o₁.prod Complex.finrank_real_complex o₂
  have hdim : finrank ℝ (ℂ × E) = 2 + finrank ℝ E := by
    rw [finrank_prod,Complex.finrank_real_complex]
  have hstart (x : ℂ × E) (hx : x ∈ sphere (0 : ℂ × E) 1) :
      H 0 x = v.prodMap (ContinuousMap.id E) x := by
    have hz : ‖x.1‖ ≤ 1 := (le_max_left ‖x.1‖ ‖x.2‖).trans (mem_sphere_zero_iff_norm.mp hx).le
    rw [h₀ x hx]
    change (V x.1,x.2) = (V (radialRetraction 1 x.1),x.2)
    rw [radialRetraction_of_norm_le hz]
  have hend (x : ℂ × E) (hx : x ∈ sphere (0 : ℂ × E) 1) : H 1 x = f x := by
    rw [h₁ x hx]
    exact congrArg F (radialRetraction_of_norm_le (mem_sphere_zero_iff_norm.mp hx).le).symm
  have h := unitBall_degree_homotopy o hdim (U := U) rfl hc hn hstart hend
  have hne := h.symm.trans_ne
    ((product_degree_eq_winding o₁ o₂ (U := U) rfl hvn).trans_ne (heq.trans_ne hd))
  obtain ⟨x,hx,hfx⟩ := o.exists_mem_apply_eq_of_localDegree_restrict_ne_zero o hdim hdim hne
  refine ⟨x,hx,?_⟩
  change F (radialRetraction 1 x) = 0 at hfx
  rwa [radialRetraction_of_norm_le (mem_ball_zero_iff.mp hx).le] at hfx

end GeometricAnalysis.NegativeLiouville
end
