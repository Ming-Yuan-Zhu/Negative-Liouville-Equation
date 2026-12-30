module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingProduct
import TauCeti.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.EMetricSpace.Paracompact

set_option doc.verso true

/-!
# 紧映射的有限维逼近与边界绕数判据
-/

public noncomputable section

open Filter Metric Set Module
open scoped Topology

namespace GeometricAnalysis.NegativeLiouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **保持原点的有限维一致逼近**　实赋范空间 $`E` 中给定紧集 $`K` 和 $`\varepsilon>0`。
存在有限维子空间 $`M` 及连续映射 $`P:E\to M` 使得 $`P(0)=0` 且
$`\forall x\in K,\ \|P(x)-x\|\le\varepsilon`。 -/
theorem compact_approx_zero {K : Set E} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ M : Submodule ℝ E, FiniteDimensional ℝ M ∧ ∃ P : C(E,M), P 0 = 0 ∧
      ∀ x ∈ K, dist (P x : E) x ≤ ε := by
  let L := insert (0 : E) K
  have hl : IsCompact L := hk.insert _
  have : CompactSpace L := isCompact_iff_compactSpace.mp hl
  obtain ⟨s,ρ,hρ⟩ := ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le
    ⟨((↑) : L → E),continuous_subtypeVal⟩ (half_pos he)
  let T : Set E := (↑) '' (s : Set L)
  let M := Submodule.span ℝ T
  have hfin : T.Finite := s.finite_toSet.image _
  have hM : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ hfin
  let p : L → E := fun x ↦ ∑ᶠ k : s, ρ k x • ((k : L) : E)
  have hp (x : L) : p x ∈ M := by
    simp only [p,finsum_eq_sum_of_fintype]
    exact M.sum_mem fun k _ ↦ M.smul_mem _
      (Submodule.subset_span (show ((k : L) : E) ∈ T from ⟨k,k.property,rfl⟩))
  have hpc : Continuous p := by
    simp only [p,finsum_eq_sum_of_fintype]
    fun_prop
  let q : C(L,M) := ⟨fun x ↦ ⟨p x,hp x⟩,hpc.subtype_mk _⟩
  have : TietzeExtension.{0} M := TietzeExtension.of_homeo
    ((finBasis ℝ M).equivFun.toContinuousLinearEquiv.toHomeomorph)
  obtain ⟨g,hg⟩ := q.exists_restrict_eq hl.isClosed
  refine ⟨M,hM,⟨fun x ↦ g x - g 0,by fun_prop⟩,sub_self _,?_⟩
  have h (x : E) (hx : x ∈ L) : dist (g x : E) x ≤ ε / 2 := by
    have h' : g x = q ⟨x,hx⟩ := DFunLike.congr_fun hg ⟨x,hx⟩
    rw [h']
    exact hρ ⟨x,hx⟩
  intro x hx
  change dist ((g x : E) - (g 0 : E)) x ≤ ε
  calc
    _ ≤ dist ((g x : E) - (g 0 : E)) (g x : E) + dist (g x : E) x := dist_triangle _ _ _
    _ = dist (g 0 : E) 0 + dist (g x : E) x := by
      rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,dist_zero_right]
    _ ≤ ε / 2 + ε / 2 := add_le_add (h 0 (mem_insert _ _)) (h x (mem_insert_of_mem _ hx))
    _ = ε := add_halves _

omit [NormedSpace ℝ E] in
/-- **紧像变形的位移下界**　设 $`A` 为 $`[0,1]\times E` 的闭子集，
$`f:A\to E` 连续，像包含在紧集 $`K` 中。若 $`\forall(t,x)\in A,\ f(t,x)\ne x`，
则存在 $`\delta>0` 使 $`\forall(t,x)\in A,\ \|f(t,x)-x\|\ge\delta`。 -/
theorem compact_displacement_gap {A : Set (ℝ × E)} {f : ℝ × E → E} {K : Set E}
    (ha : IsClosed A) (hp : ∀ p ∈ A, p.1 ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn f A) (hk : IsCompact K) (hf : MapsTo f A K)
    (hne : ∀ p ∈ A, f p ≠ p.2) :
    ∃ δ > 0, ∀ p ∈ A, δ ≤ dist (f p) p.2 := by
  by_contra! h
  choose p hpA hdist using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨q,_,σ,hσ,ht⟩ := (isCompact_Icc.prod hk).tendsto_subseq
    (x := fun n ↦ ((p n).1,f (p n))) (fun n ↦ ⟨hp (p n) (hpA n),hf (hpA n)⟩)
  have hconv : Tendsto (p ∘ σ) atTop (𝓝 q) := by
    refine ht.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop))
    intro n
    simpa [Prod.dist_eq] using (hdist (σ n)).le
  have hm : ∀ᶠ n in atTop, (p ∘ σ) n ∈ A := Eventually.of_forall fun n ↦ hpA _
  have hq := ha.mem_of_tendsto hconv hm
  have hfq : Tendsto (f ∘ p ∘ σ) atTop (𝓝 (f q)) :=
    (hc q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hconv,hm⟩)
  exact hne q hq (tendsto_nhds_unique hfq (continuous_snd.continuousAt.tendsto.comp ht))

/-- **侧面和末端**　$`[0,1]\times\partial U\cup\{1\}\times\overline U`，
其中 $`U` 为 $`\mathbb C\times E` 的开单位球。 -/
@[expose] def windingSide (E : Type) [NormedAddCommGroup E] : Set (ℝ × ℂ × E) :=
  (Icc 0 1 ×ˢ sphere 0 1) ∪ ({1} ×ˢ closedBall 0 1)

/-- **紧变形的乘积绕数判据**　实赋范空间 $`E` 可无限维，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，
$`A=([0,1]\times\partial U)\cup(\{1\}\times\overline U)`。
若 $`V:X\to\mathbb C` 连续且 $`\operatorname{wind}_Y V\ne0`，
$`K:A\to\mathbb C\times E` 连续且像相对紧，
$`(z,y)-K(0,(z,y))=(V(z),y)` 于 $`\partial U`，
且 $`K(t,x)\ne x` 于 $`[0,1]\times\partial U`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_winding_side {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (windingSide E))
    (hk : IsCompact (closure (Function.uncurry K '' windingSide E)))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (h₀ : ∀ x ∈ sphere (0 : ℂ × E) 1, x - K 0 x = (V x.1,x.2)) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  by_contra! h
  have hne (p : ℝ × ℂ × E) (hp : p ∈ windingSide E) : K p.1 p.2 ≠ p.2 := by
    rcases p with ⟨t,x⟩
    rcases hp with ⟨ht,hx⟩|⟨ht,hx⟩
    · exact hn t ht x hx
    change t = 1 at ht
    subst t
    rcases (mem_closedBall.mp hx).lt_or_eq with hlt|heq
    · exact h x (mem_ball.mpr hlt)
    exact hn 1 (right_mem_Icc.mpr zero_le_one) x (mem_sphere.mpr heq)
  have hA : IsClosed (windingSide E) := (isClosed_Icc.prod isClosed_sphere).union
    (isClosed_singleton.prod isClosed_closedBall)
  have ht (p : ℝ × ℂ × E) (hp : p ∈ windingSide E) : p.1 ∈ Icc (0 : ℝ) 1 := by
    rcases hp with hp|hp
    · exact hp.1
    rw [show p.1 = 1 from hp.1]
    exact right_mem_Icc.mpr zero_le_one
  have hm : MapsTo (Function.uncurry K) (windingSide E)
      (closure (Function.uncurry K '' windingSide E)) :=
    fun x hx ↦ subset_closure (mem_image_of_mem _ hx)
  obtain ⟨δ,hδ,hgap⟩ := compact_displacement_gap hA ht hc hk hm hne
  obtain ⟨M,hM,P,hP,he⟩ := compact_approx_zero (hk.image continuous_snd) (half_pos hδ)
  let j : ℂ × M → ℂ × E := fun x ↦ (x.1,(x.2 : E))
  have hj : Continuous j := by unfold j; fun_prop
  have hnorm (x : ℂ × M) : ‖j x‖ = ‖x‖ := by rw [Prod.norm_def,Prod.norm_def]; rfl
  have hjs (x : ℂ × M) (hx : x ∈ sphere 0 1) : j x ∈ sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr ((hnorm x).trans (mem_sphere_zero_iff_norm.mp hx))
  let Q : ℂ × E → ℂ × M := fun y ↦ (y.1,P y.2)
  have hQ : Continuous Q := by unfold Q; fun_prop
  let G : ℝ → ℂ × M → ℂ × M := fun t x ↦ x - Q (K t (j x))
  have hG : ContinuousOn (Function.uncurry G) (windingSide M) := by
    have hmaps : MapsTo (fun p : ℝ × ℂ × M ↦ (p.1,j p.2)) (windingSide M) (windingSide E) := by
      rintro ⟨t,x⟩ (⟨ht',hx⟩ | ⟨ht',hx⟩)
      · exact Or.inl ⟨ht',hjs x hx⟩
      exact Or.inr ⟨ht',mem_closedBall_zero_iff.mpr
        ((hnorm x).trans_le (mem_closedBall_zero_iff.mp hx))⟩
    exact continuous_snd.continuousOn.sub
      (hQ.comp_continuousOn (hc.comp (by fun_prop) hmaps))
  have hGn (t : ℝ) (x : ℂ × M) (hx : (t,x) ∈ windingSide M) : G t x ≠ 0 := by
    intro hx₀
    have hxq : x = Q (K t (j x)) := sub_eq_zero.mp hx₀
    have hy : (t,j x) ∈ windingSide E := by
      rcases hx with hx|hx
      · exact Or.inl ⟨hx.1,hjs x hx.2⟩
      exact Or.inr ⟨hx.1,mem_closedBall_zero_iff.mpr
        ((hnorm x).trans_le (mem_closedBall_zero_iff.mp hx.2))⟩
    let y := K t (j x)
    have hxy : dist (j x) y ≤ δ / 2 := by
      rw [hxq]
      change dist (y.1,(P y.2 : E)) y ≤ _
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact he y.2 ⟨y,hm hy,rfl⟩
    exact (half_lt_self hδ).not_ge ((hgap _ hy).trans ((dist_comm y (j x)).trans_le hxy))
  have hG₀ (x : ℂ × M) (hx : x ∈ sphere 0 1) : G 0 x = (V x.1,x.2) := by
    have hx₀ := h₀ (j x) (hjs x hx)
    have h₁ : x.1 - (K 0 (j x)).1 = V x.1 := congrArg Prod.fst hx₀
    have h₂ : (x.2 : E) - (K 0 (j x)).2 = x.2 := congrArg Prod.snd hx₀
    have hzero : (K 0 (j x)).2 = 0 := sub_eq_self.mp h₂
    exact Prod.ext h₁ (show x.2 - P (K 0 (j x)).2 = x.2 by rw [hzero,hP,sub_zero])
  have hG₁ : ContinuousOn (G 1) (closedBall 0 1) :=
    hG.comp (f := fun x ↦ (1,x)) (by fun_prop) fun _ hx ↦ Or.inr ⟨rfl,hx⟩
  obtain ⟨x,hx,hx'⟩ := exists_zero_of_product_winding hv hd hG₁ (H := G)
    (hG.mono subset_union_left) (fun t ht' x hx ↦ hGn t x (Or.inl ⟨ht',hx⟩))
    hG₀ (fun _ _ ↦ rfl)
  exact hGn 1 x (Or.inr ⟨rfl,ball_subset_closedBall hx⟩) hx'

/-- **非零绕数起点的紧不动点延拓**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`V:X\to\mathbb C` 连续且
$`\operatorname{wind}_Y V\ne0`。若 $`K:[0,1]\times\overline U\to\mathbb C\times E`
连续且像相对紧，$`(z,y)-K(0,(z,y))=(V(z),y)` 于 $`\partial U`，
且 $`K(t,x)\ne x` 于 $`[0,1]\times\partial U`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_product_winding {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ closedBall 0 1))
    (hk : IsCompact (closure (Function.uncurry K '' (Icc 0 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (h₀ : ∀ x ∈ sphere (0 : ℂ × E) 1, x - K 0 x = (V x.1,x.2)) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  have hsub : windingSide E ⊆ (Icc 0 1 ×ˢ closedBall 0 1) := by
    rintro p (h|h)
    · exact ⟨h.1,sphere_subset_closedBall h.2⟩
    refine ⟨?_,h.2⟩
    rw [show p.1 = 1 from h.1]
    exact right_mem_Icc.mpr zero_le_one
  exact exists_fixedPoint_of_winding_side hv hd (hc.mono hsub)
    (hk.of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub))) hn h₀

end GeometricAnalysis.NegativeLiouville
end
