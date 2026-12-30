module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingCompact

set_option doc.verso true

/-!
# 单位球面上的紧同伦拼接
-/

public noncomputable section

open Filter Metric Set Real
open scoped Topology

namespace GeometricAnalysis.NegativeLiouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **从起点边界同伦延拓紧不动点**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`V:X\to\mathbb C` 连续且
$`\operatorname{wind}_Y V\ne0`，$`0<a\le1`。
设 $`K:[a,1]\times\overline U\to\mathbb C\times E` 与
$`G:[0,1]\times\partial U\to\mathbb C\times E` 连续且像相对紧，
各自均无边界不动点。若对每个 $`x=(z,y)\in\partial U`，
$`x-G(0,x)=(V(z),y)` 且 $`G(1,x)=K(a,x)`，则 $`K(1,\cdot)` 在 $`U` 内有不动点。 -/
theorem exists_fixedPoint_of_winding_join {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    {V : ℂ → ℂ} (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    {K G : ℝ → ℂ × E → ℂ × E}
    (hc : ContinuousOn (Function.uncurry K) (Icc a 1 ×ˢ closedBall 0 1))
    (hk : IsCompact (closure (Function.uncurry K '' (Icc a 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Icc a 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (hg : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ sphere 0 1))
    (hkg : IsCompact (closure (Function.uncurry G '' (Icc 0 1 ×ˢ sphere 0 1))))
    (hng : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, G t x ≠ x)
    (h₀ : ∀ x ∈ sphere (0 : ℂ × E) 1, x - G 0 x = (V x.1,x.2))
    (h₁ : ∀ x ∈ sphere (0 : ℂ × E) 1, G 1 x = K a x) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  let f (t : ℝ) := a + (1 - a) * (2 * t - 1)
  let L (t : ℝ) (x : ℂ × E) := if 2*t ≤ 1 then G (2*t) x else K (f t) x
  let A : Set (ℝ × ℂ × E) := Icc 0 (1/2) ×ˢ sphere 0 1
  let B : Set (ℝ × ℂ × E) := (Icc (1/2) 1 ×ˢ sphere 0 1) ∪ ({1} ×ˢ closedBall 0 1)
  have hsub : windingSide E ⊆ A ∪ B := by
    rintro ⟨t,x⟩ (⟨ht,hx⟩|⟨ht,hx⟩)
    · change t ∈ Icc (0 : ℝ) 1 at ht
      rcases le_total t (1/2) with hl|hl
      · exact Or.inl ⟨⟨ht.1,hl⟩,hx⟩
      exact Or.inr (Or.inl ⟨⟨hl,ht.2⟩,hx⟩)
    exact Or.inr (Or.inr ⟨ht,hx⟩)
  have hleft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1/2)) : 2*t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hright (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) 1) : f t ∈ Icc a 1 := by
    have hstep : 2*t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2) hstep.1),
      by unfold f; nlinarith [ha.2,hstep.2]⟩
  let α (p : ℝ × ℂ × E) := (2*p.1,p.2)
  let β (p : ℝ × ℂ × E) := (f p.1,p.2)
  have hmA : MapsTo α A (Icc 0 1 ×ˢ sphere 0 1) := fun _ hp ↦ ⟨hleft _ hp.1,hp.2⟩
  have hmB : MapsTo β B (Icc a 1 ×ˢ closedBall 0 1) := by
    rintro ⟨t,x⟩ (⟨ht,hx⟩|⟨ht,hx⟩)
    · exact ⟨hright t ht,sphere_subset_closedBall hx⟩
    change t = 1 at ht
    exact ⟨hright t (by rw [ht]; norm_num),hx⟩
  have heA : EqOn (Function.uncurry L) (Function.uncurry G ∘ α) A := by
    intro p hp
    exact ite_eq_left (hleft p.1 hp.1).2
  have heB : EqOn (Function.uncurry L) (Function.uncurry K ∘ β) B := by
    rintro ⟨t,x⟩ h
    change L t x = K (f t) x
    unfold L
    split_ifs with ht
    · rcases h with ⟨hu,hx⟩|⟨hu,hx⟩
      · change t ∈ Icc (1/2 : ℝ) 1 at hu
        have he : 2*t = 1 := by linarith [hu.1]
        simpa [f,he] using h₁ x hx
      change t = 1 at hu
      linarith
    rfl
  have hcA := (hg.comp (show ContinuousOn α A by unfold α; fun_prop) hmA).congr heA
  have hcB := (hc.comp (show ContinuousOn β B by unfold β f; fun_prop) hmB).congr heB
  have hcL := (hcA.union_of_isClosed hcB (isClosed_Icc.prod isClosed_sphere)
    ((isClosed_Icc.prod isClosed_sphere).union (isClosed_singleton.prod isClosed_closedBall))).mono
      hsub
  have hkL : IsCompact (closure (Function.uncurry L '' windingSide E)) := by
    apply (hkg.union hk).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hkg.union hk).isClosed
    rintro _ ⟨p,hp,rfl⟩
    rcases hsub hp with h|h
    · exact Or.inl (subset_closure ⟨α p,hmA h,(heA h).symm⟩)
    exact Or.inr (subset_closure ⟨β p,hmB h,(heB h).symm⟩)
  have hnL (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℂ × E) (hx : x ∈ sphere 0 1) :
      L t x ≠ x := by
    unfold L
    split_ifs with h
    · exact hng _ (hleft t ⟨ht.1,by linarith⟩) x hx
    exact hn _ (hright t ⟨by linarith,ht.2⟩) x hx
  have hL₀ (x : ℂ × E) (hx : x ∈ sphere 0 1) : x - L 0 x = (V x.1,x.2) := by
    simpa [L] using h₀ x hx
  obtain ⟨x,hx,hfix⟩ := exists_fixedPoint_of_winding_side hv hd hcL hkL hnL hL₀
  refine ⟨x,hx,?_⟩
  norm_num [L,f] at hfix
  exact hfix

/-- **任意半径的紧算子延拓**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`V:X\to\mathbb C` 连续，
$`\operatorname{wind}_Y V\ne0`，$`0<a\le1,\ R>0`。
设 $`F:[a,1]\times\overline B_E(0,R)\to E` 与
$`G:[0,1]\times\partial U\to\mathbb C\times E` 连续且像相对紧，
各自均无边界不动点。若对每个 $`x=(z,y)\in\partial U`，
$`x-G(0,x)=(V(z),y)` 且 $`G(1,x)=(0,F(a,Ry)/R)`，
则 $`F(1,\cdot)` 在 $`B_E(0,R)` 内有不动点。 -/
theorem exists_fixedPoint_of_radius_winding {a R : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hR : 0 < R)
    {V : ℂ → ℂ} (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    {F : ℝ → E → E} {G : ℝ → ℂ × E → ℂ × E}
    (hc : ContinuousOn (Function.uncurry F) (Icc a 1 ×ˢ closedBall 0 R))
    (hk : IsCompact (closure (Function.uncurry F '' (Icc a 1 ×ˢ closedBall 0 R))))
    (hn : ∀ t ∈ Icc a 1, ∀ x ∈ sphere (0 : E) R, F t x ≠ x)
    (hg : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ sphere 0 1))
    (hkg : IsCompact (closure (Function.uncurry G '' (Icc 0 1 ×ˢ sphere 0 1))))
    (hng : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, G t x ≠ x)
    (h₀ : ∀ x ∈ sphere (0 : ℂ × E) 1, x - G 0 x = (V x.1,x.2))
    (h₁ : ∀ x ∈ sphere (0 : ℂ × E) 1, G 1 x = (0,R⁻¹ • F a (R • x.2))) :
    ∃ y ∈ ball (0 : E) R, F 1 y = y := by
  let K (t : ℝ) (x : ℂ × E) := ((0 : ℂ),R⁻¹ • F t (R • x.2))
  let β (p : ℝ × ℂ × E) := (p.1,R • p.2.2)
  let Q (y : E) := ((0 : ℂ),R⁻¹ • y)
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hm : MapsTo β (Icc a 1 ×ˢ closedBall 0 1) (Icc a 1 ×ˢ closedBall 0 R) := by
    intro p hp
    refine ⟨hp.1,mem_closedBall_zero_iff.mpr ?_⟩
    change ‖R • p.2.2‖ ≤ R
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le ((le_max_right ‖p.2.1‖ ‖p.2.2‖).trans
      (mem_closedBall_zero_iff.mp hp.2))
  have hcK : ContinuousOn (Function.uncurry K) (Icc a 1 ×ˢ closedBall 0 1) :=
    hQ.comp_continuousOn (hc.comp (show ContinuousOn β _ by unfold β; fun_prop) hm)
  have hkK : IsCompact (closure (Function.uncurry K '' (Icc a 1 ×ˢ closedBall 0 1))) := by
    apply (hk.image hQ).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hk.image hQ).isClosed
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,subset_closure ⟨_,hm hp,rfl⟩,rfl⟩
  have hfix (t : ℝ) (x : ℂ × E) (he : K t x = x) : F t (R • x.2) = R • x.2 := by
    have h : R⁻¹ • F t (R • x.2) = x.2 := congrArg Prod.snd he
    simpa only [smul_inv_smul₀ hR.ne'] using congrArg (R • ·) h
  have hnK (t : ℝ) (ht : t ∈ Icc a 1) (x : ℂ × E) (hx : x ∈ sphere 0 1) :
      K t x ≠ x := by
    intro he
    have hz : (0 : ℂ) = x.1 := congrArg Prod.fst he
    have hmax := mem_sphere_zero_iff_norm.mp hx
    rw [Prod.norm_def,← hz,norm_zero,max_eq_right (norm_nonneg _)] at hmax
    apply hn t ht _ _ (hfix t x he)
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg hR.le,hmax,mul_one]
  obtain ⟨x,hx,he⟩ := exists_fixedPoint_of_winding_join ha hv hd hcK hkK hnK hg hkg hng h₀ h₁
  refine ⟨R • x.2,mem_ball_zero_iff.mpr ?_,hfix 1 x he⟩
  rw [norm_smul,Real.norm_of_nonneg hR.le]
  exact mul_lt_of_lt_one_right hR ((le_max_right ‖x.1‖ ‖x.2‖).trans_lt (mem_ball_zero_iff.mp hx))

end GeometricAnalysis.NegativeLiouville
end
