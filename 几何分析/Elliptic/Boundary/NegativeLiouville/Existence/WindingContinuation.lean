module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingCompact
import Mathlib.Tactic.Module
import Mathlib.Topology.TietzeExtension

set_option doc.verso true

/-!
# 小扰动起点的紧变形延拓
-/

public noncomputable section

open Filter Metric Set Module
open scoped Topology

namespace GeometricAnalysis.NegativeLiouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **从可直线变形的乘积起点延拓不动点**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`V:X\to\mathbb C` 连续且
$`\operatorname{wind}_Y V\ne0`，$`D(z,y)=(V(z),y)`。
若 $`K:[0,1]\times\overline U\to\mathbb C\times E` 连续且像相对紧，
$`K(t,x)\ne x` 于 $`[0,1]\times\partial U`，
且 $`D(x)+r(x-K(0,x)-D(x))\ne0` 于 $`[0,1]\times\partial U`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_product_winding_segment {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ closedBall 0 1))
    (hk : IsCompact (closure (Function.uncurry K '' (Icc 0 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (h₀ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1,
      (V x.1,x.2) + r • (x - K 0 x - (V x.1,x.2)) ≠ 0) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  let T := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ × E) 1
  let M (x : ℂ × E) := (x.1 - V x.1,(0 : E))
  let A := (fun z : ℂ ↦ (z - V z,(0 : E))) '' X
  let B := closure (Function.uncurry K '' T)
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_id.sub hv).prodMk continuousOn_const)
  have hz (x : ℂ × E) (hx : x ∈ closedBall 0 1) : x.1 ∈ X :=
    mem_closedBall_zero_iff.mpr
      ((le_max_left ‖x.1‖ ‖x.2‖).trans (mem_closedBall_zero_iff.mp hx))
  have hM : ContinuousOn M (closedBall 0 1) :=
    (continuous_fst.continuousOn.sub
      (hv.comp continuous_fst.continuousOn fun x ↦ hz x)).prodMk continuousOn_const
  have hD (x : ℂ × E) : x - M x = (V x.1,x.2) := by
    apply Prod.ext <;> simp [M]
  let r (t : ℝ) := min 1 (2 * t)
  let s (t : ℝ) := max 0 (2 * t - 1)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : r t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg (by norm_num) ht.1), min_le_left _ _⟩
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : s t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [ht.2])⟩
  let L (t : ℝ) (x : ℂ × E) := M x + r t • (K (s t) x - M x)
  have hc' : ContinuousOn (Function.uncurry L) T := by
    have hcm : ContinuousOn (fun p : ℝ × ℂ × E ↦ M p.2) T :=
      hM.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    have hck : ContinuousOn (fun p : ℝ × ℂ × E ↦ K (s p.1) p.2) T :=
      hc.comp (s := T) (f := fun p : ℝ × ℂ × E ↦ (s p.1,p.2)) (by unfold s; fun_prop)
        fun _ hp ↦ ⟨hs _ hp.1,hp.2⟩
    exact hcm.add (ContinuousOn.smul (f := fun p ↦ r p.1)
      (by unfold r; fun_prop) (hck.sub hcm))
  have hk' : IsCompact (closure (Function.uncurry L '' T)) := by
    let J (p : ℝ × (ℂ × E) × (ℂ × E)) := p.2.1 + p.1 • (p.2.2 - p.2.1)
    have hJ : IsCompact (J '' (Icc 0 1 ×ˢ A ×ˢ B)) :=
      (isCompact_Icc.prod (hA.prod hk)).image (by unfold J; fun_prop)
    apply hJ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hJ.isClosed
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨(r t,M x,K (s t) x),⟨hr t ht,⟨x.1,hz x hx,rfl⟩,
      subset_closure ⟨(s t,x),⟨hs t ht,hx⟩,rfl⟩⟩,rfl⟩
  have hn' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℂ × E) (hx : x ∈ sphere 0 1) :
      L t x ≠ x := by
    rcases le_total 1 (2 * t) with h|h
    · simpa [L,r,min_eq_left h] using hn (s t) (hs t ht) x hx
    intro heq
    have hh := h₀ (r t) (hr t ht) x hx
    rw [← hD] at hh
    apply hh
    unfold L at heq
    rw [show s t = 0 by exact max_eq_left (sub_nonpos.mpr h)] at heq
    rw [sub_sub_sub_cancel_left, ← neg_sub (K 0 x),smul_neg,← sub_eq_add_neg]
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr heq.symm)
  have hL₀ (x : ℂ × E) (_ : x ∈ sphere 0 1) : x - L 0 x = (V x.1,x.2) := by
    simpa [L,r] using hD x
  obtain ⟨x,hx,hfix⟩ := exists_fixedPoint_of_product_winding hv hd hc' hk' hn' hL₀
  refine ⟨x,hx,?_⟩
  norm_num [L,r,s] at hfix
  exact hfix

/-- **正比例误差排除线段零点**　设 $`u,v\in E`，$`E` 为实赋范空间，
$`0<b` 且 $`\|bu-v\|<\|v\|`。则对 $`0\le r\le 1` 有 $`v+r(u-v)\ne0`。 -/
theorem segment_ne_zero_of_scaled_error {u v : E} {b r : ℝ} (hb : 0 < b)
    (he : ‖b • u - v‖ < ‖v‖) (hr : r ∈ Icc (0 : ℝ) 1) :
    v + r • (u - v) ≠ 0 := by
  have hv := lt_of_le_of_lt (norm_nonneg _) he
  intro h
  by_cases h₀ : r = 0
  · simp only [h₀,zero_smul,add_zero] at h
    exact (norm_pos_iff.mp hv) h
  have hr₀ : 0 < r := hr.1.lt_of_ne (Ne.symm h₀)
  have h₁ : r • (b • u - v) = -((1 - r) * b + r) • v := by
    calc
      _ = b • (v + r • (u - v)) + -((1 - r) * b + r) • v := by module
      _ = _ := by rw [h,smul_zero,zero_add]
  have h₂ : (1 - r) * b + r ≥ r :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr.2) hb.le)
  have h₃ := congrArg norm h₁
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    abs_of_pos hr₀,abs_of_pos (hr₀.trans_le h₂)] at h₃
  exact (mul_lt_mul_of_pos_left he hr₀).not_ge
    (h₃.trans_ge (mul_le_mul_of_nonneg_right h₂ hv.le))

/-- **乘积起点的相对误差判据**　实赋范空间 $`E` 上设
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`V:X\to\mathbb C` 连续，
$`\operatorname{wind}_Y V\ne0`，$`D(z,y)=(V(z),y)`。
若 $`K:[0,1]\times\overline U\to\mathbb C\times E` 连续且像相对紧，
$`K(t,x)\ne x` 于 $`[0,1]\times\partial U`，
且 $`\|x-K(0,x)-D(x)\|<\|D(x)\|` 于 $`\partial U`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_product_winding_approx {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    (hv : ContinuousOn V X) (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ closedBall 0 1))
    (hk : IsCompact (closure (Function.uncurry K '' (Icc 0 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (he : ∀ x ∈ sphere (0 : ℂ × E) 1, ‖x - K 0 x - (V x.1,x.2)‖ < ‖(V x.1,x.2)‖) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  refine exists_fixedPoint_of_product_winding_segment hv hd hc hk hn ?_
  intro r hr x hx
  exact segment_ne_zero_of_scaled_error (b := 1) zero_lt_one (by simpa using he x hx) hr

/-- **乘积边界的分面误差判据**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`\operatorname{wind}_Y V\ne0`。
若 $`K:[0,1]\times\overline U\to\mathbb C\times E` 连续且像相对紧，
$`K(t,x)\ne x` 于 $`[0,1]\times\partial U`，并且
对每个 $`|z|=1,\ \|y\|\le1` 有某个 $`b>0` 使
$`|b(z-K_1(0,(z,y)))-V(z)|<|V(z)|`，
对每个 $`|z|\le1,\ \|y\|=1` 有 $`\|K_2(0,(z,y))\|<1`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_product_winding_faces {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ closedBall 0 1))
    (hk : IsCompact (closure (Function.uncurry K '' (Icc 0 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (h₁ : ∀ z ∈ Y, ∀ y ∈ closedBall (0 : E) 1, ∃ b : ℝ, 0 < b ∧
      ‖b • (z - (K 0 (z,y)).1) - V z‖ < ‖V z‖)
    (h₂ : ∀ z ∈ X, ∀ y ∈ sphere (0 : E) 1, ‖(K 0 (z,y)).2‖ < 1) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  have : TietzeExtension.{0} ℂ := TietzeExtension.of_homeo
    ((finBasis ℝ ℂ).equivFun.toContinuousLinearEquiv.toHomeomorph)
  have hv := (boundaryWinding_regular hd).1
  obtain ⟨W,hw⟩ := ContinuousMap.exists_restrict_eq (show IsClosed Y from isClosed_sphere)
    (⟨Y.domRestrict V,continuousOn_iff_continuous_domRestrict.mp hv⟩ : C(Y,ℂ))
  have he : EqOn W V Y := fun z hz ↦ DFunLike.congr_fun hw (⟨z,hz⟩ : Y)
  refine exists_fixedPoint_of_product_winding_segment W.continuous.continuousOn
    ((boundaryWinding_congr he).trans_ne hd) hc hk hn ?_
  rintro r hr ⟨z,y⟩ hx h
  have hmax : max ‖z‖ ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  rcases le_total ‖y‖ ‖z‖ with hle|hle
  · have hz : z ∈ Y := mem_sphere_zero_iff_norm.mpr ((max_eq_left hle).symm.trans hmax)
    have hy := mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hmax.le)
    obtain ⟨b,hb,hu⟩ := h₁ z hz y hy
    rw [← he hz] at hu
    exact segment_ne_zero_of_scaled_error hb hu hr (congrArg Prod.fst h)
  have hz : z ∈ X := mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hmax.le)
  have hy : ‖y‖ = 1 := (max_eq_right hle).symm.trans hmax
  have hu : ‖(1 : ℝ) • (y - (K 0 (z,y)).2) - y‖ < ‖y‖ := by
    simpa [hy] using h₂ z hz y (mem_sphere_zero_iff_norm.mpr hy)
  exact segment_ne_zero_of_scaled_error zero_lt_one hu hr (congrArg Prod.snd h)

/-- **避开退化端点的紧不动点延拓**　设 $`E` 为实赋范空间，
$`U=\{(z,y):|z|<1,\ \|y\|<1\}`，$`\operatorname{wind}_Y V\ne0`。
设 $`K:(0,1]\times\overline U\to\mathbb C\times E` 连续，
在各 $`[s,1]\times\overline U,\ 0<s\le1` 上的像相对紧，
且在 $`(0,1]\times\partial U` 上 $`K(t,x)\ne x`。
若在 $`|z|=1,\ \|y\|\le1` 上 $`b_s(z,y)` 最终处处为正且
$`b_s(z,y)(z-K_1(s,(z,y)))\to V(z)` 在 $`s\downarrow0` 时一致成立，
并且在 $`|z|\le1,\ \|y\|=1` 上最终处处有 $`\|K_2(s,(z,y))\|<1`，
则存在 $`x\in U` 满足 $`K(1,x)=x`。 -/
theorem exists_fixedPoint_of_winding_asymptotics {V : ℂ → ℂ} {K : ℝ → ℂ × E → ℂ × E}
    {b : ℝ → ℂ × E → ℝ} (hd : boundaryWinding V ≠ 0)
    (hc : ContinuousOn (Function.uncurry K) (Ioc 0 1 ×ˢ closedBall 0 1))
    (hk : ∀ s ∈ Ioc (0 : ℝ) 1, IsCompact
      (closure (Function.uncurry K '' (Icc s 1 ×ˢ closedBall 0 1))))
    (hn : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × E) 1, K t x ≠ x)
    (hb : ∀ᶠ s in 𝓝[>] 0, ∀ x ∈ Y ×ˢ closedBall (0 : E) 1, 0 < b s x)
    (h₁ : TendstoUniformlyOn (fun s x ↦ b s x • (x.1 - (K s x).1))
      (fun x ↦ V x.1) (𝓝[>] 0) (Y ×ˢ closedBall (0 : E) 1))
    (h₂ : ∀ᶠ s in 𝓝[>] 0, ∀ z ∈ X, ∀ y ∈ sphere (0 : E) 1, ‖(K s (z,y)).2‖ < 1) :
    ∃ x ∈ ball (0 : ℂ × E) 1, K 1 x = x := by
  obtain ⟨hv,hne⟩ := boundaryWinding_regular hd
  obtain ⟨w,hw,hmin⟩ := (isCompact_sphere _ _).exists_isMinOn ⟨1,by simp⟩ hv.norm
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨s,hs,hb',h₂',h₁'⟩ := (hev.and (hb.and (h₂.and
    (Metric.tendstoUniformlyOn_iff.mp h₁ _ (norm_pos_iff.mpr (hne w hw)))))).exists
  let f (t : ℝ) := s + (1 - s) * t
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Icc s 1 :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2) ht.1),
      by unfold f; nlinarith [hs.2,ht.2]⟩
  have hfp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ∈ Ioc 0 1 :=
    ⟨hs.1.trans_le (hf t ht).1,(hf t ht).2⟩
  let L (t : ℝ) (x : ℂ × E) := K (f t) x
  have hc' : ContinuousOn (Function.uncurry L) (Icc 0 1 ×ˢ closedBall 0 1) :=
    hc.comp (f := fun p : ℝ × ℂ × E ↦ (f p.1,p.2))
      (s := Icc 0 1 ×ˢ closedBall 0 1) (by unfold f; fun_prop)
      fun p hp ↦ ⟨hfp _ hp.1,hp.2⟩
  have hk' : IsCompact (closure (Function.uncurry L '' (Icc 0 1 ×ˢ closedBall 0 1))) := by
    apply (hk s hs).of_isClosed_subset isClosed_closure
    apply closure_mono
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(f p.1,p.2),⟨hf _ hp.1,hp.2⟩,rfl⟩
  have hL : L 0 = K s := by simp [L,f]
  have hL₁ : L 1 = K 1 := by simp [L,f]
  rw [← hL₁]
  refine exists_fixedPoint_of_product_winding_faces hd hc' hk' (fun t ht ↦ hn _ (hfp t ht)) ?_ ?_
  · rw [hL]
    intro z hz y hy
    refine ⟨b s (z,y),hb' _ ⟨hz,hy⟩,?_⟩
    rw [← dist_eq_norm,dist_comm]
    exact (h₁' (z,y) ⟨hz,hy⟩).trans_le (hmin hz)
  rw [hL]
  exact h₂'

end GeometricAnalysis.NegativeLiouville
end
