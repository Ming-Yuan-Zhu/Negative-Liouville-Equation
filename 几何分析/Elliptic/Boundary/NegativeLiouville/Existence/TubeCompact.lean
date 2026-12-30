module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Original

set_option doc.verso true

/-!
# 沿紧参数族作横向缩放的紧性
-/

public noncomputable section
open Filter Set Metric
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **闭盘参数的紧算子族在单位球上的集体紧性**　设 $`V` 为实赋范空间，映射
$`L:\overline D\to\mathcal L(V)` 关于算子范数连续。若对每个 $`z\in\overline D`，
$`L(z)` 为紧线性算子，则 $`\{L(z)y:|z|\le1,\ \|y\|\le1\}` 在 $`V` 中闭包紧。 -/
theorem tube_collective {L : ℂ → (V →L[ℝ] V)} (hL : ContinuousOn L X)
    (hk : ∀ z ∈ X, IsCompactOperator (L z)) :
    IsCompact (closure ((fun p : ℂ × V ↦ L p.1 p.2) '' (X ×ˢ closedBall (0:V) 1))) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hm (n : ℕ) : ∃ z ∈ X, ∃ y ∈ closedBall (0:V) 1, dist (L z y) (u n) < d n := by
    obtain ⟨v,⟨⟨z,y⟩,hzy,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (hu n) (d n) (hd n)
    exact ⟨z,hzy.1,y,hzy.2,(dist_comm _ _).trans_lt hv⟩
  choose z hz y hy he using hm
  obtain ⟨p,hp,σ,hσ,hs⟩ := (isCompact_closedBall _ _).tendsto_subseq hz
  have hLz : Tendsto (fun n ↦ L (z (σ n))) atTop (𝓝 (L p)) :=
    (hL p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun _ ↦ hz _⟩)
  have hm' : ∀ n, L p (y (σ n)) ∈ closure (L p '' closedBall (0:V) 1) :=
    fun n ↦ subset_closure ⟨_,hy _,rfl⟩
  obtain ⟨v,_,τ,hτ,hv⟩ := ((hk p hp).isCompact_closure_image_closedBall 1).tendsto_subseq hm'
  have ht' : Tendsto (fun n ↦ ‖L p - L (z (σ n))‖ + d (σ n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := L p)).sub hLz).norm.add (ht.comp hσ.tendsto_atTop)
  have he' (n : ℕ) :
      dist (L p (y (σ n))) (u (σ n)) ≤ ‖L p - L (z (σ n))‖ + d (σ n) := by
    refine (dist_triangle _ (L (z (σ n)) (y (σ n))) _).trans (add_le_add ?_ (he _).le)
    rw [dist_eq_norm,← sub_apply]
    exact ((L p - L (z (σ n))).le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp (hy _)))
  have htv : Tendsto (u ∘ (σ ∘ τ)) atTop (𝓝 v) :=
    hv.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ he' (τ n))
      (ht'.comp hτ.tendsto_atTop))
  exact ⟨v,isClosed_closure.mem_of_tendsto htv (Eventually.of_forall fun _ ↦ hu _),
    σ ∘ τ,hσ.comp hτ,htv⟩

/-- **横向缩放的代数分解**　设 $`V` 为实赋范空间，
$`R:\mathbb R\times V\to V,D,B\in\mathcal L(V)` 满足 $`BD=I`。
若 $`C,t>0`，取 $`p\in\mathbb R\times V,y\in V,q=p+t(1,Cy)`，
记 $`f(x)=x_2-R(x)`。则
$`y-(Ct)^{-1}B(R(q)-R(p))=(Ct)^{-1}B(f(q)-f(p))-B((I-D)y)`。 -/
theorem tube_decomposition {D B : V →L[ℝ] V} (hi : ∀ y, B (D y) = y)
    (R : ℝ × V → V) (p : ℝ × V) (y : V) {C t : ℝ} (hc : 0 < C) (ht : 0 < t) :
    let q := p + t • ((1:ℝ),C • y)
    let f := fun x : ℝ × V ↦ x.2 - R x
    y - (C*t)⁻¹ • B (R q - R p) =
      (C*t)⁻¹ • B (f q - f p) - B ((ContinuousLinearMap.id ℝ V - D) y) := by
  intro q f
  have h : f q - f p = (C*t) • y - (R q - R p) := by
    change p.2 + t • (C • y) - R q - (p.2 - R p) = _
    rw [smul_smul,mul_comm]
    abel
  rw [h,map_sub B ((C*t) • y),map_smul,smul_sub,inv_smul_smul₀ (mul_pos hc ht).ne']
  change _ = _ - B (y - D y)
  rw [map_sub B y,hi]
  abel

/-- **正参数区间上的横向紧性**　设 $`V` 为实赋范空间，$`p:\overline D\to
\mathbb R\times V` 连续，$`D,B:\overline D\to\mathcal L(V)` 关于算子范数连续，
对每个 $`z\in\overline D` 有 $`I-D(z)` 为紧算子且 $`B(z)D(z)=I`。
假设 $`R:\mathbb R\times V\to V` 满足 $`x\mapsto x_2-R(x)` 将每个有界集映到
相对紧集。对任意 $`C,s>0`，映射
$`(t,z,y)\mapsto y-(Ct)^{-1} B(z)(R(p(z)+t(1,Cy))-R(p(z)))`
在 $`s\le t\le1,|z|\le1,\|y\|\le1` 上的像在 $`V` 中闭包紧。 -/
theorem tube_compact {R : ℝ × V → V} {p : ℂ → ℝ × V} {D B : ℂ → (V →L[ℝ] V)}
    (hp : ContinuousOn p X) (hD : ContinuousOn D X) (hB : ContinuousOn B X)
    (hd : ∀ z ∈ X, IsCompactOperator (ContinuousLinearMap.id ℝ V - D z))
    (hi : ∀ z ∈ X, ∀ y, B z (D z y) = y)
    (hr : ∀ A : Set (ℝ × V), Bornology.IsBounded A →
      IsCompact (closure ((fun q ↦ q.2 - R q) '' A)))
    {C : ℝ} (hc : 0 < C) {s : ℝ} (hs : 0 < s) :
    IsCompact (closure ((fun q : ℝ × ℂ × V ↦
      let t := q.1
      let z := q.2.1
      let y := q.2.2
      y - (C*t)⁻¹ • B z (R (p z + t • ((1:ℝ), C • y)) - R (p z))) ''
        (Icc s 1 ×ˢ X ×ˢ closedBall (0:V) 1))) := by
  have hx : IsCompact X := isCompact_closedBall _ _
  obtain ⟨r,hr'⟩ := hx.exists_bound_of_continuousOn hp
  let A := closedBall (0:ℝ × V) (r + max 1 C)
  let f := fun x : ℝ × V ↦ x.2 - R x
  let K := closure (f '' A)
  let L := fun z ↦ ContinuousLinearMap.id ℝ V - D z
  let M := closure ((fun q : ℂ × V ↦ L q.1 q.2) '' (X ×ˢ closedBall (0:V) 1))
  have hK : IsCompact K := hr A isBounded_closedBall
  have hM : IsCompact M := tube_collective (L := L) (continuousOn_const.sub hD) hd
  let S := Icc s 1 ×ˢ X ×ˢ K ×ˢ K ×ˢ M
  have hS : IsCompact S :=
    isCompact_Icc.prod (hx.prod (hK.prod (hK.prod hM)))
  let G := fun q : ℝ × ℂ × V × V × V ↦
    (C*q.1)⁻¹ • B q.2.1 (q.2.2.1 - q.2.2.2.1) - B q.2.1 q.2.2.2.2
  have hG : ContinuousOn G S := by
    have h₁ : ContinuousOn (fun q : ℝ × ℂ × V × V × V ↦ B q.2.1) S :=
      hB.comp (by fun_prop) (fun _ h ↦ h.2.1)
    have h₂ : ContinuousOn (fun q : ℝ × ℂ × V × V × V ↦ (C*q.1)⁻¹) S :=
      (continuousOn_const.mul continuousOn_fst).inv₀
        (fun q h ↦ (mul_pos hc (hs.trans_le h.1.1)).ne')
    exact (h₂.smul (h₁.clm_apply (by fun_prop))).sub (h₁.clm_apply (by fun_prop))
  have hG' := hS.image_of_continuousOn hG
  apply hG'.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hG'.isClosed
  rintro _ ⟨⟨t,z,y⟩,⟨ht,hz,hy⟩,rfl⟩
  have ht' := hs.trans_le ht.1
  have hm : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have hp₀ : p z ∈ A := mem_closedBall_zero_iff.mpr ((hr' z hz).trans (le_add_of_nonneg_right hm))
  let q := p z + t • ((1:ℝ), C • y)
  have hq : q ∈ A := by
    apply mem_closedBall_zero_iff.mpr
    refine (norm_add_le _ _).trans (add_le_add (hr' z hz) ?_)
    rw [norm_smul,Real.norm_of_nonneg ht'.le,Prod.norm_def,norm_one,norm_smul,
      Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_left (by positivity) ht.2).trans
      (max_le_max le_rfl (mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.mp hy)))
  refine ⟨(t,z,f q,f (p z),L z y),⟨ht,hz,subset_closure ⟨q,hq,rfl⟩,
    subset_closure ⟨p z,hp₀,rfl⟩,subset_closure ⟨(z,y),⟨hz,hy⟩,rfl⟩⟩,?_⟩
  exact (tube_decomposition (hi z hz) R (p z) y hc ht').symm

end GeometricAnalysis.NegativeLiouville
end

