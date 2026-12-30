module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.AffineDegree

set_option doc.verso true

/-!
# 有限维逼近的起点度判据
-/

public noncomputable section

open Filter Metric Set Module TauCeti TopologicalSpace InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **有限维逼近的位移**　实赋范空间 $`E` 上给定连续族 $`F:\mathbb R\times E\to E`，
子空间 $`M\subset E` 及连续 $`P:E\to M`，在 $`\mathbb R\times M` 上取
$`(t,x)\mapsto x-P(F(t,x))`。 -/
@[expose] def projectedDisplacement (F : C(ℝ × E,E)) {M : Submodule ℝ E}
    (P : C(E,M)) : C(ℝ × M,M) :=
  ⟨fun p ↦ p.2 - P (F (p.1,p.2)), by fun_prop⟩

/-- **有限维逼近的局部度**　设 $`M\subset E` 有限维，$`o` 为同调定向，
$`F:\mathbb R\times E\to E` 与 $`P:E\to M` 连续。
取 $`\deg_o(x\mapsto x-P(F(t,x)),B_M(0,R),0)`。 -/
@[expose] def projectedDegree (F : C(ℝ × E,E)) {M : Submodule ℝ E} [FiniteDimensional ℝ M]
    (P : C(E,M)) (o : HomologicalOrientation M M (finrank ℝ M)) (t R : ℝ) : ℤ :=
  let U : Opens M := ⟨ball 0 R,isOpen_ball⟩
  (o.comap U.isOpenEmbedding').localDegree o rfl
    (((projectedDisplacement F P).curry t).restrict U) 0

/-- **有限维近似度延拓至原算子**　实赋范空间 $`E` 上设
$`F:\mathbb R\times E\to E` 连续，$`0<a\le1,\ R>0`，
$`K=\overline{F([a,1]\times\overline B_E(0,R))}` 紧，且该参数段内球面无不动点。
则存在 $`\delta>0`，使任一有限维子空间 $`M`、连续 $`P:E\to M` 与同调定向 $`o`
若满足 $`\sup_{u\in K}\|P(u)-u\|\le\delta` 且
$`\deg_o(x-P(F(a,x)),B_M(0,R),0)\ne0`，则 $`F(1,\cdot)` 在 $`B_E(0,R)` 内有不动点。 -/
theorem fixedPoint_of_projected_degree (F : C(ℝ × E,E)) {a R : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hR : 0 < R)
    (hk : IsCompact (closure (F '' (Icc a 1 ×ˢ closedBall 0 R))))
    (hn : ∀ t ∈ Icc a 1, ∀ x ∈ sphere (0 : E) R, F (t,x) ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : Submodule ℝ E) [FiniteDimensional ℝ M] (P : C(E,M))
      (o : HomologicalOrientation M M (finrank ℝ M)),
      (∀ y ∈ closure (F '' (Icc a 1 ×ˢ closedBall 0 R)), dist (P y : E) y ≤ δ) →
      projectedDegree F P o a R ≠ 0 → ∃ x ∈ ball (0 : E) R, F (1,x) = x := by
  by_cases he : ∃ x ∈ ball (0 : E) R, F (1,x) = x
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ ↦ he⟩
  let A : Set (ℝ × E) := (Icc a 1 ×ˢ sphere 0 R) ∪ ({1} ×ˢ closedBall 0 R)
  have hA : IsClosed A := (isClosed_Icc.prod isClosed_sphere).union
    (isClosed_singleton.prod isClosed_closedBall)
  have hsub : A ⊆ Icc a 1 ×ˢ closedBall 0 R := by
    rintro ⟨t,x⟩ (⟨ht,hx⟩|⟨ht,hx⟩)
    · exact ⟨ht,sphere_subset_closedBall hx⟩
    change t = 1 at ht
    subst t
    exact ⟨right_mem_Icc.mpr ha.2,hx⟩
  have ht (p : ℝ × E) (hp : p ∈ A) : p.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨ha.1.le.trans (hsub hp).1.1,(hsub hp).1.2⟩
  have hm : MapsTo F A (closure (F '' (Icc a 1 ×ˢ closedBall 0 R))) :=
    fun p hp ↦ subset_closure (mem_image_of_mem F (hsub hp))
  have hne (p : ℝ × E) (hp : p ∈ A) : F p ≠ p.2 := by
    rcases p with ⟨t,x⟩
    rcases hp with ⟨hu,hx⟩|⟨hu,hx⟩
    · exact hn t hu x hx
    change t = 1 at hu
    subst t
    rcases (mem_closedBall.mp hx).lt_or_eq with hx'|hx'
    · exact fun h ↦ he ⟨x,mem_ball.mpr hx',h⟩
    exact hn 1 (right_mem_Icc.mpr ha.2) x (mem_sphere.mpr hx')
  obtain ⟨ε,hε,hgap⟩ := compact_displacement_gap hA ht F.continuous.continuousOn hk hm hne
  refine ⟨ε/2,half_pos hε,?_⟩
  intro M hM P o hP hd
  let U : Opens M := ⟨ball 0 R,isOpen_ball⟩
  let D := projectedDisplacement F P
  have hD (t : ℝ) (x : M) (hx : (t,(x : E)) ∈ A) : D (t,x) ≠ 0 := by
    intro h
    have eq : x = P (F (t,x)) := sub_eq_zero.mp h
    have hh : dist (x : E) (F (t,x)) ≤ ε / 2 := by
      calc
        _ = dist (P (F (t,x)) : E) (F (t,x)) :=
          congrArg (fun y : M ↦ dist (y : E) (F (t,x))) eq
        _ ≤ _ := hP _ (hm hx)
    exact (half_lt_self hε).not_ge
      ((hgap _ hx).trans ((dist_comm (F (t,x)) (x : E)).trans_le hh))
  have hu : IsCompact (closure (U : Set M)) := by
    change IsCompact (closure (ball (0 : M) R))
    rw [closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hfr (t : ℝ) (hs : t ∈ Icc a 1) (x : M) (hx : x ∈ frontier (U : Set M)) :
      D (t,x) ≠ 0 := by
    change x ∈ frontier (ball (0 : M) R) at hx
    rw [frontier_ball _ hR.ne'] at hx
    exact hD _ _ (Or.inl ⟨hs,mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp hx)⟩)
  have hj : JoinedIn (Icc a 1) a 1 := by
    refine JoinedIn.ofLine (f := fun t ↦ a + (1-a)*t) (by fun_prop) (by simp) (by simp) ?_
    rintro _ ⟨t,ht',rfl⟩
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha.2) ht'.1),
      by nlinarith [ha.2,ht'.2]⟩
  have heq := o.localDegree_restrict_eq_of_joinedIn o rfl rfl hu D hfr hj
  obtain ⟨x,hx,hzero⟩ := o.exists_mem_apply_eq_of_localDegree_restrict_ne_zero
    o rfl rfl (heq.symm.trans_ne hd)
  have hb : (x : E) ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr
    (mem_ball_zero_iff.mp (show x ∈ ball (0 : M) R from hx)).le
  exact (hD 1 x (Or.inr ⟨rfl,hb⟩) hzero).elim

variable {H h : Scalar} {c : ℝ}

/-- **仿射算子的连续族**　固定 $`c\in\mathbb R`，$`H` 在闭盘各点附近为
$`C^1`，则 $`(r,w)\mapsto T_r(w)=\mathcal T(-1,(1-r)c+rH,w)` 联合连续。 -/
@[expose] def affineOperatorFamily (c : ℝ) (hT : Test H) :
    C(ℝ × DiskFunction, DiskFunction) :=
  let v (p : ℝ × DiskFunction) := (constantDisk (-1),diskPathH c (restrictTest hT) p.1,p.2)
  ⟨_, continuous_curvatureOperator.comp (show Continuous v by unfold v; fun_prop)⟩

/-- **仿射变形的有限维逼近确实存在**　令 $`H` 为测试函数，
$`c,R\in\mathbb R`，$`0<a\le1`，$`K_R=\overline{\{T_t(w):a\le t\le1,\ \|w\|\le R\}}`。
对每个 $`\varepsilon>0` 都有有限维子空间 $`M\subset C(X)` 及连续 $`P:C(X)\to M`，
满足 $`P(0)=0`，且 $`\|P(y)-y\|\le\varepsilon` 对所有 $`y\in K_R` 成立。 -/
theorem affine_operator_approx (c R : ℝ) (hT : Test H) {a ε : ℝ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (he : 0 < ε) :
    ∃ M : Submodule ℝ DiskFunction, FiniteDimensional ℝ M ∧ ∃ P : C(DiskFunction,M), P 0 = 0 ∧
      ∀ y ∈ closure (affineOperatorFamily c hT '' (Icc a 1 ×ˢ closedBall 0 R)),
        dist (P y : DiskFunction) y ≤ ε := by
  have hs : Icc a 1 ×ˢ closedBall (0 : DiskFunction) R ⊆ Icc (0 : ℝ) 1 ×ˢ closedBall 0 R :=
    fun _ hp ↦ ⟨⟨ha.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hk := (curvatureOperator_affinePath (constantDisk (-1)) (restrictTest hT) c R).2
  exact compact_approx_zero (hk.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono hs))) he

/-- **负一曲率原方程的有限维起点度判据**　设 $`c>1`，$`H` 在闭盘每点光滑，
开盘调和且连续到边界，$`H=h>1` 于圆周，$`\nabla\Phi_{-1}` 在圆周无零点。
对充分大的 $`R` 及每个 $`0<a\le1`，存在 $`\delta>0`，使任一有限维子空间
$`M\subset C(X)`、连续 $`P:C(X)\to M` 与同调定向 $`o`，若
$`\|P(y)-y\|\le\delta` 对所有
$`y\in\overline{\{T_t(w):a\le t\le1,\ \|w\|\le R\}}` 成立，
且 $`\deg_o(w-P(T_a(w)), B_M(0,R),0)\ne0`，则存在
$`K=-1`、边界系数为 $`h` 的原弱解。 -/
theorem affine_projected_degree_reduction (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y) (hp : ∀ z ∈ Y, 1 < h z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0) :
    let hT : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
    let F := affineOperatorFamily c hT
    ∀ᶠ R : ℝ in atTop, ∀ a ∈ Ioc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Submodule ℝ DiskFunction) [FiniteDimensional ℝ M] (P : C(DiskFunction,M))
        (o : HomologicalOrientation M M (finrank ℝ M)),
        (∀ y ∈ closure (F '' (Icc a 1 ×ˢ closedBall 0 R)), dist (P y : DiskFunction) y ≤ δ) →
        projectedDegree F P o a R ≠ 0 → ∃ s : Solution, s.K = (fun _ ↦ -1) ∧ s.h = h := by
  intro hT F
  have hp' : ∀ z ∈ Y, 1 < H z := fun z hz ↦ he hz ▸ hp z hz
  obtain ⟨A,hA,hb,_⟩ := affine_compact hc hH hh hp' hn
  filter_upwards [eventually_ge_atTop A] with R hR
  intro a ha
  have hs : Icc a 1 ×ˢ closedBall (0 : DiskFunction) R ⊆ Icc (0 : ℝ) 1 ×ˢ closedBall 0 R :=
    fun _ hp ↦ ⟨⟨ha.1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hk := (curvatureOperator_affinePath (constantDisk (-1)) (restrictTest hT) c R).2
  have hnf (t : ℝ) (ht : t ∈ Icc a 1) (w : DiskFunction) (hw : w ∈ sphere 0 R) :
      F (t,w) ≠ w := fun heq ↦ ((hb t ⟨ha.1.trans_le ht.1,ht.2⟩ w heq).trans_le hR).ne
        (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨δ,hδ,hdeg⟩ := fixedPoint_of_projected_degree F ha (hA.trans_le hR)
    (hk.of_isClosed_subset isClosed_closure (closure_mono (image_mono hs))) hnf
  refine ⟨δ,hδ,?_⟩
  intro M hM P o hP hd
  obtain ⟨w,_,hw⟩ := hdeg M P o hP hd
  have he' : EqOn h (pathH c H 1) Y := by
    intro z hz
    simpa [pathH] using he hz
  obtain ⟨s,hK,hb',_⟩ := affine_solution (c := c) (w := w) hT he' hw
  exact ⟨s,hK,hb'⟩

end GeometricAnalysis.NegativeLiouville
end
