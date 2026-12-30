module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Pullback
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Morse

set_option doc.verso true

/-!
# 圆盘自同构下的二次变分、Morse 指数和局部稳定性

记 $`m_a(z)=(z-a)/(1-\bar a z)`，$`J_a=|m'_a|`，$`v=u\circ m_a+2\log J_a`。
测试空间为在 $`X=\overline D` 每点附近为 $`C^1` 的实函数。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **共形拉回的二次变分**

给定圆盘解 $`s=(K,h,u)` 与 $`a\in D`，对每个测试函数 $`\psi` 定义
$`Q^a_s(\psi)=\int_D(|\nabla\psi|^2+2|K\circ m_a|e^v\psi^2)
-\int_Y(h\circ m_a)e^{v/2}\psi^2`。 -/
@[expose] def pulledQ (s : Solution) (a : ℂ) (ψ : Scalar) :=
  (∫ x, ‖∇ ψ x‖ ^ 2 + 2 * density (s.K ∘ mob a) (pulled s a) x * ψ x ^ 2 ∂area) -
    ∫ x, lineDensity (s.h ∘ mob a) (pulled s a) x * ψ x ^ 2 ∂ds

/-- **拉回二次变分的 Morse 指数上界**

给定圆盘解 $`s`、$`a\in D` 及 $`m\in\mathbb N`，对每个 $`d\in\mathbb N` 和
取值于测试空间的单射线性映射 $`L:\mathbb R^d\to\mathbb R^{\mathbb C}`，
若 $`Q^a_s(Lx)<0` 对所有非零 $`x\in\mathbb R^d` 成立，则 $`d\le m`。 -/
@[expose] def pulledIndexLE (s : Solution) (a : ℂ) (m : ℕ) : Prop :=
  ∀ (d : ℕ) (L : (Fin d → ℝ) →ₗ[ℝ] Scalar), Function.Injective L →
    (∀ x, Test (L x)) → (∀ x, x ≠ 0 → pulledQ s a (L x) < 0) → d ≤ m

/-- **拉回二次变分的局部稳定性**

给定圆盘解 $`s`、$`a\in D` 及 $`V\subseteq\mathbb C`，局部稳定指对每个满足
$`X\cap\operatorname{supp}\psi\subseteq V` 的测试函数 $`\psi` 有 $`Q^a_s(\psi)\ge0`。 -/
@[expose] def pulledStable (s : Solution) (a : ℂ) (V : Set ℂ) : Prop :=
  ∀ ψ : Scalar, Test ψ → X ∩ tsupport ψ ⊆ V → 0 ≤ pulledQ s a ψ

variable {a : ℂ} {s : Solution} {φ ψ : Scalar} {d m : ℕ}

/-- **二次变分的共形不变性**

对每个圆盘解 $`s`、$`a\in D` 和测试函数 $`\varphi`，
$`Q_s^a(\varphi\circ m_a)=Q_s(\varphi)`。 -/
theorem pulledQ_comp (s : Solution) (ha : ‖a‖ < 1) (hφ : Test φ) :
    pulledQ s a (φ ∘ mob a) = s.Q φ := by
  unfold pulledQ Solution.Q
  congr 1
  · let F := fun x ↦ ‖∇ φ x‖ ^ 2 + 2 * density s.K s.u x * φ x ^ 2
    have hF : ContinuousOn F X :=
      (hφ.grad.norm.pow 2).add ((continuousOn_const.mul s.contA).mul (hφ.cont.pow 2))
    refine Eq.trans ?_ (mob_area ha hF)
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    obtain ⟨c, hd, hj⟩ := mob_deriv ha hx
    have hg := (hφ _ (mob_X ha hx)).differentiableAt one_ne_zero
    have he := complex_dirichlet_comp hd hg hg
    rw [hj, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
    simp only [he, density, Function.comp_apply, exp_pulled s ha hx]
    ring
  · let G := fun x ↦ lineDensity s.h s.u x * φ x ^ 2
    have hG : ContinuousOn G Y := s.contB.mul (hφ.trace.pow 2)
    refine Eq.trans ?_ (mob_arc_continuous ha hG)
    apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    have he : exp (pulled s a x / 2) = exp (s.u (mob a x) / 2) * jac a x := by
      rw [pulled, add_div, mul_div_cancel_left₀ _ two_ne_zero, exp_add,
        exp_log (jac_pos ha (sphere_subset_closedBall hx))]
    simp only [lineDensity, Function.comp_apply, he]
    ring

/-- **拉回二次变分只依赖测试函数在闭盘上的取值**

任意圆盘解 $`s`，$`a\in\mathbb C` 和函数 $`\varphi,\psi:\mathbb C\to\mathbb R`
满足 $`\varphi|_X=\psi|_X` 时，$`Q^a_s(\varphi)=Q^a_s(\psi)`。 -/
theorem pulledQ_congr (s : Solution) (a : ℂ) (he : EqOn φ ψ X) :
    pulledQ s a φ = pulledQ s a ψ := by
  unfold pulledQ
  congr 1
  · apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 from
      ae_restrict_mem measurableSet_ball] with x hx
    have h : φ =ᶠ[𝓝 x] ψ :=
      Eventually.mono (isOpen_ball.mem_nhds hx) fun _ hy ↦ he (ball_subset_closedBall hy)
    rw [h.gradient_eq, h.eq_of_nhds]
  · apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    rw [he (sphere_subset_closedBall hx)]

/-- **逆自同构转移二次变分**

对每个圆盘解 $`s`、$`a\in D` 和测试函数 $`\psi`，
$`Q_s^a(\psi)=Q_s(\psi\circ m_{-a})`。 -/
theorem pulledQ_inverse (s : Solution) (ha : ‖a‖ < 1) (hψ : Test ψ) :
    pulledQ s a ψ = s.Q (ψ ∘ mob (-a)) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  refine Eq.trans (pulledQ_congr s a ?_) (pulledQ_comp s ha (hψ.mob_comp hn))
  intro x hx
  simp only [Function.comp_apply, mob_inv ha hx]

/-- **负定子空间经复合映射的维数上界**

设 $`q:\mathbb R^{\mathbb C}\to\mathbb R` 满足 $`q(0)=0`，每个取值于测试空间、
在非零向量上使 $`q` 严格为负的单射线性映射 $`\mathbb R^k\to\mathbb R^{\mathbb C}`
均有 $`k\le m`，其中 $`m\in\mathbb N`。若 $`a\in D`，线性映射
$`L:\mathbb R^d\to\mathbb R^{\mathbb C}` 取值于测试空间，且对所有非零 $`x`
均有 $`q((Lx)\circ m_a)<0`，则 $`d\le m`。 -/
theorem negative_dim_comp {q : Scalar → ℝ} (hq : q 0 = 0)
    (hi : ∀ (k : ℕ) (R : (Fin k → ℝ) →ₗ[ℝ] Scalar), Function.Injective R →
      (∀ x, Test (R x)) → (∀ x, x ≠ 0 → q (R x) < 0) → k ≤ m)
    (ha : ‖a‖ < 1) (L : (Fin d → ℝ) →ₗ[ℝ] Scalar) (hL : ∀ x, Test (L x))
    (hn : ∀ x, x ≠ 0 → q (L x ∘ mob a) < 0) : d ≤ m := by
  let R : (Fin d → ℝ) →ₗ[ℝ] Scalar := {
    toFun := fun x ↦ L x ∘ mob a
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro c x; rw [map_smul]; rfl }
  have hR : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have h : q (R x) < 0 := hn x hne
    rw [hx, hq] at h
    exact lt_irrefl _ h
  exact hi d R hR (fun x ↦ (hL x).mob_comp ha) hn

/-- **拉回保持 Morse 指数上界**

若 $`s` 为圆盘弱解，$`m\in\mathbb N`，$`a\in D` 且
$`\operatorname{ind}(Q_s)\le m`，则 $`\operatorname{ind}(Q_s^a)\le m`。 -/
theorem Solution.IndexLE.pulled (hi : s.IndexLE m) (ha : ‖a‖ < 1) :
    pulledIndexLE s a m := by
  have h0 : s.Q 0 = 0 := by
    change s.Q (Function.const ℂ 0) = 0
    simp only [Solution.Q, gradient_const]
    simp
  intro d L _ hL hn
  refine negative_dim_comp h0 hi (a := -a) (by rwa [norm_neg]) L hL ?_
  intro x hx
  rw [← pulledQ_inverse s ha (hL x)]
  exact hn x hx

/-- **Morse 指数上界在共形拉回下等价**

对任意圆盘解 $`s`、$`m\in\mathbb N` 和 $`a\in D`，
$`\operatorname{ind}(Q_s^a)\le m\iff\operatorname{ind}(Q_s)\le m`。 -/
theorem pulledIndexLE_iff (ha : ‖a‖ < 1) : pulledIndexLE s a m ↔ s.IndexLE m := by
  refine ⟨fun hi d L _ hL hn ↦ ?_, fun hi ↦ hi.pulled ha⟩
  have h0 : pulledQ s a 0 = 0 := by
    change pulledQ s a (Function.const ℂ 0) = 0
    simp only [pulledQ, gradient_const]
    simp
  refine negative_dim_comp h0 hi ha L hL ?_
  intro x hx
  rw [pulledQ_comp s ha (hL x)]
  exact hn x hx

/-- **闭盘上复合函数的闭支集**

设 $`a\in D`、$`\varphi:\mathbb C\to\mathbb R`。对任意
$`x\in X\cap\operatorname{supp}(\varphi\circ m_a)`，有
$`m_a(x)\in\operatorname{supp}\varphi`。 -/
theorem mob_tsupport {x : ℂ} (ha : ‖a‖ < 1) (hx : x ∈ X)
    (hs : x ∈ tsupport (φ ∘ mob a)) : mob a x ∈ tsupport φ := by
  by_contra hn
  have h₀ : φ ∘ mob a =ᶠ[𝓝 x] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (mob_reg ha x hx).continuousAt
  exact (notMem_tsupport_iff_eventuallyEq.mpr h₀) hs

/-- **拉回后的局部稳定性等价**

对每个圆盘解 $`s`、$`a\in D` 及 $`V\subseteq\mathbb C`，
$`Q^a_s` 在 $`V` 上稳定当且仅当 $`Q_s` 在
$`m_{-a}^{-1}(V)` 上稳定，这里 $`m_{-a}^{-1}(V)` 表示原像。 -/
theorem pulledStable_iff {V : Set ℂ} (ha : ‖a‖ < 1) :
    pulledStable s a V ↔ s.Stable (mob (-a) ⁻¹' V) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  constructor
  · intro h φ hφ hsub
    rw [← pulledQ_comp s ha hφ]
    apply h _ (hφ.mob_comp ha)
    intro x hx
    have hm : mob (-a) (mob a x) ∈ V :=
      hsub ⟨mob_X ha hx.1, mob_tsupport ha hx.1 hx.2⟩
    rwa [mob_inv ha hx.1] at hm
  · intro h ψ hψ hsub
    rw [pulledQ_inverse s ha hψ]
    apply h _ (hψ.mob_comp hn)
    intro x hx
    exact hsub ⟨mob_X hn hx.1, mob_tsupport hn hx.1 hx.2⟩

/-- **拉回后二次变分不稳定的不交区域数量**

若圆盘解 $`s` 满足 $`\operatorname{ind}(s)\le m`、$`a\in D`，
$`V_1,\ldots,V_d\subseteq\mathbb C` 两两不交且 $`Q^a_s` 在各 $`V_i`
中均有负方向，则 $`d\le m`。 -/
theorem pulled_disjoint_bound (hi : s.IndexLE m) (ha : ‖a‖ < 1)
    {V : Fin d → Set ℂ} (hV : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hn : ∀ i, ¬ pulledStable s a (V i)) : d ≤ m := by
  refine hi.disjoint_bound (U := fun i ↦ mob (-a) ⁻¹' V i) ?_ ?_
  · intro i j hij
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (hV hij) hx hy
  · exact fun i h ↦ hn i ((pulledStable_iff ha).mpr h)

/-- **拉回后二次变分在不交区域中至少一处稳定**

若圆盘解 $`s` 满足 $`\operatorname{ind}(s)\le m`、$`a\in D`，
$`V_1,\ldots,V_{m+1}\subseteq\mathbb C` 两两不交，
则 $`Q^a_s` 至少在一个 $`V_i` 上稳定。 -/
theorem exists_pulledStable (hi : s.IndexLE m) (ha : ‖a‖ < 1)
    {V : Fin (m+1) → Set ℂ} (hV : Pairwise fun i j ↦ Disjoint (V i) (V j)) :
    ∃ i, pulledStable s a (V i) := by
  by_contra! h
  exact Nat.not_succ_le_self m (pulled_disjoint_bound hi ha hV h)

end GeometricAnalysis.NegativeLiouville
end
