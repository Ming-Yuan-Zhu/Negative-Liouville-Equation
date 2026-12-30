module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakMap

set_option doc.verso true

/-!
# 去点圆盘上二次变分的极限
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {y : ℕ → ℂ} {p : ℂ} {v K h ψ : Scalar}

/-- **冻结系数的二次型**　对 $`\kappa,H\in\mathbb R`，$`v,\psi:\mathbb C\to\mathbb R`，
取 $`Q_{\kappa,H,v}(\psi)=\int_D|\nabla\psi|^2+\int_D2\kappa e^v\psi^2
-\int_Y H e^{v/2}\psi^2`。 -/
@[expose] def frozenQ (κ H : ℝ) (v ψ : Scalar) :=
  (∫ x, ‖∇ ψ x‖^2 ∂area) + (∫ x, 2*κ*exp (v x)*ψ x^2 ∂area) -
    ∫ x, H * exp (v x/2) * ψ x^2 ∂ds

/-- **边界峰的二次变分极限**　若圆盘弱解列的系数在闭盘和圆周分别
$`C^1` 收敛到 $`K<0,h>0`，$`p\in Y`，$`y_n` 是趋于 $`p` 的边界近似极大点，
$`a_n=-(1-\ell_n)y_n`，且 $`u_n^{a_n}\to v` 在 $`X\setminus\{-p\}` 上逐点成立，
则对每个闭支集不含 $`-p` 的测试函数 $`\psi`，
$`Q_n^{a_n}(\psi)\to Q_{|K(p)|,h(p),v}(\psi)`。 -/
theorem BoundaryPeak.Q_limit (hy : BoundaryPeak s p y) (cv : Converges s K h) (hp : p ∈ Y)
    (ht : ∀ x ∈ X, x ≠ -p →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x)))
    (hψ : Test ψ) (hs : -p ∉ tsupport ψ) :
    Tendsto (fun n ↦ pulledQ (s n) (peakParam s y n) ψ) atTop
      (𝓝 (frozenQ |K p| (h p) v ψ)) := by
  let a := peakParam s y
  let F := fun n x ↦ 2 * density ((s n).K ∘ mob (a n)) (pulled (s n) (a n)) x
  let G := fun n ↦ lineDensity ((s n).h ∘ mob (a n)) (pulled (s n) (a n))
  obtain ⟨c,M,hc,hM,hcoeff⟩ := cv.bounds
  have ha : ∀ᶠ n in atTop, ‖a n‖ < 1 := (hy.map_bound zero_lt_one).mono fun _ hn ↦ hn.1
  have hF (n : ℕ) (hn : ‖a n‖ < 1) : ContinuousOn (F n) X := by
    have h := ((s n).regK.continuousOn.comp
      (show ContinuousOn (mob (a n)) X from fun z hz ↦
        (mob_reg hn z hz).continuousAt.continuousWithinAt) (fun _ hx ↦ mob_X hn hx))
    exact continuousOn_const.mul (h.abs.mul (pulled_reg _ hn).cont.rexp)
  have hG (n : ℕ) (hn : ‖a n‖ < 1) : ContinuousOn (G n) Y := by
    have h := ((s n).conth.comp (show ContinuousOn (mob (a n)) Y from fun z hz ↦
      (mob_reg hn z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt)
      (fun _ hx ↦ mob_Y hn hx))
    exact h.mul ((pulled_reg _ hn).trace.div_const 2).rexp
  let b := fun r : ℝ ↦ 1 + 2*(log 8 + log (1+(4/r)^2))
  have hA : Tendsto (fun n ↦ ∫ x, F n x * ψ x^2 ∂area) atTop
      (𝓝 (∫ x, 2 * |K p| * exp (v x)*ψ x^2 ∂area)) := by
    refine test_integral_limit (f := fun x ↦ 2 * |K p| * exp (v x)) area_mem (Subset.rfl)
      hψ hs (ha.mono fun n hn ↦ int_area (hF n hn)) ?_ ?_
    · intro x hx hne
      have hk := moving_coefficient (sphere_subset_closedBall hp) cv.regK.continuousOn cv.K0
        (hy.mob_tendsto hx hne) (ha.mono fun _ hn ↦ mob_X hn hx)
      rw [mul_assoc]
      exact (hk.abs.mul (ht x hx hne).rexp).const_mul 2
    · intro r hr
      refine ⟨2 * (M * exp (b r)),?_⟩
      filter_upwards [hy.map_bound hr,hcoeff] with n hn hc'
      intro x hx hd
      simp only [F,density,Function.comp_apply,abs_mul,abs_of_pos (exp_pos _),abs_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hc'.1 _ (mob_X hn.1 hx)).2
        (exp_le_exp.mpr (hn.2 x hx hd).2) (exp_pos _).le hM) zero_le_two
  have hB : Tendsto (fun n ↦ ∫ x, G n x * ψ x^2 ∂ds) atTop
      (𝓝 (∫ x, h p * exp (v x/2) * ψ x^2 ∂ds)) := by
    refine test_integral_limit (f := fun x ↦ h p * exp (v x/2)) ds_mem sphere_subset_closedBall
      hψ hs (ha.mono fun n hn ↦ int_ds (hG n hn)) ?_ ?_
    · intro x hx hne
      have hh := moving_coefficient hp cv.conth cv.h0
        (hy.mob_tendsto (sphere_subset_closedBall hx) hne) (ha.mono fun _ hn ↦ mob_Y hn hx)
      exact hh.mul ((ht x (sphere_subset_closedBall hx) hne).div_const 2).rexp
    · intro r hr
      refine ⟨M * exp (b r/2),?_⟩
      filter_upwards [hy.map_bound hr,hcoeff] with n hn hc'
      intro x hx hd
      have hh := hc'.2 _ (mob_Y hn.1 hx)
      change |(s n).h (mob (peakParam s y n) x) * exp (_ / 2)| ≤ _
      rw [abs_mul,abs_of_pos (hc.trans_le hh.1),abs_of_pos (exp_pos _)]
      exact mul_le_mul hh.2 (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (hn.2 x (sphere_subset_closedBall hx) hd).2 zero_le_two))
        (exp_pos _).le hM
  refine ((hA.const_add (∫ x, ‖∇ ψ x‖ ^ 2 ∂area)).sub hB).congr' ?_
  filter_upwards [ha] with n hn
  have i₁ : Integrable (fun x ↦ ‖∇ ψ x‖ ^ 2) area := int_area (hψ.grad.norm.pow 2)
  have i₂ : Integrable (fun x ↦ F n x * ψ x^2) area := int_area ((hF n hn).mul (hψ.cont.pow 2))
  exact congrArg (fun t ↦ t - ∫ x, G n x * ψ x^2 ∂ds) (integral_add i₁ i₂).symm

/-- **极限二次型的不交负方向计数**　若圆盘弱解列的系数在闭盘和圆周分别
$`C^1` 收敛到 $`K<0,h>0`，每项 Morse 指数至多为 $`m\in\mathbb N`，
$`p\in Y`，$`y_n` 是趋于 $`p` 的边界近似极大点，$`u_n^{a_n}\to v` 在
$`X\setminus\{-p\}` 上逐点成立，$`a_n=-(1-\ell_n)y_n`，则任意 $`d` 个
闭支集避开 $`-p` 且在 $`X` 上两两不交的测试函数，若其
$`Q_{|K(p)|,h(p),v}` 均为负，则 $`d\le m`。 -/
theorem BoundaryPeak.negative_bound {m d : ℕ} (hy : BoundaryPeak s p y)
    (cv : Converges s K h) (hp : p ∈ Y) (hi : ∀ n, (s n).IndexLE m)
    (ht : ∀ x ∈ X, x ≠ -p →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x)))
    (f : Fin d → Scalar) (hf : ∀ i, Test (f i) ∧ -p ∉ tsupport (f i) ∧
      frozenQ |K p| (h p) v (f i) < 0)
    (hd : Pairwise fun i j ↦ Disjoint (X ∩ tsupport (f i)) (X ∩ tsupport (f j))) : d ≤ m := by
  have h : ∀ᶠ n in atTop, ∀ i, pulledQ (s n) (peakParam s y n) (f i) < 0 :=
    eventually_all.mpr fun i ↦ (hy.Q_limit cv hp ht (hf i).1 (hf i).2.1).eventually_lt_const
      (hf i).2.2
  obtain ⟨n,hn,ha⟩ := (h.and (hy.map_bound zero_lt_one)).exists
  exact pulled_disjoint_bound (hi n) ha.1 (V := fun i ↦ X ∩ tsupport (f i)) hd
    (fun i hs ↦ (hn i).not_ge (hs (f i) (hf i).1 Subset.rfl))


/-- **去点邻域不稳定时的负方向选取**　设 $`q\in\mathbb C,Q:(\mathbb C\to\mathbb R)
\to\mathbb R`。若对每个 $`r>0` 均有测试函数 $`\psi` 满足
$`q\notin\operatorname{supp}\psi,X\cap\operatorname{supp}\psi\subset B_r(q),Q(\psi)<0`，
则对每个 $`d\in\mathbb N`，有 $`d` 个闭支集均避开 $`q` 且在 $`X` 上两两不交的
测试函数，其 $`Q` 值均为负。 -/
theorem disjoint_near_point {q : ℂ} {Q : Scalar → ℝ}
    (hn : ∀ r : ℝ, 0 < r → ∃ ψ : Scalar, Test ψ ∧ q ∉ tsupport ψ ∧
      X ∩ tsupport ψ ⊆ ball q r ∧ Q ψ < 0) (d : ℕ) :
    ∃ f : Fin d → Scalar, (∀ i, Test (f i) ∧ q ∉ tsupport (f i) ∧ Q (f i) < 0) ∧
      Pairwise fun i j ↦ Disjoint (X ∩ tsupport (f i)) (X ∩ tsupport (f j)) := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ d ih =>
    obtain ⟨f,hf,hd⟩ := ih
    have hu : ∀ᶠ z in 𝓝 q, ∀ i, z ∉ tsupport (f i) :=
      eventually_all.mpr fun i ↦
        (isClosed_tsupport (f i)).isOpen_compl.mem_nhds (hf i).2.1
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨φ,hφ,hq,hsu,hneg⟩ := hn r hr
    have hdis (i : Fin d) : Disjoint (X ∩ tsupport φ) (X ∩ tsupport (f i)) :=
      disjoint_left.mpr fun _ hx hy ↦ hs (hsu hx) i hy.2
    let g : Fin (d+1) → Scalar := Fin.cons φ f
    refine ⟨g,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hφ,hq,hneg⟩
      | succ i => simpa only [g,Fin.cons_succ] using hf i
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa only [g,Fin.cons_zero,Fin.cons_succ] using hdis _
    · simpa only [g,Fin.cons_zero,Fin.cons_succ] using (hdis _).symm
    · rename_i i j
      simpa only [g,Fin.cons_succ] using hd (show i ≠ j from fun h ↦ hij (congrArg Fin.succ h))

/-- **放大极限在例外点的去点邻域内稳定**　若圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，每项 Morse 指数至多为 $`m\in\mathbb N`，
$`p\in Y`，$`y_n` 是趋于 $`p` 的边界近似极大点，且 $`u_n^{a_n}\to v`
在 $`X\setminus\{-p\}` 上逐点成立，$`a_n=-(1-\ell_n)y_n`，则存在 $`r>0`，
使每个闭支集避开 $`-p` 且与 $`X` 的交集包含于 $`B_r(-p)` 的测试函数
$`\psi` 都满足 $`Q_{|K(p)|,h(p),v}(\psi)\ge0`。 -/
theorem BoundaryPeak.stable_near_puncture {m : ℕ} (hy : BoundaryPeak s p y)
    (cv : Converges s K h) (hp : p ∈ Y) (hi : ∀ n, (s n).IndexLE m)
    (ht : ∀ x ∈ X, x ≠ -p →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ ψ : Scalar, Test ψ → -p ∉ tsupport ψ →
      X ∩ tsupport ψ ⊆ ball (-p) r → 0 ≤ frozenQ |K p| (h p) v ψ := by
  by_contra! hn
  obtain ⟨f,hf,hd⟩ := disjoint_near_point hn (m+1)
  exact Nat.not_succ_le_self _ (hy.negative_bound cv hp hi ht f hf hd)


end GeometricAnalysis.NegativeLiouville
end
