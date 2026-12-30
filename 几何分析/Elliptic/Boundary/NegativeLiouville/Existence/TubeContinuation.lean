module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TubeWinding
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TubeMap

set_option doc.verso true

/-!
# 从管状邻域的横向估计到原方程延拓
-/

public noncomputable section
open Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "E" => V × ℂ

/-- **管状邻域上的横向不动点延拓**　设 $`V` 为实赋范空间，
$`E=V\times\mathbb C`，$`R:\mathbb R\times E\to E` 连续，
且 $`(t,y)\mapsto y-R(t,y)` 将有界集映为相对紧集。
设 $`p:X\to\mathbb R\times E`、$`D:X\to\mathcal L(\mathbb R\times E,E)`、
$`B:X\to\mathcal L(E)` 连续，$`R` 在各 $`p(z)` 处严格可微，导数为 $`D(z)`。
对每个 $`z\in X`，假设 $`B(z)` 单射，$`B(z)D(z)(0,y)=y` 对一切 $`y\in E` 成立，
且 $`y\mapsto y-D(z)(0,y)` 紧。若 $`a,L>0`，$`\operatorname{wind}_Y M\ne0`，
圆周上 $`(B(z)D(z)(1,0))_2=aM(z)`，且对任意 $`0<t\le1,z\in X,v\in V`，
$`R(p(z)+(t,v,0))=R(p(z))` 蕴含 $`|z|<1,\|v\|\le Lt`，
则存在 $`z\in X,v\in V` 使 $`R(p(z)+(1,v,0))=R(p(z))`。 -/
theorem tube_continuation {R : ℝ × E → E} {p : ℂ → ℝ × E}
    {D : ℂ → (ℝ × E →L[ℝ] E)} {B : ℂ → (E →L[ℝ] E)} {M : ℂ → ℂ} {a : ℝ}
    (hp : ContinuousOn p X) (hD : ContinuousOn D X) (hB : ContinuousOn B X)
    (hd : ∀ z ∈ X, HasStrictFDerivAt R (D z) (p z))
    (hi : ∀ z ∈ X, ∀ y, B z (D z (0,y)) = y)
    (hinj : ∀ z ∈ X, Function.Injective (B z))
    (hv : ∀ z ∈ X, IsCompactOperator (ContinuousLinearMap.id ℝ E -
      (D z ∘L ContinuousLinearMap.inr ℝ ℝ E)))
    (hr : Continuous R)
    (hrc : ∀ A : Set (ℝ × E), Bornology.IsBounded A →
      IsCompact (closure ((fun q ↦ q.2 - R q) '' A)))
    (ha : 0 < a) (hw : boundaryWinding M ≠ 0)
    (hm : ∀ z ∈ Y, (B z (D z (1,0))).2 = a • M z)
    {L : ℝ} (hl : 0 < L)
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, ∀ z ∈ X, ∀ v : V, R (p z + (t,v,0)) = R (p z) →
      ‖z‖ < 1 ∧ ‖v‖ ≤ L*t) :
    ∃ z ∈ X, ∃ v : V, R (p z + (1,v,0)) = R (p z) := by
  let W := fun z ↦ B z (D z (1,0))
  have hW : ContinuousOn W X := hB.clm_apply (hD.clm_apply continuousOn_const)
  obtain ⟨N,hN⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hW
  let C := max L N + 2
  have hC : L < C :=
    (le_max_left L N).trans_lt (lt_add_of_pos_right _ zero_lt_two)
  have hc := hl.trans hC
  have hb (z : ℂ) (hz : z ∈ X) : ‖W z‖ ≤ C-1 :=
    (hN z hz).trans ((le_max_right L N).trans (by unfold C; linarith))
  let K := tubeMap R p B C
  have hfix {z : ℂ} {y : E} {t : ℝ} (hz : z ∈ X) (ht : 0 < t)
      (h : K t (z,y) = (z,y)) :
      y.2 = 0 ∧ R (p z + (t,(t*C) • y.1,0)) = R (p z) := by
    obtain ⟨hy,he⟩ := tubeMap_fixed (hinj z hz) hc ht h
    have hsm : t • ((1:ℝ),C • y) = (t,(t*C) • y.1,0) := by
      ext
      all_goals simp [hy,smul_smul]
    rw [hsm] at he
    exact ⟨hy,he⟩
  have hn (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (x : ℂ × E) (hx : x ∈ sphere 0 1) :
      K t x ≠ x := by
    rcases x with ⟨z,y⟩
    intro he
    have hmax : max ‖z‖ ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hz : z ∈ X := mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans hmax.le)
    obtain ⟨hy,hf'⟩ := hfix hz ht.1 he
    obtain ⟨hz',hu⟩ := hf t ht z hz _ hf'
    rw [norm_smul,Real.norm_of_nonneg (mul_pos ht.1 hc).le] at hu
    have hy' : ‖y.1‖ < 1 := by
      apply (mul_lt_mul_iff_right₀ (mul_pos ht.1 hc)).mp
      rw [mul_one,mul_comm t C]
      rw [mul_comm t C] at hu
      exact hu.trans_lt (mul_lt_mul_of_pos_right hC ht.1)
    have hy'' : ‖y‖ < 1 := by
      rw [Prod.norm_def,hy,norm_zero,max_lt_iff]
      exact ⟨hy',zero_lt_one⟩
    exact (max_lt hz' hy'').ne hmax
  let D' := fun z ↦ D z ∘L ContinuousLinearMap.inr ℝ ℝ E
  have hd' : ContinuousOn D' X := hD.clm_comp continuousOn_const
  have hk (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      IsCompact (closure (Function.uncurry K '' (Icc s 1 ×ˢ closedBall 0 1))) :=
    tubeMap_compact hp hd' hB hv hi hrc hc hs.1
  obtain ⟨⟨z,y⟩,hx,he⟩ := tube_winding (K := K) (W := W) ha hc hw hb hm
    (tubeMap_continuous hp hB hr hc) hk hn (fun _ _ _ ↦ rfl)
    (fun _ hε ↦ tube_expansion hp hD hB hd hi hc hε)
  have hz : z ∈ X := mem_closedBall_zero_iff.mpr
    ((le_max_left ‖z‖ ‖y‖).trans (mem_ball_zero_iff.mp hx).le)
  exact ⟨z,hz,_,(hfix hz zero_lt_one he).2⟩

end GeometricAnalysis.NegativeLiouville
end
