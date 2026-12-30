module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Original
import Mathlib.Tactic.Module

set_option doc.verso true

/-!
# 紧参数族的管状邻域一阶展开
-/

public noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace GeometricAnalysis.NegativeLiouville

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **沿紧参数族的一致严格微分余项**　设 $`E,V` 为实赋范空间，
$`p:X\to E` 与 $`D:X\to\mathcal L(E,V)` 在闭盘连续，
且 $`R:E\to V` 在各 $`p(z)` 处严格可微，导数为 $`D(z)`。
对任意 $`\delta>0`，当 $`h\in E` 充分靠近零时，对所有 $`z\in X` 有
$`\|R(p(z)+h)-R(p(z))-D(z)h\|\le\delta\|h\|`。 -/
theorem tube_uniform_error {R : E → V} {p : ℂ → E} {D : ℂ → (E →L[ℝ] V)}
    (hp : ContinuousOn p X) (hD : ContinuousOn D X)
    (hd : ∀ z ∈ X, HasStrictFDerivAt R (D z) (p z))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : E in 𝓝 0, ∀ z ∈ X, ‖R (p z + h) - R (p z) - D z h‖ ≤ δ * ‖h‖ := by
  let K := (fun z ↦ (p z,D z)) '' X
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn (hp.prodMk hD)
  let P := fun (h : E) (u : E × (E →L[ℝ] V)) ↦
    ‖R (u.1+h) - R u.1 - u.2 h‖ ≤ δ * ‖h‖
  have hu : ∀ᶠ h : E in 𝓝 0, ∀ u ∈ K, P h u := by
    refine hk.eventually_forall_of_forall_eventually ?_
    rintro _ ⟨z,hz,rfl⟩
    let x := ((0:E),p z,D z)
    let F := fun t : E × E × (E →L[ℝ] V) ↦ (t.2.1+t.1,t.2.1)
    have ht : Tendsto F (𝓝 x) (𝓝 (p z,p z)) := by
      simpa only [F,x,add_zero] using (show Continuous F by unfold F; fun_prop).tendsto x
    have hv : ∀ᶠ t : E × E × (E →L[ℝ] V) in 𝓝 x, ‖D z - t.2.2‖ < δ/2 := by
      have hc : Continuous (fun t : E × E × (E →L[ℝ] V) ↦ ‖D z - t.2.2‖) := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa [x] using half_pos hδ))
    filter_upwards [ht.eventually ((hd z hz).isLittleO.bound (half_pos hδ)),hv] with t ht' hv'
    change ‖R (t.2.1+t.1)-R t.2.1-D z (t.2.1+t.1-t.2.1)‖ ≤
      δ/2 * ‖t.2.1+t.1-t.2.1‖ at ht'
    rw [add_sub_cancel_left] at ht'
    have he := ((D z - t.2.2).le_opNorm t.1).trans
      (mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _))
    change ‖D z t.1 - t.2.2 t.1‖ ≤ _ at he
    have hb := (norm_add_le _ _).trans (add_le_add ht' he)
    rw [sub_add_sub_cancel] at hb
    exact hb.trans (le_of_eq (by ring))
  exact hu.mono fun h hh z hz ↦ hh _ ⟨z,hz,rfl⟩

/-- **归一化余项的恒等式**　设 $`V` 为实赋范空间，$`D:\mathbb R\times V\to V`、
$`B:V\to V` 为连续线性映射，满足 $`BD(0,y)=y`。若 $`C,t>0`，
则对所有 $`y,v\in V` 有
$`Ct\|y-(Ct)^{-1}Bv+C^{-1}BD(1,0)\|=\|B(v-D(t(1,Cy)))\|`。 -/
theorem tube_remainder_eq {D : ℝ × V →L[ℝ] V} {B : V →L[ℝ] V}
    (hi : ∀ y, B (D (0,y)) = y) {C t : ℝ} (hc : 0 < C) (ht : 0 < t) (y v : V) :
    (C*t) * ‖y - (C*t)⁻¹ • B v + C⁻¹ • B (D (1,0))‖ =
      ‖B (v - D (t • ((1:ℝ),C • y)))‖ := by
  have he : B (D ((1:ℝ),C • y)) = B (D (1,0)) + C • y := by
    rw [show ((1:ℝ),C • y) = ((1:ℝ),(0:V)) + (0,C • y) by simp,map_add,map_add,hi]
  rw [map_sub,map_smul,map_smul,he]
  conv_lhs => lhs; rw [← Real.norm_of_nonneg (mul_pos hc ht).le]
  rw [← norm_smul,← norm_neg]
  congr 1
  rw [smul_add,smul_sub,smul_inv_smul₀ (mul_pos hc ht).ne',smul_smul,
    show C*t*C⁻¹ = t by field_simp]
  module

/-- **管状邻域的归一化一致展开**　设 $`V` 为实赋范空间，$`R:\mathbb R\times V\to V`，
$`p:X\to\mathbb R\times V`、$`D:X\to\mathcal L(\mathbb R\times V,V)`、
$`B:X\to\mathcal L(V,V)` 连续。假设 $`R` 在每个 $`p(z)` 处严格可微，
导数为 $`D(z)`，且 $`B(z)D(z)(0,y)=y` 对所有 $`z\in X,y\in V` 成立。
对任意 $`C,\varepsilon>0`，一切充分小的 $`t>0` 及所有 $`z\in X,\|y\|\le1` 都有
$`\|y-(Ct)^{-1}B(z)(R(p(z)+t(1,Cy))-R(p(z)))+C^{-1}B(z)D(z)(1,0)\|<\varepsilon`。 -/
theorem tube_expansion {R : ℝ × V → V} {p : ℂ → ℝ × V}
    {D : ℂ → (ℝ × V →L[ℝ] V)} {B : ℂ → (V →L[ℝ] V)}
    (hp : ContinuousOn p X) (hD : ContinuousOn D X) (hB : ContinuousOn B X)
    (hd : ∀ z ∈ X, HasStrictFDerivAt R (D z) (p z))
    (hi : ∀ z ∈ X, ∀ y, B z (D z (0,y)) = y)
    {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ X, ∀ y ∈ closedBall (0:V) 1,
      ‖y - (C*t)⁻¹ • B z (R (p z + t • ((1:ℝ),C • y)) - R (p z)) +
        C⁻¹ • B z (D z (1,0))‖ < ε := by
  obtain ⟨N,hN⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hB
  let M := |N| + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := C*ε/(2*M*(1+C))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,hU⟩ := Metric.mem_nhds_iff.mp (tube_uniform_error hp hD hd hδ)
  have hρ' : 0 < ρ/(1+C) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ')]
    with t ht ht' z hz y hy
  change 0 < t at ht
  let h := t • ((1:ℝ),C • y)
  have hh : ‖h‖ ≤ t * (1+C) := by
    rw [show h = t • ((1:ℝ),C • y) from rfl,norm_smul,Real.norm_of_nonneg ht.le]
    refine mul_le_mul_of_nonneg_left ?_ ht.le
    rw [Prod.norm_def,norm_one,norm_smul,Real.norm_of_nonneg hc.le]
    exact max_le (by linarith)
      ((mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.mp hy)).trans (by linarith))
  have hu := hU (mem_ball_zero_iff.mpr (hh.trans_lt ((lt_div_iff₀ (by positivity)).mp ht')))
  have hb : ‖B z‖ ≤ M := (hN z hz).trans ((le_abs_self N).trans (by unfold M;linarith))
  apply (mul_lt_mul_iff_right₀ (mul_pos hc ht)).mp
  rw [tube_remainder_eq (hi z hz) hc ht]
  calc
    _ ≤ M * (δ * ‖h‖) := ((B z).le_opNorm _).trans
      (mul_le_mul hb (hu z hz) (norm_nonneg _) hM.le)
    _ ≤ M * (δ * (t * (1+C))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hδ.le) hM.le
    _ = C*t*ε/2 := by unfold δ; field_simp
    _ < C*t*ε := half_lt_self (by positivity)

end GeometricAnalysis.NegativeLiouville
end
