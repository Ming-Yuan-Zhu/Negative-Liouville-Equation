module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakMass
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Sobolev
import «几何分析».Elliptic.Boundary.NegativeLiouville.Energy

set_option doc.verso true

/-!
# 近似峰尺度内的指数面积下界

记 $`D=B_1(0)`，$`X=\overline D`，$`Y=\partial D`，$`|L|_D=|L\cap D|`。
对圆盘弱解 $`s=(K,h,u)`，$`y\in X` 及 $`\ell>0`，令
$`w(x)=u(x)-u(y)+1-4|x-y|^2/\ell^2`，$`L_k=X\cap B_\ell(y)\cap\{w>k\}`。
-/

public noncomputable section
open Filter Metric Set Real MeasureTheory
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **小球支集的一致超水平集估计**

存在 $`P>0`，对任意 $`y\in\mathbb C`、测试函数 $`f` 和可测集 $`L,H\subset\mathbb C`，
若在 $`X` 上 $`|x-y|\ge1/4` 时 $`f(x)=0`，$`x\in H` 时 $`f(x)=1`，
且 $`x\notin L` 时 $`\nabla f(x)=0`，则 $`|H|_D\le P |L|_D \int_D|\nabla f|^2`。 -/
theorem small_support_measure_le :
    ∃ P : ℝ, 0 < P ∧ ∀ (y : ℂ) (f : Scalar) (L H : Set ℂ), Test f →
      MeasurableSet L → MeasurableSet H →
      (∀ x ∈ X, 1 / 4 ≤ dist x y → f x = 0) →
      (∀ x ∈ X, x ∈ H → f x = 1) → (∀ x ∈ X, x ∉ L → ∇ f x = 0) →
      area.real H ≤ P * area.real L * (∫ x, ‖∇ f x‖ ^ 2 ∂area) := by
  obtain ⟨A, hA, h1⟩ := disk_level_measure_le measurableSet_ball
    (positive_neighborhood (p := 1) (by simp [Y]) (by norm_num : (0 : ℝ) < 1/4))
  obtain ⟨B, hB, h2⟩ := disk_level_measure_le measurableSet_ball
    (positive_neighborhood (p := -1) (by simp [Y]) (by norm_num : (0 : ℝ) < 1/4))
  refine ⟨A + B + 1, by positivity, ?_⟩
  intro y f L H ht hL hH hz hu hg
  have hi : 0 ≤ ∫ x, ‖∇ f x‖ ^ 2 ∂area := integral_nonneg fun _ => sq_nonneg _
  have he (z : ℂ) (h : 1 ≤ dist z y) : ∀ x ∈ X, x ∈ ball z (1 / 4) → f x = 0 := by
    intro x hx hd
    apply hz x hx
    linarith [dist_triangle z x y, dist_comm x z, mem_ball.mp hd]
  by_cases h : 1 ≤ dist 1 y
  · refine (h1 f L H ht hL hH (he 1 h) hu hg).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg) hi
  · have hd : 1 ≤ dist (-1) y := by
      have heq : dist (1 : ℂ) (-1) = 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, mul_one]
        norm_num
      linarith [dist_triangle (1 : ℂ) y (-1), dist_comm y (-1)]
    refine (h2 f L H ht hL hH (he _ hd) hu hg).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg) hi

/-- **峰点半高超水平集的正面积**

对任意圆盘弱解 $`s`，$`y\in X` 和 $`\ell>0`，有 $`|L_{1/2}|_D>0`。 -/
theorem peak_level_positive (s : Solution) {y : ℂ} {l : ℝ} (hy : y ∈ X) (hl : 0 < l) :
    0 < area.real (peakSet s y l (1/2)) := by
  have hc : ContinuousAt (peak s y l) y := (peak_reg s y l y hy).continuousAt
  have hp : 1/2 < peak s y l y := by norm_num [peak]
  have hn : ∀ᶠ x in 𝓝 y, x ∈ ball y l ∧ 1/2 < peak s y l x :=
    (show ∀ᶠ x in 𝓝 y, x ∈ ball y l from ball_mem_nhds y hl).and
      (continuousAt_const.eventually_lt hc hp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hcl : y ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hy
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hcl r hr
  apply ENNReal.toReal_pos _ (measure_ne_top area _)
  rw [area, Measure.restrict_apply (peak_meas _ _ _ _)]
  apply ne_of_gt
  have hm := (isOpen_ball.inter isOpen_ball).measure_pos volume
    (show ((ball y r) ∩ (ball (0 : ℂ) 1)).Nonempty from
      ⟨x, mem_ball.mpr (by rwa [dist_comm]), hx⟩)
  exact hm.trans_le (measure_mono fun z hz =>
    ⟨⟨⟨ball_subset_closedBall hz.2, (hsub hz.1).1⟩, (hsub hz.1).2⟩, hz.2⟩)

/-- **缩小尺度时峰值零水平集面积与指数面积**

对圆盘弱解 $`s`、$`y\in\mathbb C`、$`\theta>0,\ \ell=\theta e^{-u(y)/2}` 和 $`A>0`，
若 $`\ell^2/(64A)\le |L_0|_D`，则 $`\theta^2 e^{-1}/(64A)\le\int_{D\cap B_\ell(y)}e^u`。 -/
theorem peak_lower_of_level_scaled (s : Solution) (y : ℂ) {l A θ : ℝ}
    (hθ : 0 < θ) (he : l = θ * exp (-(s.u y) / 2)) (hA : 0 < A)
    (hl : l ^ 2 / (64 * A) ≤ area.real (peakSet s y l 0)) :
    exp (-1) / (64 * A) * θ ^ 2 ≤ s.volumeOn (ball y l) := by
  have hp : 0 < l := he.symm ▸ mul_pos hθ (exp_pos _)
  have hbound : (∫ _ in peakSet s y l 0, exp (s.u y - 1) ∂area) ≤
      ∫ x in peakSet s y l 0, exp (s.u x) ∂area := by
    refine setIntegral_mono_on (integrable_const _) (int_area s.reg.cont.rexp).restrict
      (peak_meas _ _ _ _) ?_
    intro x hx
    have hx' : 0 < peak s y l x := hx.2
    unfold peak at hx'
    exact exp_le_exp.mpr (by
      linarith [show 0 ≤ (4 / l ^ 2) * ‖x-y‖ ^ 2 by positivity])
  rw [setIntegral_const, smul_eq_mul] at hbound
  have hh : (∫ x in peakSet s y l 0, exp (s.u x) ∂area) ≤ s.volumeOn (ball y l) :=
    setIntegral_mono_set (int_area s.reg.cont.rexp).restrict
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hx => hx.1.2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans (hbound.trans hh))
  rw [he, mul_pow, sq (exp _), ← exp_add, div_mul_eq_mul_div, div_mul_eq_mul_div,
    mul_assoc (θ ^ 2), ← exp_add, show -(s.u y)/2 + -(s.u y)/2 + (s.u y - 1) = -1 by ring]
  exact div_le_div_of_nonneg_right (mul_comm _ _).le (mul_pos (by norm_num) hA).le

/-- **峰值零水平集面积与指数面积**

对圆盘弱解 $`s`、$`y\in\mathbb C`、$`\ell=e^{-u(y)/2}` 和 $`A>0`，
若 $`\ell^2/(64A)\le |L_0|_D`，则 $`e^{-1}/(64A)\le\int_{D\cap B_\ell(y)}e^u`。 -/
theorem peak_lower_of_level (s : Solution) (y : ℂ) {l A : ℝ}
    (he : l = exp (-(s.u y) / 2)) (hA : 0 < A)
    (hl : l ^ 2 / (64 * A) ≤ area.real (peakSet s y l 0)) :
    exp (-1) / (64 * A) ≤ s.volumeOn (ball y l) := by
  simpa using peak_lower_of_level_scaled s y zero_lt_one (by simpa using he) hA hl

/-- **近似峰缩小尺度内的指数面积下界**

对每个 $`M>0`，存在 $`c>0`。对任意圆盘弱解 $`s=(K,h,u)` 和 $`y\in X`，若
$`0<\theta\le1,\ \ell=\theta e^{-u(y)/2}<1/4`，$`h\le M` 于 $`Y`，并且在
$`X\cap \overline B_\ell(y)` 上 $`u\le u(y)+2`，则
$`c\theta^2\le\int_{D\cap B_\ell(y)}e^u`。 -/
theorem peak_mass_scaled {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Solution) (y : ℂ) (l θ : ℝ), y ∈ X → 0 < θ → θ ≤ 1 →
      l = θ * exp (-(s.u y) / 2) → l < 1/4 → (∀ x ∈ Y, s.h x ≤ M) →
      (∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) →
      c * θ ^ 2 ≤ s.volumeOn (ball y l) := by
  obtain ⟨P, hP, hsob⟩ := small_support_measure_le
  obtain ⟨B, hB, hen⟩ := peak_energy_scaled hM
  refine ⟨exp (-1) / (64 * (P * B)), by positivity, ?_⟩
  intro s y l θ hy hθ hθ' he hl hh hup
  have hp : 0 < l := he.symm ▸ mul_pos hθ (exp_pos _)
  let m := fun k => area.real (peakSet s y l k)
  have hm : Antitone m := by
    intro a b hab
    exact measureReal_mono fun _ hx => ⟨hx.1, hab.trans_lt hx.2⟩
  have hPB := mul_pos hP hB
  refine peak_lower_of_level_scaled s y hθ he hPB
    (peak_iteration hPB hp hm (peak_level_positive s hy hp) ?_)
  intro k d hk hd hkd
  obtain ⟨f, hf, hz, hu, hg, hi⟩ := hen s y l θ k d hθ hθ' he hl hh hup hk hd hkd
  have hs := hsob y f _ _ hf (peak_meas s y l k) (peak_meas s y l (k+d))
    (fun x hx h => hz x hx (hl.le.trans h)) (fun x _ hx => hu x hx) hg
  refine hs.trans ((mul_le_mul_of_nonneg_left hi
    (mul_nonneg hP.le measureReal_nonneg)).trans_eq ?_)
  dsimp [m]
  ring

/-- **近似峰自然尺度内的指数面积下界**

对每个 $`M>0`，存在 $`c>0`。对任意圆盘弱解 $`s=(K,h,u)` 和 $`y\in X`，若
$`\ell=e^{-u(y)/2}<1/4`，$`h\le M` 于 $`Y`，并且在
$`X\cap \overline B_\ell(y)` 上 $`u\le u(y)+2`，则
$`c\le\int_{D\cap B_\ell(y)}e^u`。 -/
theorem peak_mass {M : ℝ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Solution) (y : ℂ) (l : ℝ), y ∈ X →
      l = exp (-(s.u y) / 2) → l < 1/4 → (∀ x ∈ Y, s.h x ≤ M) →
      (∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) →
      c ≤ s.volumeOn (ball y l) := by
  obtain ⟨c, hc, H⟩ := peak_mass_scaled hM
  refine ⟨c, hc, ?_⟩
  intro s y l hy he hl hh hup
  simpa using H s y l 1 hy zero_lt_one le_rfl (by simpa using he) hl hh hup

end GeometricAnalysis.NegativeLiouville
end
