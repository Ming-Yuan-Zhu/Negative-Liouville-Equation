module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.NormalTrace

set_option doc.verso true

/-!
# 法向矩面积误差转化为边界误差

记 $`m=T_{-ry}`，$`W(z)=V_y(m(z))`，
$`S(D,y,r,z)=D(m(z))[W(z)]/(1-r^2)`。
-/

public noncomputable section

open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

variable {P : ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}

/-- **法向矩转换恒等式**　设 $`P>0,\ y\in Y,\ 1/2\le r<1`，
$`F,f,A,a\in C(X)`，$`G,D:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)` 连续，
$`L` 为实线性泛函。若 $`\int_D F G(m)[W]=-2\int_Y A D(m)[W]`，
$`P\int_D L[W]f=\int_Y L[W]a`，则
$`\int_Y (A S(D)+a S(L/(2P)))=-\frac12\int_D
(F G(m)[W]/(1-r^2)-f L[W]/(1-r^2))`。 -/
theorem kw_area_transfer_eq {y : ℂ} {r : ℝ} {F f A a : Scalar}
    {G : ℂ → ℂ →L[ℝ] ℝ} {L : ℂ →L[ℝ] ℝ}
    (hy : y ∈ Y) (hr : 1/2 ≤ r ∧ r < 1) (hP : 0 < P)
    (hF : ContinuousOn F X) (hf : ContinuousOn f X)
    (hA : ContinuousOn A X) (ha : ContinuousOn a X)
    (hG : ContinuousOn G X) (hD : ContinuousOn D X)
    (he : (∫ z, F z * G (mob (-(r • y)) z) (kwField y (mob (-(r • y)) z)) ∂area) =
      -2 * ∫ z, A z * D (mob (-(r • y)) z) (kwField y (mob (-(r • y)) z)) ∂ds)
    (he' : P * (∫ z, L (kwField y (mob (-(r • y)) z)) * f z ∂area) =
      ∫ z, L (kwField y (mob (-(r • y)) z)) * a z ∂ds) :
    (∫ z, A z * scaledDir D y r z +
        a z * scaledDir (fun _ ↦ (1/(2*P)) • L) y r z ∂ds) =
      (-1/2 : ℝ) * ∫ z, F z * G (mob (-(r • y)) z)
        (kwField y (mob (-(r • y)) z)) / (1 - r^2) -
        f z * L (kwField y (mob (-(r • y)) z)) / (1 - r^2) ∂area := by
  let m := mob (-(r • y))
  let W := kwField y ∘ m
  have hm' : ‖-(r • y)‖ < 1 := by rw [norm_neg]; exact kw_radius hy hr
  have hm : ContinuousOn m X :=
    fun z hz ↦ (mob_reg hm' z hz).continuousAt.continuousWithinAt
  have hmX : MapsTo m X X := fun _ hz ↦ mob_X hm' hz
  have hw : ContinuousOn W X :=
    (show Continuous (kwField y) by unfold kwField; fun_prop).comp_continuousOn hm
  have h₁ : Integrable (fun z ↦ F z * G (m z) (W z) / (1-r^2)) area :=
    int_area ((hF.mul ((hG.comp hm hmX).clm_apply hw)).div_const _)
  have h₂ : Integrable (fun z ↦ f z * L (W z) / (1-r^2)) area :=
    int_area ((hf.mul (L.continuous.comp_continuousOn hw)).div_const _)
  have h₃ : Integrable (fun z ↦ A z * scaledDir D y r z) ds :=
    int_ds ((hA.mul (((hD.comp hm hmX).clm_apply hw).div_const _)).mono sphere_subset_closedBall)
  have h₄ : Integrable (fun z ↦ a z * scaledDir (fun _ ↦ (1/(2*P)) • L) y r z) ds :=
    int_ds ((ha.mul ((((1/(2*P)) • L).continuous.comp_continuousOn hw).div_const _)).mono
      sphere_subset_closedBall)
  have heq (z : ℂ) : a z * scaledDir (fun _ ↦ (1/(2*P)) • L) y r z =
      (1/(2*P)) * (L (W z) * a z) / (1-r^2) := by
    change a z * ((1/(2*P)) * L (W z) / (1-r^2)) = _
    ring
  change (∫ z, F z * G (m z) (W z) ∂area) = -2 * ∫ z, A z * D (m z) (W z) ∂ds at he
  change P * (∫ z, L (W z) * f z ∂area) = ∫ z, L (W z) * a z ∂ds at he'
  change _ = (-1 / 2 : ℝ) * ∫ z, F z * G (m z) (W z) / (1-r^2) -
    f z * L (W z) / (1-r^2) ∂area
  rw [integral_add h₃ h₄,integral_sub h₁ h₂]
  simp_rw [heq,show ∀ z, A z * scaledDir D y r z = A z * D (m z) (W z) / (1-r^2)
    from fun z ↦ (mul_div_assoc _ _ _).symm]
  rw [integral_div,integral_div,integral_const_mul,← he',integral_div,integral_div,he]
  simp_rw [mul_comm (f _) (L (W _))]
  have hr' : 0 < 1-r^2 := by nlinarith [hr.1,hr.2]
  field_simp
  ring

/-- **由面积矩到法向边界条件**　设 $`P>0,\ y_n\in Y,\ y_n\to p,\ \rho_n\to1`，
最终 $`1/2\le\rho_n<1`，记 $`m_n=T_{-\rho_n y_n},\ W_n=V_{y_n}\circ m_n`。
设 $`f,a` 为闭盘连续实函数，$`F_n,A_n` 最终在闭盘连续，$`F_n\to f` 一致。
设 $`G_n,g,D:X\to\mathcal L_{\mathbb R}(\mathbb C,\mathbb R)` 连续且 $`G_n\to g` 一致。
若最终 $`\int_D F_n G_n(m_n)[W_n]=-2\int_Y A_n D(m_n)[W_n]`，
$`P\int_D g(p)[W_n] f=\int_Y g(p)[W_n]a`，则
$`\int_Y(A_n S(D,y_n,\rho_n)+a S(g(p)/(2P),y_n,\rho_n))\,ds\to0`。 -/
theorem kw_area_transfer {p : ℂ} {y : ℕ → ℂ} {ρ : ℕ → ℝ}
    {F A : ℕ → Scalar} {f a : Scalar} {G : ℕ → ℂ → ℂ →L[ℝ] ℝ} {g : ℂ → ℂ →L[ℝ] ℝ}
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (hr : ∀ᶠ n in atTop, 1/2 ≤ ρ n ∧ ρ n < 1) (hr1 : Tendsto ρ atTop (𝓝 1))
    (hF : ∀ᶠ n in atTop, ContinuousOn (F n) X) (hf : ContinuousOn f X)
    (hFt : TendstoUniformlyOn F f atTop X)
    (hG : ∀ n, ContinuousOn (G n) X) (hg : ContinuousOn g X)
    (hGt : TendstoUniformlyOn G g atTop X)
    (hA : ∀ᶠ n in atTop, ContinuousOn (A n) X) (ha : ContinuousOn a X)
    (hD : ContinuousOn D X) (hP : 0 < P)
    (he : ∀ᶠ n in atTop,
      (∫ z, F n z * G n (mob (-(ρ n • y n)) z) (kwField (y n) (mob (-(ρ n • y n)) z))
        ∂area) = -2 * ∫ z, A n z * D (mob (-(ρ n • y n)) z)
          (kwField (y n) (mob (-(ρ n • y n)) z)) ∂ds)
    (he' : ∀ᶠ n in atTop,
      P * (∫ z, g p (kwField (y n) (mob (-(ρ n • y n)) z)) * f z ∂area) =
        ∫ z, g p (kwField (y n) (mob (-(ρ n • y n)) z)) * a z ∂ds) :
    Tendsto (fun n ↦ ∫ z, A n z * scaledDir D (y n) (ρ n) z +
      a z * scaledDir (fun _ ↦ (1/(2*P)) • g p) (y n) (ρ n) z ∂ds)
      atTop (𝓝 0) := by
  classical
  let F' (n : ℕ) := if ContinuousOn (F n) X then F n else f
  have hc (n : ℕ) : ContinuousOn (F' n) X := by
    unfold F'
    split_ifs with h
    · exact h
    exact hf
  have ht : TendstoUniformlyOn F' f atTop X :=
    hFt.congr (hF.mono fun n hn z _ ↦ congrFun (show F n = F' n from (ite_eq_left hn).symm) z)
  have h := (kw_area_error hy hyp hr hr1 hc hf ht hG hg hGt).const_mul (-1/2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hF,hA,hr,he,he'] with n hFn hAn hrn hen he'n
  rw [show F' n = F n from ite_eq_left hFn]
  exact (kw_area_transfer_eq (hy n) hrn hP hFn hf hAn ha (hG n) hD hen he'n).symm

end GeometricAnalysis.NegativeLiouville
end
