module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalFlux
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 去点圆盘上的凸对数截断
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {q x : ℂ} {t : ℝ}

/-- **正部平滑原函数的凸性与正值**　设 $`F(s)=\int_0^s\sigma(\tau)\,d\tau`，
其中 $`\sigma` 为三次截断。则 $`F\in C^2(\mathbb R)`，$`F(2)>0`，
$`F'=\sigma` 且 $`F''\ge0`。 -/
theorem posPrimitive_convex : ContDiff ℝ 2 posPrimitive ∧ 0 < posPrimitive 2 ∧
    deriv posPrimitive = truncStep ∧ ∀ x : ℝ, 0 ≤ deriv (deriv posPrimitive) x := by
  have ht := truncStep_spec
  have hd : deriv posPrimitive = truncStep := funext fun x ↦ (posPrimitive_spec.2 x).1.deriv
  have hc : ContDiff ℝ (1+1) posPrimitive := by
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨posPrimitive_spec.1.differentiable one_ne_zero, by simp, hd.symm ▸ ht.1⟩
  refine ⟨hc,?_,hd,fun x ↦ ?_⟩
  · have he : EqOn truncStep (fun _ ↦ (1:ℝ)) (uIcc (1:ℝ) 2) := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
      exact fun y hy ↦ (ht.2 y).2.2.2.2.2.2 hy.1
    have hi := ht.1.continuous.intervalIntegrable (μ := volume)
    rw [posPrimitive, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2),
      intervalIntegral.integral_congr he]
    have h := (posPrimitive_spec.2 1).2.1
    unfold posPrimitive at h
    norm_num
    linarith
  · rw [hd,(ht.2 x).2.2.1.deriv]
    exact (ht.2 x).2.2.2.1

@[expose] def coreLog (q : ℂ) (t : ℝ) : Scalar :=
  fun z ↦ 2 + t * (log (‖z-q‖^2) - log 4)

@[expose] def coreCut (q : ℂ) (t : ℝ) : Scalar :=
  fun z ↦ if z = q then 0 else posPrimitive (coreLog q t z)

/-- **去点对数函数的调和性及法向导数**　给定 $`q\in Y,t\in\mathbb R`，
$`G_t(z)=2+t\log(|z-q|^2/4)` 在每点 $`x\ne q` 附近调和，
且 $`x\in Y\setminus\{q\}` 时 $`\partial_\nu G_t(x)=t`。 -/
theorem coreLog_jet (hq : q ∈ Y) (t : ℝ) (hne : x ≠ q) :
    HarmonicAt (coreLog q t) x ∧ (x ∈ Y → fderiv ℝ (coreLog q t) x x = t) := by
  constructor
  · have ha : AnalyticAt ℂ (fun z ↦ z-q) x := by fun_prop
    have hh := (ha.harmonicAt_log_norm (sub_ne_zero.mpr hne)).const_smul (c := (2:ℝ))
    unfold coreLog
    simp only [log_pow,Nat.cast_ofNat]
    exact (harmonicAt_const 2).add ((hh.sub (harmonicAt_const (log 4))).const_smul (c := t))
  intro hx
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hd := (((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const q).norm_sq.log hn).sub_const
    (log 4)).const_mul t).const_add 2
  simp only [id_eq] at hd
  unfold coreLog
  rw [hd.fderiv]
  change t * ((‖x-q‖^2)⁻¹ * ((2 : ℕ) • inner ℝ (x-q) x)) = t
  have he : (2 : ℕ) • inner ℝ (x-q) x = ‖x-q‖^2 := by
    rw [two_smul,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,
      real_inner_comm q x,mem_sphere_zero_iff_norm.mp hx,mem_sphere_zero_iff_norm.mp hq]
    ring
  rw [he,inv_mul_cancel₀ hn,mul_one]

/-- **凸对数截断的支集避开奇点**　若 $`q\in\mathbb C,t>0`，
$`\varphi_t(q)=0`，$`\varphi_t(z)=F(2+t\log(|z-q|^2/4))` 于 $`z\ne q`，
则 $`q\notin\operatorname{supp}\varphi_t`（闭支集）。 -/
theorem coreCut_away (q : ℂ) (ht : 0 < t) : q ∉ tsupport (coreCut q t) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [ball_mem_nhds q (exp_pos (-1/t))] with x hx
  by_cases hn : x = q
  · simp [coreCut,hn]
  have h : log ‖x-q‖ < -1/t := by
    rw [← exp_lt_exp,exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),← dist_eq_norm]
    exact mem_ball.mp hx
  have h' : coreLog q t x ≤ 0 := by
    rw [coreLog,log_pow,Nat.cast_ofNat]
    linarith only [(lt_div_iff₀ ht).mp h,mul_nonneg ht.le (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]
  have hs := (posPrimitive_spec.2 (coreLog q t x)).2
  exact (ite_eq_right hn).trans (le_antisymm (hs.2.trans (max_le h' le_rfl)) hs.1)

/-- **凸对数截断的正则性与符号**　若 $`q\in Y,t>0`，则 $`\varphi_t` 在每个
$`x\in X` 附近为 $`C^2`，$`\Delta\varphi_t\ge0`，$`0\le\varphi_t\le2`，
且 $`0\le\partial_\nu\varphi_t\le t` 于 $`Y`。 -/
theorem coreCut_jet (hq : q ∈ Y) (ht : 0 < t) (hx : x ∈ X) :
    ContDiffAt ℝ 2 (coreCut q t) x ∧ 0 ≤ Δ (coreCut q t) x ∧
    (0 ≤ coreCut q t x ∧ coreCut q t x ≤ 2) ∧
    (x ∈ Y → 0 ≤ inner ℝ (∇ (coreCut q t) x) x ∧ inner ℝ (∇ (coreCut q t) x) x ≤ t) := by
  by_cases hn : x = q
  · subst x
    have hz : coreCut q t =ᶠ[𝓝 q] Function.const ℂ 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (coreCut_away q ht)
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hz,?_⟩
    rw [(laplacian_congr_nhds hz).eq_of_nhds, hz.gradient_eq, hz.eq_of_nhds, gradient_const]
    simp [Function.const,ht.le]
  have he : coreCut q t =ᶠ[𝓝 x] posPrimitive ∘ coreLog q t := by
    filter_upwards [continuousAt_id.eventually_ne hn] with z hz
    exact ite_eq_right hz
  obtain ⟨hh,hν⟩ := coreLog_jet hq t hn
  obtain ⟨hc,_,_,h₂⟩ := posPrimitive_convex
  refine ⟨(hc.contDiffAt.comp x hh.1).congr_of_eventuallyEq he,?_,?_,?_⟩
  · rw [(laplacian_congr_nhds he).eq_of_nhds, hc.contDiffAt.laplacian_comp hh.1,
      hh.2.self_of_nhds, Pi.zero_apply, mul_zero, add_zero]
    exact mul_nonneg (h₂ _) (sq_nonneg _)
  · have hl : log (‖x-q‖^2) ≤ log 4 := by
      have h := (norm_sub_le x q).trans (add_le_add (mem_closedBall_zero_iff.mp hx)
        (mem_sphere_zero_iff_norm.mp hq).le)
      exact log_le_log (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
        (by nlinarith [norm_nonneg (x-q)])
    have h := (posPrimitive_spec.2 (coreLog q t x)).2
    rw [he.eq_of_nhds, Function.comp_apply]
    exact ⟨h.1,h.2.trans (max_le (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hl))) zero_le_two)⟩
  intro hy
  have hd := (posPrimitive_spec.2 (coreLog q t x)).1.comp_hasFDerivAt x
    (hh.1.differentiableAt (by decide)).hasFDerivAt
  rw [inner_gradient_left,he.fderiv_eq,hd.fderiv]
  change 0 ≤ truncStep (coreLog q t x) * (fderiv ℝ (coreLog q t) x x) ∧
    truncStep (coreLog q t x) * (fderiv ℝ (coreLog q t) x x) ≤ t
  rw [hν hy]
  exact ⟨mul_nonneg (truncStep_spec.2 _).1 ht.le,
    mul_le_of_le_one_left ht.le (truncStep_spec.2 _).2.1⟩

end GeometricAnalysis.NegativeLiouville
end
