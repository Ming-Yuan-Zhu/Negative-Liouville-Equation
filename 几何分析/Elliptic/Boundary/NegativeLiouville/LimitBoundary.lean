module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLimit
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalRegularityReflection
public import «几何分析».DiskAnalysis.Normal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.TietzeExtension
import «几何分析».DiskAnalysis.BoundaryRegularity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 去点峰极限在圆周上的单侧法向导数

令 $`D=B_1(0),\ X=\overline D,\ Y=\partial D,\ J=(-\pi,\pi]`，
$`\gamma(t)=e^{it}`。取弱解列 $`s_n` 在边界峰 $`y_n\to p` 处的共形拉回
去点极限 $`v`，转置弱式系数为 $`|K(p)|,h(p)`，去点为 $`q=-p`。
记 $`F(t)=-2|K(p)|e^t,\ G(t)=2(h(p)e^{t/2}-1)`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace EuclideanGeometry
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **峰极限的局部化转置恒等式**　设 $`r>0`，$`u:\mathbb C\to\mathbb R` 在
$`X\setminus B_r(q)` 上等于 $`v`。若 $`\varphi\in C^2(\mathbb C,\mathbb R)`
在 $`X\cap B_r(q)` 为零且 $`\partial_\nu\varphi=0` 于 $`Y`，
则 $`\int_Du\Delta\varphi+\int_D F(u)\varphi+\int_Y G(u)\varphi\,ds=0`。 -/
theorem PeakLimit.localized_weak (hl : PeakLimit s y p K h v) {r : ℝ} (hr : 0 < r)
    {u φ : Scalar} (hu : ∀ x ∈ X, r ≤ dist x (-p) → u x = v x)
    (hφ : ContDiff ℝ 2 φ) (hz : ∀ x ∈ X, dist x (-p) < r → φ x = 0)
    (hn : ∀ x ∈ Y, fderiv ℝ φ x x = 0) :
    (∫ x, u x * Δ φ x ∂area) + (∫ x, -2 * (|K p| * exp (u x)) * φ x ∂area) +
      (∫ x, 2 * (h p * exp (u x / 2) - 1) * φ x ∂ds) = 0 := by
  let χ : ContDiffBump (-p) := ⟨r/4, r/2, by positivity, by linarith⟩
  let ψ := fun x ↦ (1 - χ x) * φ x
  have hψ : ContDiff ℝ 2 ψ := (contDiff_const.sub χ.contDiff).mul hφ
  have he : -p ∉ tsupport ψ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ball_mem_nhds (-p) χ.rIn_pos] with x hx
    simp [ψ, χ.one_of_mem_closedBall (ball_subset_closedBall hx)]
  have hw := hl.weak ψ (fun _ _ ↦ hψ.contDiffAt) he
  have ha (x : ℂ) (hd : r ≤ dist x (-p)) : ψ =ᶠ[𝓝 x] φ := by
    have ht : χ.rOut < dist x (-p) := (half_lt_self hr).trans_le hd
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds ht)] with z h
    change χ.rOut < dist z (-p) at h
    simp [ψ, χ.zero_of_le_dist (le_of_lt h)]
  have hψφ : EqOn ψ φ X := by
    intro x hx
    rcases lt_or_ge (dist x (-p)) r with ht | ht
    · simp [ψ, hz x hx ht]
    exact (ha x ht).eq_of_nhds
  have hν : (∫ x, v x * inner ℝ (∇ ψ x) x ∂ds) = 0 := by
    refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
    have hxd := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one x
      (sphere_subset_closedBall hx)
    have hd := fderivWithin_congr' (𝕜 := ℝ) hψφ (sphere_subset_closedBall hx)
    rw [(hψ.differentiable (by decide) x).fderivWithin hxd,
      (hφ.differentiable (by decide) x).fderivWithin hxd] at hd
    dsimp only [Pi.zero_apply]
    rw [inner_gradient_left, hd, hn _ hx, mul_zero]
  have hΔ : (∫ x, u x * Δ φ x ∂area) = ∫ x, v x * Δ ψ x ∂area := by
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x ∂area, x ∈ ball (0:ℂ) 1 from ae_restrict_mem measurableSet_ball]
      with x hx
    rcases lt_or_ge (dist x (-p)) r with ht | ht
    · have hf : φ =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [isOpen_ball.mem_nhds hx, isOpen_ball.mem_nhds (mem_ball.mpr ht)]
          with z hz' hd
        exact hz _ (ball_subset_closedBall hz') (mem_ball.mp hd)
      have hg : ψ =ᶠ[𝓝 x] φ := (isOpen_ball.eventually_mem hx).mono
        fun _ hz' ↦ hψφ (ball_subset_closedBall hz')
      rw [(laplacian_congr_nhds hg).eq_of_nhds, (laplacian_congr_nhds hf).eq_of_nhds]
      simp
    rw [hu _ (ball_subset_closedBall hx) ht, (laplacian_congr_nhds (ha x ht)).eq_of_nhds]
  have hA : (∫ x, -2 * (|K p| * exp (u x)) * φ x ∂area) =
      -2 * (∫ x, |K p| * exp (v x) * ψ x ∂area) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    rw [hψφ hx, mul_assoc]
    rcases lt_or_ge (dist x (-p)) r with ht | ht
    · simp [hz _ hx ht]
    rw [hu _ hx ht]
  have hB : (∫ x, 2 * (h p * exp (u x / 2) - 1) * φ x ∂ds) =
      2 * (∫ x, (h p * exp (v x / 2) - 1) * ψ x ∂ds) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ds_mem] with x hy
    have hx := sphere_subset_closedBall hy
    rw [hψφ hx, mul_assoc]
    rcases lt_or_ge (dist x (-p)) r with ht | ht
    · simp [hz _ hx ht]
    rw [hu _ hx ht]
  rw [hΔ, hA, hB]
  linarith only [hν, hw]

/-- **反演偶对称函数的法向导数**　设 $`x\in Y`，$`H:\mathbb C\to\mathbb R`。
若 $`H\circ\mathrm{foldDisk}` 在 $`x` 处可微，其中 $`\mathrm{foldDisk}`
在 $`X` 上为恒等而在盘外作圆周反演，则 $`D(H\circ\mathrm{foldDisk})(x)[x]=0`。 -/
theorem foldDisk_normal {x : ℂ} (hx : x ∈ Y) {H : Scalar}
    (hd : DifferentiableAt ℝ (H ∘ foldDisk) x) :
    fderiv ℝ (H ∘ foldDisk) x x = 0 := by
  let ι := inversion (0:ℂ) 1
  have he : (H ∘ foldDisk) ∘ ι = H ∘ foldDisk := by
    funext z
    have hf := foldDisk_spec.2.2
    by_cases hz : z ∈ X
    · simp only [Function.comp_apply, ι, (hf z hz).1, (hf z hz).2]
    have hι : ι z ∈ X := by
      rw [mem_closedBall_zero_iff, show ι z = _ from rfl, norm_inversion_zero_one]
      exact (inv_lt_one_of_one_lt₀ (by simpa [X, mem_closedBall_zero_iff] using hz)).le
    change H (foldDisk (ι z)) = H (foldDisk z)
    rw [(hf (ι z) hι).1, foldDisk, ite_eq_right (show ¬dist z 0 ≤ 1 from hz)]
  have hnorm := mem_sphere_zero_iff_norm.mp hx
  have hne : x ≠ 0 := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hι : ι x = x := inversion_of_mem_sphere hx
  have h := fderiv_comp x (show DifferentiableAt ℝ (H ∘ foldDisk) (ι x) from hι.symm ▸ hd)
    (show DifferentiableAt ℝ ι x from
      (contDiffAt_inversion (n := 2) hne).differentiableAt (by decide))
  rw [he] at h
  have ha := DFunLike.congr_fun h x
  simp [ι, fderiv_inversion, hnorm, inversion_of_mem_sphere hx,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg] at ha
  linarith

/-- **峰极限的局部 Neumann 势分解**　对每个 $`r>0`，存在
$`d=(d_1,d_2)\in L^4(D)\times L^4(J)` 和 $`H:\mathbb C\to\mathbb R`，使
$`\int_D d_1+\int_J d_2=0`，$`d_1=F(v)` 在 $`D\setminus B_r(q)` 几乎处处成立，
$`d_2=G(v\circ\gamma)` 在 $`J\setminus\gamma^{-1}(B_r(q))` 几乎处处成立。
在 $`X\setminus B_r(q)` 上有 $`v=H+Td`，其中 $`T` 为圆盘 Neumann 势。
当 $`x\in X,\ |x-q|>r` 时，$`H` 在 $`x` 附近调和；若再有
$`x\in Y`，则 $`\partial_\nu H(x)=0`。 -/
theorem PeakLimit.decompose (hl : PeakLimit s y p K h v) {r : ℝ} (hr : 0 < r) :
    ∃ (d : Data) (H : Scalar), totalSource d = 0 ∧
      (∀ᵐ z ∂area, r ≤ dist z (-p) → d.1 z = -2 * (|K p| * exp (v z))) ∧
      (∀ᵐ t ∂arc, r ≤ dist (circleMap 0 1 t) (-p) →
        d.2 t = 2 * (h p * exp (v (circleMap 0 1 t)/2) - 1)) ∧
      (∀ z ∈ X, r ≤ dist z (-p) → v z = H z + diskExtension (TC d) z) ∧
      (∀ z ∈ X, r < dist z (-p) → HarmonicAt H z ∧ (z ∈ Y → fderiv ℝ H z z = 0)) := by
  let E := X \ ball (-p) r
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hl.peak.2.1 (.of_forall hl.peak.1)
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  have he : IsClosed E := isClosed_closedBall.sdiff isOpen_ball
  have hv : ContinuousOn v E := hl.reg.mono
    (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hr)))
  let V : C(E, ℝ) := ⟨E.domRestrict v, continuousOn_iff_continuous_domRestrict.mp hv⟩
  obtain ⟨u,hu⟩ := V.exists_restrict_eq he
  have heq (z : ℂ) (hz : z ∈ X) (hd : r ≤ dist z (-p)) : u z = v z :=
    DFunLike.congr_fun hu (⟨z,hz,not_lt.mpr hd⟩ : E)
  let f : Scalar := fun z ↦ -2 * (|K p| * exp (u z))
  let g : Scalar := fun z ↦ 2 * (h p * exp (u z/2) - 1)
  have hf : ContinuousOn f X :=
    continuousOn_const.mul (continuousOn_const.mul u.continuous.continuousOn.rexp)
  have hg : ContinuousOn g Y :=
    continuousOn_const.mul
      ((continuousOn_const.mul (u.continuous.continuousOn.div_const 2).rexp).sub continuousOn_const)
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hg
  obtain ⟨_,_,hcor⟩ := local_correction hq hr (show 0 ≤ |A| + |B| by positivity)
  obtain ⟨d,_,hzero,h₁,h₂⟩ := hcor f g hf hg
    (fun x hx _ ↦ by
      simpa using (hA x hx).trans ((le_abs_self A).trans (le_add_of_nonneg_right (abs_nonneg B))))
    (fun x hx _ ↦ by
      simpa using (hB x hx).trans ((le_abs_self B).trans (le_add_of_nonneg_left (abs_nonneg A))))
  let P := diskExtension (TC d)
  have hc : ContinuousOn P X := continuousOn_diskExtension _
  have ha : HarmonicOnNhd (((u : Scalar) - P) ∘ foldDisk) {x | r < dist (foldDisk x) (-p)} := by
    refine reflect_harmonic (u.continuous.continuousOn.sub hc) ?_
    intro φ hφ hz hn
    have hw := hl.localized_weak hr heq hφ hz hn
    have htc := TC_test (u := d) (q := TC d) (c := 0) (by rw [map_zero,zero_add]) hφ
    rw [hzero,mul_zero] at htc
    have harea : (∫ x, d.1 x * φ x + P x * Δ φ x ∂area) =
        (∫ x, f x * φ x ∂area) + (∫ x, P x * Δ φ x ∂area) := by
      rw [← integral_add (f := fun x ↦ f x * φ x) (g := fun x ↦ P x * Δ φ x)
        (int_area (hf.mul hφ.continuous.continuousOn))
        (int_area (hc.mul hφ.continuous_laplacian.continuousOn))]
      refine integral_congr_ae ?_
      filter_upwards [area_mem,h₁] with x hx h
      rcases lt_or_ge (dist x (-p)) r with h' | h'
      · rw [hz x hx h', mul_zero, mul_zero]
      rw [h h']
    let γ := circleMap 0 1
    have harc : (∫ t, d.2 t * φ (γ t) - P (γ t) * fderiv ℝ φ (γ t) (γ t) ∂arc) =
        (∫ x, g x * φ x ∂ds) := by
      rw [ds, integral_map (f := fun x ↦ g x * φ x) (continuous_circleMap 0 1).aemeasurable
        (int_ds (hg.mul hφ.continuous.continuousOn)).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [h₂] with t ht
      have hy : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
      change _ = g (γ t) * φ (γ t)
      rw [hn _ hy, mul_zero, sub_zero]
      rcases lt_or_ge (dist (γ t) (-p)) r with h' | h'
      · rw [hz _ (sphere_subset_closedBall hy) h',mul_zero,mul_zero]
      exact congrArg (· * φ (γ t)) (ht h')
    change (∫ x, d.1 x * φ x + P x * Δ φ x ∂area) +
      (∫ t, d.2 t * φ (γ t) - P (γ t) * fderiv ℝ φ (γ t) (γ t) ∂arc) = 0 at htc
    rw [harea,harc] at htc
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (f := fun x ↦ u x * Δ φ x) (g := fun x ↦ P x * Δ φ x)
      (int_area (u.continuous.continuousOn.mul hφ.continuous_laplacian.continuousOn))
      (int_area (hc.mul hφ.continuous_laplacian.continuousOn))]
    unfold f g at htc
    linarith only [hw, htc]
  refine ⟨d,((u : Scalar) - P) ∘ foldDisk,(totalSource_zero_iff d).mpr hzero,?_,?_,?_,?_⟩
  · filter_upwards [area_mem,h₁] with z hz h
    intro hd
    rw [h hd]
    simp only [f, heq _ hz hd]
  · filter_upwards [h₂] with t ht
    intro hd
    rw [ht hd]
    simp only [g, heq _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)) hd]
  · intro z hz hd
    rw [Function.comp_apply, (foldDisk_spec.2.2 z hz).1, Pi.sub_apply, heq z hz hd,
      sub_add_cancel]
  · intro z hz hd
    have hh := ha z (show r < dist (foldDisk z) (-p) by rw [(foldDisk_spec.2.2 z hz).1]; exact hd)
    exact ⟨hh, fun hy ↦ foldDisk_normal hy (hh.1.differentiableAt (by decide))⟩

open GeometricAnalysis.DiskPotential in
/-- **圆盘势的相对一阶正则性与法向边值**　设 $`x\in Y`，
$`d\in L^4(D)\times L^4(J)` 的总源项为零。若 $`b:\mathbb C\to\mathbb R`，
$`A,B\ge0,\delta>0`，且对每个充分靠近 $`x` 的 $`z\in X`，$`b` 在 $`z` 沿
$`X` 连续，$`|d_1|\le A` 在 $`D\cap B_\delta(z)` 几乎处处成立，
$`|d_2(t)-b(z)|\le B\sqrt{|z-\gamma(t)|}` 在 $`J\cap\gamma^{-1}(B_\delta(z))`
几乎处处成立，则 $`Td` 在 $`x` 沿 $`X` 为 $`C^1` 且
$`D_X(Td)(x)[x]=b(x)`。 -/
theorem neumann_potential_boundary {d : Data} (hd : totalSource d = 0)
    {x : ℂ} (hx : x ∈ Y) {b : Scalar} {A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hb : ∀ᶠ z in 𝓝[X] x, ContinuousWithinAt b X z)
    (hf : ∀ᶠ z in 𝓝[X] x, ∀ᵐ w ∂area, ‖z-w‖ < δ → |d.1 w| ≤ A)
    (hg : ∀ᶠ z in 𝓝[X] x, ∀ᵐ t ∂arc, ‖z-circleMap 0 1 t‖ < δ →
      |d.2 t - b z| ≤ B * √‖z-circleMap 0 1 t‖) :
    ContDiffWithinAt ℝ 1 (diskExtension (TC d)) X x ∧
      fderivWithin ℝ (diskExtension (TC d)) X x x = b x := by
  have hn := mem_sphere_zero_iff_norm.mp hx
  let u : QData 2 := 0
  have hq : (1 : ℝ) < 2 := by norm_num
  have hw : TC d = constantDisk 0 + TC d + jointPotential hq u := by
    have ha : qDisk area_source hq 0 = 0 := norm_le_zero_iff.mp (by
      simpa using qDisk_bound area_source hq 0)
    have hb : qDisk arc_source hq 0 = 0 := norm_le_zero_iff.mp (by
      simpa using qDisk_bound arc_source hq 0)
    simp [jointPotential,u,ha,hb]
  have hu : (u.1 : Scalar) =ᵐ[area] 0 := Lp.coeFn_zero _ _ _
  have hv : (u.2 : ℝ → ℝ) =ᵐ[arc] 0 := Lp.coeFn_zero _ _ _
  have hm : totalSource d + jointMean u = 0 := by
    rw [hd,jointMean,integral_eq_zero_of_ae hu,integral_eq_zero_of_ae hv]
    ring
  have hf' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ w ∂area, ‖z-w‖ < δ → |d.1 w + u.1 w| ≤ A := by
    filter_upwards [hf] with z hz
    filter_upwards [hz,hu] with w hw h
    simpa only [h,Pi.zero_apply,add_zero] using hw
  have hg' : ∀ᶠ z in 𝓝[X] x, ∀ᵐ t ∂arc, ‖z-circleMap 0 1 t‖ < δ →
      |d.2 t + u.2 t - b z| ≤ B * ‖z-circleMap 0 1 t‖ ^ (1/2 : ℝ) := by
    filter_upwards [hg] with z hz
    filter_upwards [hz,hv] with t ht h
    simpa only [h,Pi.zero_apply,add_zero,Real.sqrt_eq_rpow] using ht
  have hα : (0:ℝ) < 1/2 := by norm_num
  have hα' : (1:ℝ)/2 < 1 := by norm_num
  exact ⟨mixed_c1_withinAt hq u d hw hn.le hb hα hα' hA hB hδ hδ hf' hg',
    (mixed_normal hq u d hw hm hn hα hα' hA hB hδ hδ
      (hf'.self_of_nhdsWithin (sphere_subset_closedBall hx))
      (hg'.self_of_nhdsWithin (sphere_subset_closedBall hx))).2⟩


/-- **光滑余项与圆盘势之和的局部复合估计**　设
$`d\in L^4(D)\times L^4(J),\ x\in X`，$`H:\mathbb C\to\mathbb R`
在 $`x` 附近为 $`C^1`，记 $`V=H+Td`。若 $`G:\mathbb R\to\mathbb R` 在
$`V(x)` 附近为 $`C^1`，则存在 $`B\ge0,\eta>0`，使得任意
$`z,w\in X\cap B_\eta(x)` 满足 $`|G(V(w))-G(V(z))|\le B\sqrt{|z-w|}`。 -/
theorem neumann_modulus {d : Data} {x : ℂ} (hx : x ∈ X) {H : Scalar}
    (hH : ContDiffAt ℝ 1 H x) {G : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G (H x + diskExtension (TC d) x)) :
    let V := H + diskExtension (TC d)
    ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ z ∈ X, dist z x < η → ∀ w ∈ X, dist w x < η →
      |G (V w) - G (V z)| ≤ B * √(dist z w) := by
  intro V
  obtain ⟨L,S,hS,hL⟩ := hH.exists_lipschitzOnWith
  obtain ⟨M,U,hU,hM⟩ := hG.exists_lipschitzOnWith
  have hV : ContinuousWithinAt V X x := hH.continuousAt.continuousWithinAt.add
    (continuousOn_diskExtension (TC d) x hx)
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨b,hb,hu⟩ := Metric.mem_nhdsWithin_iff.mp (hV hU)
  let η := min (min a b) (1/2)
  let N := 4 / π * sourceSize d
  have hs' (z : ℂ) (hz : dist z x < η) : z ∈ S :=
    hs (mem_ball.mpr ((lt_min_iff.mp (lt_min_iff.mp hz).1).1))
  have hu' (z : ℂ) (hz : z ∈ X) (ht : dist z x < η) : V z ∈ U :=
    hu ⟨mem_ball.mpr ((lt_min_iff.mp (lt_min_iff.mp ht).1).2),hz⟩
  refine ⟨M * (L + |N|),η,by positivity,by unfold η; positivity,?_⟩
  intro z hz hzx w hw hwx
  have hh : dist (H z) (H w) ≤ L * √(dist z w) := by
    refine (hL.dist_le_mul _ (hs' z hzx) _ (hs' w hwx)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsmall : dist z w ≤ 1 := by
      linarith [dist_triangle z x w, dist_comm x w, show η ≤ 1/2 from min_le_right _ _]
    have h1 : √(dist z w) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hsmall⟩
    exact (sq_sqrt dist_nonneg).symm.le.trans (by
      rw [sq]
      exact mul_le_of_le_one_left (sqrt_nonneg _) h1)
  have hp : dist (diskExtension (TC d) z) (diskExtension (TC d) w) ≤
      |N| * √(dist z w) := by
    have ht := T_holder d (diskValue z) (diskValue w)
    rw [Subtype.dist_eq,diskValue_eq (mem_closedBall_zero_iff.mp hz),
      diskValue_eq (mem_closedBall_zero_iff.mp hw)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  rw [← Real.dist_eq,dist_comm, mul_assoc]
  refine (hM.dist_le_mul _ (hu' z hz hzx) _ (hu' w hw hwx)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact (dist_add_add_le _ _ _ _).trans (add_le_add hh hp)

/-- **峰极限的边界一阶正则性与经典 Neumann 条件**　若 $`v` 为弱解列
$`s_n` 在边界峰 $`y_n\to p` 处的去点极限，转置弱式的系数为
$`|K(p)|,h(p)`，则对任意 $`x\in Y\setminus\{-p\}`，$`v` 在 $`x` 沿闭盘
$`X` 为 $`C^1`，且 $`D_X v(x)[x]=2(h(p)e^{v(x)/2}-1)`。 -/
theorem PeakLimit.boundary (hl : PeakLimit s y p K h v) {x : ℂ} (hx : x ∈ Y) (hne : x ≠ -p) :
    ContDiffWithinAt ℝ 1 v X x ∧
      fderivWithin ℝ v X x x = 2 * (h p * exp (v x / 2) - 1) := by
  let r := dist x (-p)/2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  have hxr : r < dist x (-p) := half_lt_self (dist_pos.mpr hne)
  have hx' : x ∈ X := sphere_subset_closedBall hx
  obtain ⟨d,H,hd,hf,hg,he,hH⟩ := hl.decompose hr
  have hH' : ContDiffAt ℝ 1 H x := (hH x hx' hxr).1.1.of_le (by decide)
  let G : ℝ → ℝ := fun t ↦ 2 * (h p * exp (t/2) - 1)
  let P := diskExtension (TC d)
  let V := H + P
  have hG : ContDiff ℝ 1 G := by
    exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.div_const 2).exp).sub contDiff_const)
  obtain ⟨B,η,hB,hη,hmod⟩ := neumann_modulus (d := d) hx' hH' (G := G) hG.contDiffAt
  let δ := min (r/2) (η/2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hη)
  have hnear (z w : ℂ) (h1 : dist z x < δ) (h2 : ‖z-w‖ < δ) :
      r < dist w (-p) ∧ dist w x < η := by
    rw [← dist_eq_norm] at h2
    have hw : dist w x < δ+δ := (dist_triangle _ z _).trans_lt
      (add_lt_add ((dist_comm w z).trans_lt h2) h1)
    have h3 : δ ≤ r/2 := min_le_left _ _
    have h4 : δ ≤ η/2 := min_le_right _ _
    have h5 : dist x (-p) = r + r := (add_halves _).symm
    constructor <;> linarith [dist_triangle x w (-p),dist_comm x w]
  have hE : IsCompact (X \ ball (-p) r) := (isCompact_closedBall _ _).diff isOpen_ball
  have hv : ContinuousOn v (X \ ball (-p) r) := hl.reg.mono
    (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_ball_self hr)))
  obtain ⟨A,hA⟩ := hE.exists_bound_of_continuousOn
    (show ContinuousOn (fun z ↦ -2 * (|K p| * exp (v z))) (X \ ball (-p) r) from
      continuousOn_const.mul (continuousOn_const.mul hv.rexp))
  have hn : ∀ᶠ z in 𝓝[X] x, dist z x < δ := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)
  have heq : v =ᶠ[𝓝[X] x] V := by
    filter_upwards [self_mem_nhdsWithin,hn] with z hz h
    exact he _ hz (hnear z z h (by simpa using hδ)).1.le
  have hbnd : ContDiffWithinAt ℝ 1 P X x ∧ fderivWithin ℝ P X x x = G (V x) := by
    refine neumann_potential_boundary (b := G ∘ V) hd hx (abs_nonneg A) hB hδ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,hn] with z hz h
      have hh := (hH z hz (hnear z z h (by simpa using hδ)).1).1
      exact hG.continuous.continuousAt.comp_continuousWithinAt
        (hh.1.continuousAt.continuousWithinAt.add (continuousOn_diskExtension (TC d) z hz))
    · filter_upwards [hn] with z h
      filter_upwards [area_mem,hf] with w hw hw'
      intro hzw
      have he' := (hnear z w h hzw).1
      rw [hw' he'.le,← Real.norm_eq_abs]
      exact (hA w ⟨hw,not_lt.mpr he'.le⟩).trans (le_abs_self _)
    · filter_upwards [self_mem_nhdsWithin,hn] with z hz h
      filter_upwards [hg] with t ht
      let w := circleMap 0 1 t
      have hw : w ∈ X := sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)
      intro hzw
      obtain ⟨hw₁,hw₂⟩ := hnear z w h hzw
      rw [ht hw₁.le,he _ hw hw₁.le,← dist_eq_norm]
      exact hmod _ hz (hnear z z h (by simpa using hδ)).2 _ hw hw₂
  refine ⟨(hH'.contDiffWithinAt.add hbnd.1).congr_of_eventuallyEq_of_mem heq hx',?_⟩
  have hxd := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one x hx'
  have hhd := hH'.differentiableAt one_ne_zero
  rw [heq.fderivWithin_eq_of_mem hx', heq.self_of_nhdsWithin hx']
  unfold V
  rw [fderivWithin_add hxd hhd.differentiableWithinAt
    (hbnd.1.differentiableWithinAt one_ne_zero), hhd.fderivWithin hxd]
  change fderiv ℝ H x x + fderivWithin ℝ P X x x = _
  rw [(hH x hx' hxr).2 hx, zero_add]
  exact hbnd.2

/-- **峰极限的单侧径向边值**　若 $`v` 是弱解列 $`s_n` 在边界峰 $`y_n\to p`
处的去点极限，转置弱式系数为 $`|K(p)|,h(p)`，则对每个 $`x\in Y\setminus\{-p\}`
有 $`\frac{d}{dr}\big|_{r=1^-}v(rx)=2(h(p)e^{v(x)/2}-1)`。 -/
theorem PeakLimit.normal (hl : PeakLimit s y p K h v) {x : ℂ} (hx : x ∈ Y) (hne : x ≠ -p) :
    HasDerivWithinAt (fun r : ℝ ↦ v (r • x)) (2 * (h p * exp (v x / 2) - 1)) (Iic 1) 1 := by
  obtain ⟨hc,hd⟩ := hl.boundary hx hne
  have hmap : MapsTo (fun r : ℝ ↦ r • x) (Icc 0 1) X := by
    intro r hr
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg hr.1,mem_sphere_zero_iff_norm.mp hx,mul_one]
    exact hr.2
  have hh := (hc.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt_of_eq 1 ((hasDerivAt_id' (1 : ℝ)).smul_const x).hasDerivWithinAt
      hmap (one_smul ℝ _).symm
  rw [one_smul,hd] at hh
  exact hh.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one)

end GeometricAnalysis.NegativeLiouville
end
