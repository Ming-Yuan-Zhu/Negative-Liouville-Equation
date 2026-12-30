module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Removable
public import «几何分析».Elliptic.Boundary.NegativeLiouville.NeckCoreMass
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathPhi
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars

set_option doc.verso true

/-!
# 一般负曲率的超临界峰极限质量比
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian
variable {F : ℂ → ℂ} {q : ℂ} {κ b c : ℝ} {v : Scalar}

/-- **发展映射的势**　对 $`F:\mathbb C\to\mathbb C`，在 $`|F(z)|<1` 时取 $`-\log(1-|F(z)|^2)`。 -/
@[expose] def kwPotential (F : ℂ → ℂ) (z : ℂ) := -log (1-‖F z‖^2)

/-- **负曲率势的拉普拉斯**　若 $`F` 在 $`z` 附近全纯，$`|F(z)|<1`，
则 $`W=-\log(1-|F|^2)` 在 $`z` 附近为 $`C^2`，并且
$`\Delta W(z)=4|F'(z)|^2/(1-|F(z)|^2)^2`。 -/
theorem kw_potential_laplacian {z : ℂ} (ha : AnalyticAt ℂ F z) (hb : ‖F z‖ < 1) :
    ContDiffAt ℝ 2 (kwPotential F) z ∧
    Δ (kwPotential F) z = 4 * ‖deriv F z‖^2 / (1-‖F z‖^2)^2 := by
  let P := fun s : ℝ ↦ -log (1-s)
  have hd {s : ℝ} (hs : s < 1) : HasDerivAt P (1/(1-s)) s := by
    convert! (((hasDerivAt_id' s).const_sub 1).log (sub_pos.mpr hs).ne').neg using 1
    ring
  have hs : ‖F z‖^2 < 1 := by nlinarith [norm_nonneg (F z)]
  have h₁ := hd hs
  have he : deriv P =ᶠ[𝓝 (‖F z‖^2)] fun s ↦ 1/(1-s) := by
    filter_upwards [gt_mem_nhds hs] with a h using (hd h).deriv
  have h₂ : HasDerivAt (deriv P) (1/(1-‖F z‖^2)^2) (‖F z‖^2) := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    convert! (hasDerivAt_const (‖F z‖^2) (1:ℝ)).fun_div
      ((hasDerivAt_id' (‖F z‖^2)).const_sub 1) (sub_pos.mpr hs).ne' using 1
    ring
  have h : ContDiffAt ℝ 2 P (‖F z‖^2) :=
    (contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr hs).ne' |>.neg
  let f := fun w : ℂ ↦ P (‖w‖^2)
  have hf : ContDiffAt ℝ 2 f (F z) :=
    ContDiffAt.comp (f := fun w : ℂ ↦ ‖w‖^2) (F z) h (contDiff_norm_sq ℝ).contDiffAt
  have hc : ContDiffAt ℂ 2 F z := ha.contDiffAt
  refine ⟨hf.comp z (hc.restrict_scalars ℝ),?_⟩
  change Δ (f ∘ F) z = _
  rw [TauCeti.laplacian_comp_eq_norm_deriv_sq_smul hf hc,smul_eq_mul]
  unfold f
  rw [h.laplacian_comp_norm_sq,h₁.deriv,h₂.deriv,Complex.finrank_real_complex]
  push_cast
  have hpos := sub_pos.mpr hs
  field_simp
  ring

/-- **展开映射势的法向导数**　设 $`F` 是系数为 $`\kappa,b`、边界模为
$`c` 的去点展开。对每个 $`z\in Y\setminus\{q\}`，有
$`\partial_\nu(-\log(1-|F|^2))(z)=\sqrt{\kappa}\,c\,e^{v(z)/2}`。 -/
theorem Developing.kw_normal (d : Developing q κ b c v F) {z : ℂ}
    (hz : z ∈ Y) (hn : z ≠ q) :
    fderiv ℝ (kwPotential F) z z = √κ * c * exp (v z / 2) := by
  obtain ⟨t,ht,he⟩ := developing_normal d.boundary d.radius d.small d.analytic
    d.disk d.circle z hz hn
  have ha := (d.analytic z (sphere_subset_closedBall hz) hn).differentiableAt
  have hc := d.radius
  have hk := d.pos
  have hd : 0 < 1-c^2 := by nlinarith [d.small]
  have hf : fderiv ℝ F z z = t • F z := by
    change _ = (t : ℂ) * F z
    rw [ha.fderiv_restrictScalars_eq_smul_deriv ℝ,smul_eq_mul,mul_comm z,he]
  have hnorm : ‖deriv F z‖ = t*c := by
    have h₁ := congrArg norm he
    rwa [norm_mul,mem_sphere_zero_iff_norm.mp hz,mul_one,norm_mul,d.circle z hz hn,
      Complex.norm_real,Real.norm_of_nonneg ht] at h₁
  have hs : √κ * exp (v z/2) = 2 * (t*c)/(1-c^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt hk.le,sq (exp _),← exp_add,add_halves,
      d.metric z (sphere_subset_closedBall hz) hn,hnorm,d.circle z hz hn,div_pow,mul_pow 2]
    norm_num
  have hu : 1-‖F z‖^2 ≠ 0 := by rw [d.circle z hz hn]; exact hd.ne'
  have h := ((((ha.restrictScalars ℝ).hasFDerivAt.norm_sq.const_sub 1).log hu).neg)
  unfold kwPotential
  erw [h.fderiv]
  change -((1-‖F z‖^2)⁻¹ * -((2:ℕ) • inner ℝ (F z) (fderiv ℝ F z z))) = _
  rw [hf,real_inner_smul_right,real_inner_self_eq_norm_sq,nsmul_eq_mul,Nat.cast_ofNat,
    d.circle z hz hn,mul_right_comm,hs]
  ring

/-- **有限边长超临界展开的面积边长比**　设去点圆盘上的度量 $`e^v|dz|^2`
具有系数 $`\kappa,b`、边界模 $`c` 的展开 $`F` 且 $`e^{v/2}\in L^1(Y)`，则
$`(b+\sqrt{b^2-\kappa})\int_D e^v\,dA=\int_Y e^{v/2}\,ds`。 -/
theorem Developing.kw_area_ratio (d : Developing q κ b c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds) :
    (b+√(b^2-κ))*(∫ x, exp (v x) ∂area) = ∫ x, exp (v x / 2) ∂ds := by
  obtain ⟨G,hG,hb,_,he⟩ := d.extend hl
  let W := kwPotential G
  have hW : ∀ x ∈ X, ContDiffAt ℝ 2 W x :=
    fun x hx ↦ (kw_potential_laplacian (hG x hx) (hb x hx)).1
  have hw := flux_general (∇ W) (fun x hx ↦ (hW x hx).gradient_right (by decide))
  have hy : (∫ x, inner ℝ (∇ W x) x ∂ds) = √κ*c*(∫ x, exp (v x / 2) ∂ds) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem,ds_ae_ne q] with z hz hn
    have hw' : W =ᶠ[𝓝 z] kwPotential F := by
      filter_upwards [he z (sphere_subset_closedBall hz) hn] with x hx
      simp only [W,kwPotential,hx]
    rw [inner_gradient_left,hw'.fderiv_eq]
    exact d.kw_normal hz hn
  have hx : (∫ x, (fderiv ℝ (∇ W) x 1).re +
      (fderiv ℝ (∇ W) x Complex.I).im ∂area) = κ*(∫ x, exp (v x) ∂area) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [area_mem,ae_restrict_of_ae (volume.ae_ne q)] with z hz hn
    have hδ : (fderiv ℝ (∇ W) z 1).re + (fderiv ℝ (∇ W) z Complex.I).im = Δ W z := by
      rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
        LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
      simp [Fin.sum_univ_two,Complex.inner]
    rw [hδ,(kw_potential_laplacian (hG z hz) (hb z hz)).2,
      (he z hz hn).deriv_eq,(he z hz hn).eq_of_nhds,d.metric z hz hn]
  rw [hy,hx] at hw
  have hk := d.pos
  have hc := d.radius
  have hs : √(b^2-κ) = √κ*(1-c^2)/(2*c) := by
    have h₀ : 0 < 1-c^2 := by nlinarith [d.small]
    have h₁ : b^2-κ = (√κ*(1-c^2)/(2*c))^2 := by
      rw [d.curvature,div_pow,div_pow,mul_pow,mul_pow (√κ),sq_sqrt hk.le]
      field_simp
      ring
    rw [h₁,sqrt_sq (by positivity)]
  have h₁ : √κ*c*(b+√(b^2-κ)) = κ := by
    rw [hs,d.curvature]
    field_simp
    nlinarith [sq_sqrt hk.le]
  apply (mul_right_inj' (show √κ*c ≠ 0 by positivity)).mp
  rw [← mul_assoc,h₁,hw]

end GeometricAnalysis.NegativeLiouville
end
