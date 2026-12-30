module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLimit
public import TauCeti.Analysis.PDE.Regularity.PlanarPoisson
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 去点峰极限的内部正则性
-/

public noncomputable section
open Metric Filter MeasureTheory Real Set InnerProductSpace TopologicalSpace
open scoped Topology ContDiff Distributions Laplacian Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **峰极限在开盘内光滑且满足经典方程**　设 $`v` 为弱解列 $`s_n` 在
$`y_n\to p` 的边界峰处取共形拉回后的去点极限，满足峰极限的转置弱式，
系数为 $`|K(p)|,h(p)`。则 $`v\in C^\infty(D)` 且
$`\Delta v(z)=2|K(p)|e^{v(z)}` 对所有 $`z\in D=B_1(0)` 成立。 -/
theorem PeakLimit.interior_smooth (hl : PeakLimit s y p K h v) :
    ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ v z ∧ Δ v z = 2 * |K p| * exp (v z) := by
  let D : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let F : ℂ × ℝ → ℝ := fun t ↦ 2 * |K p| * exp t.2
  have hF : ContDiffOn ℝ ∞ F (D ×ˢ univ) := by unfold F; fun_prop
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hl.peak.2.1 (.of_forall hl.peak.1)
  have hneg : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg p).trans (mem_sphere_zero_iff_norm.mp hp))
  have hn {x : ℂ} (hx : x ∈ Y) : x ∉ D :=
    fun h ↦ (mem_sphere_zero_iff_norm.mp hx).not_lt (mem_ball_zero_iff.mp h)
  have hv : ContinuousOn v D := hl.reg.mono fun x hx ↦
    ⟨ball_subset_closedBall hx, fun he ↦ hn hneg ((mem_singleton_iff.mp he) ▸ hx)⟩
  have h : ∀ φ : 𝓓(D, ℝ), ∫ x, Δ (φ : Scalar) x * v x = ∫ x, φ x * F (x, v x) := by
    intro φ
    have ht {x : ℂ} (hx : x ∉ D) : x ∉ tsupport (φ : Scalar) :=
      fun he ↦ hx (φ.tsupport_subset he)
    have hw := hl.weak φ (fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt) (ht (hn hneg))
    have hν : (∫ x, v x * inner ℝ (∇ (φ : Scalar) x) x ∂ds) = 0 := by
      refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [TauCeti.gradient_of_notMem_tsupport (ht (hn hx)), inner_zero_left, mul_zero]
    have hb : (∫ x, (h p * exp (v x / 2) - 1) * φ x ∂ds) = 0 := by
      refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [image_eq_zero_of_notMem_tsupport (ht (hn hx)), mul_zero]
    rw [hν, hb, area, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := Δ (φ : Scalar))
          (fun he ↦ ht hx (TauCeti.tsupport_laplacian_subset _ he)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (ht hx), mul_zero])] at hw
    calc
      _ = ∫ x, v x * Δ (φ : Scalar) x := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = 2 * ∫ x, |K p| * exp (v x) * φ x := by linarith
      _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp [F]
        ring
  have hsm : ContDiffOn ℝ ∞ v D := by
    simpa using TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp
      (k := ⊤) hF hv h
  have heq := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp
    (hF.of_le (by simp)) hv h
  exact fun z hz ↦ ⟨hsm.contDiffAt (D.isOpen.mem_nhds hz), heq hz⟩

/-- **峰极限在开盘内满足二阶经典方程**　若 $`v` 是弱解列 $`s_n` 在
$`y_n\to p` 处的边界峰极限，转置弱式的系数为 $`|K(p)|,h(p)`，则对所有
$`z\in D=B_1(0)`，$`v` 在 $`z` 附近为 $`C^2` 且
$`\Delta v(z)=2|K(p)|e^{v(z)}`。 -/
theorem PeakLimit.interior (hl : PeakLimit s y p K h v) :
    ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 2 v z ∧ Δ v z = 2 * |K p| * exp (v z) := by
  intro z hz
  obtain ⟨hsm,heq⟩ := hl.interior_smooth z hz
  exact ⟨hsm.of_le (by simp), heq⟩

end GeometricAnalysis.NegativeLiouville
end
