module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Original

set_option doc.verso true

/-!
# 常数据轨道的紧参数管与正参数不动点
-/

public noncomputable section
open Metric Real Set InnerProductSpace Filter
open scoped Topology ContDiff Laplacian Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c ρ : ℝ} {K G H : Scalar}

/-- **内圆参数的范围**　若 $`0<\rho<1` 且 $`z\in X`，则 $`|\rho z|<1`。 -/
theorem tubeOrbit_param (hρ : ρ ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : z ∈ X) :
    ‖ρ • z‖ < 1 := by
  rw [norm_smul,Real.norm_of_nonneg hρ.1.le]
  exact (mul_le_of_le_one_right hρ.1.le (mem_closedBall_zero_iff.mp hz)).trans_lt hρ.2

/-- **闭参数盘上的连续轨道族**　设 $`c<a<2c`、$`0<\rho<1`。取连续映射
$`X\to C(X),\ z\mapsto U_{\rho z}`。 -/
@[expose] def tubeOrbitMap (hca : c < a) (hac : a < 2*c) (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    C(DiskPoint,DiskFunction) :=
  (⟨fun p ↦ orbitProfile c a (ρ • (p.1:ℂ)) p.2,by
    obtain ⟨hc,ht,hk,_⟩ := initial_parameters hca hac
    have hp (p : DiskPoint × DiskPoint) : ‖ρ • (p.1:ℂ)‖ < 1 :=
      tubeOrbit_param hρ p.1.property
    have hd (p : DiskPoint × DiskPoint) :
        1 - star (ρ • (p.1:ℂ)) * (p.2:ℂ) ≠ 0 := mob_den (hp p) p.2.property
    have hm : Continuous (fun p : DiskPoint × DiskPoint ↦ mob (ρ • (p.1:ℂ)) p.2) := by
      unfold mob
      exact Continuous.div (by fun_prop) (by fun_prop) hd
    have hj : Continuous (fun p : DiskPoint × DiskPoint ↦ jac (ρ • (p.1:ℂ)) p.2) := by
      unfold jac
      exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦
        pow_ne_zero _ (norm_ne_zero_iff.mpr (hd p))
    have hq : Continuous (baseFactor (2*a*c-a^2) c) :=
      continuous_iff_continuousAt.mpr fun z ↦ (baseFactor_jet _ _ z).1.continuousAt
    exact (continuous_const.mul ((hq.comp hm).log fun p ↦ by
      obtain ⟨h₁,h₂⟩ := baseFactor_pos ht.le hc hk (mob_X (hp p) p.2.property)
      exact (h₁.trans_le h₂).ne')).add (continuous_const.mul
        (hj.log fun p ↦ (jac_pos (hp p) p.2.property).ne'))⟩ :
      C(DiskPoint × DiskPoint,ℝ)).curry

/-- **轨道管的中心函数**　若 $`c<a<2c`、$`0<\rho<1`，令
$`U_\rho(z)=U_{\rho z}` 对 $`z\in X` 成立，盘外取圆心值。其余系数取零函数。 -/
@[expose] def tubeOrbit (c a ρ : ℝ) (z : ℂ) : DiskFunction :=
  if h : c < a ∧ a < 2*c ∧ ρ ∈ Ioo (0:ℝ) 1 then tubeOrbitMap h.1 h.2.1 h.2.2 (diskValue z)
  else 0

/-- **中心函数的连续性**　设 $`c<a<2c`、$`0<\rho<1`，则
$`z\mapsto U_\rho(z)` 在闭盘上关于一致范数连续。 -/
theorem continuousOn_tubeOrbit (hca : c < a) (hac : a < 2*c) (hρ : ρ ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (tubeOrbit c a ρ) X := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (tubeOrbitMap hca hac hρ).continuous.congr ?_
  intro z
  change tubeOrbitMap hca hac hρ z = tubeOrbit c a ρ z
  rw [tubeOrbit,dite_eq_left (show c < a ∧ a < 2*c ∧ ρ ∈ Ioo (0:ℝ) 1 from ⟨hca,hac,hρ⟩),
    show diskValue z = z from Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp z.property))]

/-- **中心函数的逐点表达**　若 $`c<a<2c`、$`0<\rho<1` 且 $`z\in X`，
则对一切 $`y\in X`，$`U_\rho(z)(y)=U_{\rho z}(y)`。 -/
theorem tubeOrbit_eq (hca : c < a) (hac : a < 2*c) (hρ : ρ ∈ Ioo (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ X) :
    EqOn (diskExtension (tubeOrbit c a ρ z)) (orbitProfile c a (ρ • z)) X := by
  intro y hy
  rw [tubeOrbit,dite_eq_left (show c < a ∧ a < 2*c ∧ ρ ∈ Ioo (0:ℝ) 1 from ⟨hca,hac,hρ⟩)]
  change orbitProfile c a (ρ • (diskValue z:ℂ)) (diskValue y) = _
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hz),diskValue_eq (mem_closedBall_zero_iff.mp hy)]

/-- **中心函数的四点重建**　若 $`c<a<2c`、$`0<\rho<1` 且 $`z\in X`，
则由 $`P(U_\rho(z))` 重建的常数据解等于 $`U_\rho(z)`。 -/
theorem tubeOrbit_reconstruct (hca : c < a) (hac : a < 2*c) (hρ : ρ ∈ Ioo (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ X) :
    sliceFamily hca hac (orbitSlice (tubeOrbit c a ρ z)) = tubeOrbit c a ρ z := by
  have h₀ : Test (fun _ ↦ 0) := fun _ _ ↦ contDiffAt_const
  have hu := (initial_fixed_iff hca hac h₀ h₀ h₀ _).mpr
    ⟨ρ • z,tubeOrbit_param hρ hz,tubeOrbit_eq hca hac hρ hz⟩
  obtain ⟨hk,hb⟩ := diskPath_eqOn (restrictTest_on h₀) (restrictTest_on h₀)
    (restrictTest_on h₀) c a 0
  obtain ⟨hk',hb',_⟩ := path_endpoints c a (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  rw [hk'] at hk
  rw [hb'] at hb
  exact sliceFamily_reconstruct hca hac hk (hb.mono sphere_subset_closedBall) hu

/-- **径向边界值的精确增长**　若 $`c<a<2c`、$`0<\rho<1` 且 $`z\in Y`，
则 $`e^{U_\rho(z)(z)/2}=(1+\rho)/((1-\rho)(a-c))`。 -/
theorem tubeOrbit_boundary (hca : c < a) (hac : a < 2*c) (hρ : ρ ∈ Ioo (0:ℝ) 1)
    {z : ℂ} (hz : z ∈ Y) :
    exp (diskExtension (tubeOrbit c a ρ z) z / 2) = (1+ρ)/(1-ρ)/(a-c) := by
  have hx := sphere_subset_closedBall hz
  obtain ⟨s,_,_,hu,hb,_⟩ := initial_solution hca hac (tubeOrbit_param hρ hx)
  have hn := mem_sphere_zero_iff_norm.mp hz
  have h₁ : star (ρ • z) * z = (ρ:ℂ) := by
    rw [star_smul,star_trivial,smul_mul_assoc,Complex.star_def,Complex.conj_mul',hn,
      Complex.ofReal_one,one_pow,Complex.real_smul,mul_one]
  have h₂ : ‖1 - (ρ:ℂ)‖ = 1 - ρ := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hρ.2.le)]
  rw [tubeOrbit_eq hca hac hρ hx hx,← hu,hb z hz,jac,h₁,h₂,norm_smul,
    Real.norm_of_nonneg hρ.1.le,hn,mul_one]
  have hne := (sub_pos.mpr hρ.2).ne'
  congr 1
  field_simp
  ring

/-- **紧集的四点坐标避开外圈**　若 $`c<a<2c,\,0<r_0<1` 且
$`A\subset C(X)` 紧，存在 $`r_0<\rho<1` 使得任意
$`v\in A, z\in X` 满足 $`P(v)=P(U_\rho(z))` 时均有 $`|z|<1`。 -/
theorem exists_tubeOrbit_interior (hca : c < a) (hac : a < 2*c)
    {A : Set DiskFunction} (hc : IsCompact A) (r₀ : ℝ) (hr : r₀ ∈ Ioo (0:ℝ) 1) :
    ∃ ρ ∈ Ioo r₀ 1, ∀ v ∈ A, ∀ z ∈ X,
      orbitSlice v = orbitSlice (tubeOrbit c a ρ z) → ‖z‖ < 1 := by
  have hR := (sliceFamily hca hac).continuous.comp orbitSlice_continuous
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hR.continuousOn
  have hd : 0 < exp (M/2) * (a-c) := mul_pos (exp_pos _) (sub_pos.mpr hca)
  obtain ⟨ρ,h₀,h₁⟩ := exists_between (max_lt hr.2
    (sub_lt_self (1:ℝ) (one_div_pos.mpr hd)))
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₀
  have hρ : ρ ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans h₂,h₁⟩
  refine ⟨ρ,⟨h₂,h₁⟩,?_⟩
  intro v hv z hz he
  by_contra! hn
  have hy : z ∈ Y := mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hz) hn)
  have hm : ‖sliceFamily hca hac (orbitSlice v)‖ ≤ M := hM v hv
  rw [he,tubeOrbit_reconstruct hca hac hρ hz] at hm
  have hu : diskExtension (tubeOrbit c a ρ z) z ≤ M :=
    (le_abs_self _).trans (((tubeOrbit c a ρ z).norm_coe_le_norm (diskValue z)).trans hm)
  have hb := exp_le_exp.mpr (div_le_div_of_nonneg_right hu zero_le_two)
  rw [tubeOrbit_boundary hca hac hρ hy,div_le_iff₀ (sub_pos.mpr hca),
    div_le_iff₀ (sub_pos.mpr h₁)] at hb
  have h₄ := (lt_div_iff₀ hd).mp
    (show 1 - ρ < 1 / (exp (M/2) * (a-c)) by linarith only [h₃])
  linarith only [h₄,hb,hρ.1]

/-- **正参数不动点的紧集轨道管**　设 $`c<a<2c`，$`K,G,H` 在闭盘每点附近为
$`C^1`，$`A\subset C(X)` 紧且 $`0<r_0<1`。存在 $`r_0<\rho<1` 与
$`C>0`，使得对每个 $`0<t\le1` 和每个满足 $`T_t(v)=v` 的 $`v\in A`，
若 $`z\in X` 且 $`P(v)=P(U_\rho(z))`，则
$`|z|<1` 且 $`\|v-U_\rho(z)\|_\infty\le Ct`。 -/
theorem exists_orbit_tube (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H) {A : Set DiskFunction} (hc : IsCompact A)
    (r₀ : ℝ) (hr : r₀ ∈ Ioo (0:ℝ) 1) :
    ∃ ρ ∈ Ioo r₀ 1, ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ v ∈ A, generalOperator c a hK hG hH t v = v →
      ∀ z ∈ X, orbitSlice v = orbitSlice (tubeOrbit c a ρ z) →
        ‖z‖ < 1 ∧ ‖v - tubeOrbit c a ρ z‖ ≤ C*t := by
  obtain ⟨ρ,hρ,hx⟩ := exists_tubeOrbit_interior hca hac hc r₀ hr
  have hρ' : ρ ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans hρ.1,hρ.2⟩
  obtain ⟨C,hC,h⟩ := compact_perturbation_bound hca hac hK hG hH hc
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp h
  have hR := (sliceFamily hca hac).continuous.comp orbitSlice_continuous
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (continuous_id.sub hR).continuousOn
  refine ⟨ρ,hρ,max C (M/δ),hC.trans_le (le_max_left _ _),?_⟩
  intro t ht v hv hf z hz he
  refine ⟨hx v hv z hz he,?_⟩
  rw [← tubeOrbit_reconstruct hca hac hρ' hz,← he]
  rcases lt_or_ge t δ with hlt | hge
  · have hmem : t ∈ ball (0:ℝ) δ := by
      rw [mem_ball_zero_iff,Real.norm_of_nonneg ht.1.le]
      exact hlt
    have hv' := hsmall hmem v hv
    rw [hf,sub_self,norm_zero,add_zero,abs_of_pos ht.1] at hv'
    exact hv'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le)
  have hmax : M ≤ max C (M/δ) * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  exact (hM v hv).trans (hmax.trans (mul_le_mul_of_nonneg_left hge
    (hC.le.trans (le_max_left _ _))))

end GeometricAnalysis.NegativeLiouville
end

