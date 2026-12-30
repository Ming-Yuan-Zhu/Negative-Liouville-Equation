module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularNormal
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedSolution

import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay

set_option doc.verso true

/-!
# 标量曲率方程与紧算子不动点的双向对应
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann
open scoped Laplacian

variable {k b w : DiskFunction} {K H h : Scalar}

/-- **齐次转置 Neumann 方程的唯一性**　若 $`U` 在闭盘连续，且对每个
$`\varphi\in C^2(\mathbb C,\mathbb R)` 满足 $`\partial_\nu\varphi=0` 于圆周者都有
$`\int_D U\Delta\varphi=0`，则 $`U` 在闭盘为常数。 -/
theorem disk_transpose_const {U : Scalar} (hc : ContinuousOn U X)
    (hw : ∀ φ : Scalar, ContDiff ℝ 2 φ → (∀ x ∈ Y, fderiv ℝ φ x x = 0) →
      (∫ x, U x * Δ φ x ∂area) = 0) : ∃ c : ℝ, ∀ x ∈ X, U x = c := by
  have hh : HarmonicOnNhd (U ∘ foldDisk) univ := by
    intro x _
    exact reflect_harmonic (q := 0) (r := -1) hc (fun φ hφ _ ↦ hw φ hφ)
      x ((by norm_num : (-1 : ℝ) < 0).trans_le dist_nonneg)
  have hb : Bornology.IsBounded (range (U ∘ foldDisk)) := by
    apply ((isCompact_closedBall _ _).image_of_continuousOn hc).isBounded.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨foldDisk x,foldDisk_spec.2.1 x,rfl⟩
  obtain ⟨c,hc'⟩ := hh.exists_const_forall_eq_of_bounded hb
  exact ⟨c,fun x hx ↦ by simpa only [Function.comp_apply,(foldDisk_spec.2.2 x hx).1] using hc' x⟩

/-- **连续转置解的归一化积分表示**　设 $`d=(d_1,d_2)\in L^4(D)\times L^4(J)`
总源项为零，$`w` 在闭盘连续。若对每个 $`\varphi\in C^2(\mathbb C,\mathbb R)`
满足 $`\partial_\nu\varphi=0` 于圆周者都有
$`\int_D w\Delta\varphi+\int_D d_1\varphi+\int_J d_2(t)\varphi(e^{it})\,dt=0`，
则 $`w=Pw+T_C d`，其中 $`P` 为圆周平均。 -/
theorem disk_representation {d : Data} (hd : totalSource d = 0)
    (hw : ∀ φ : Scalar, ContDiff ℝ 2 φ → (∀ x ∈ Y, fderiv ℝ φ x x = 0) →
      (∫ x, diskExtension w x * Δ φ x ∂area) + (∫ x, d.1 x * φ x ∂area) +
        (∫ t, d.2 t * φ (circleMap 0 1 t) ∂arc) = 0) :
    w = constantDisk (boundaryMean w) + TC d := by
  let P := diskExtension (TC d)
  have hu : ContinuousOn P X := continuousOn_diskExtension _
  have he : TC d = constantDisk 0 + TC d := by simp
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ x ∈ X, (diskExtension w - P) x = c := by
    refine disk_transpose_const ((continuousOn_diskExtension w).sub hu) ?_
    intro φ hφ hn
    have hi : Integrable (fun x ↦ diskExtension (TC d) x * Δ φ x) area :=
      int_area (hu.mul hφ.continuous_laplacian.continuousOn)
    have hj : Integrable (fun x ↦ diskExtension w x * Δ φ x) area :=
      int_area ((continuousOn_diskExtension w).mul hφ.continuous_laplacian.continuousOn)
    obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hφ.continuous.continuousOn
    have hk : Integrable (fun x ↦ d.1 x * φ x) area :=
      ((Lp.memLp d.1).integrable (by norm_num)).mul_bdd hφ.continuous.aestronglyMeasurable
        (area_mem.mono fun x hx ↦ hA x hx)
    have htc := TC_test he hφ
    rw [(totalSource_zero_iff d).mp hd,mul_zero,integral_add hk hi] at htc
    simp only [hn _ (circleMap_mem_sphere (0:ℂ) zero_le_one _),mul_zero,sub_zero] at htc
    simp only [Pi.sub_apply,sub_mul]
    unfold P
    rw [integral_sub hj hi]
    linarith only [hw φ hφ hn,htc]
  have heq : w = constantDisk c + TC d := by
    ext x
    have he' := hc x x.property
    have hd' : diskValue x = x := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp x.property))
    change w (diskValue x) - TC d (diskValue x) = c at he'
    rw [hd'] at he'
    change w x = c * 1 + TC d x
    rw [mul_one]
    exact sub_eq_iff_eq_add.mp he'
  have hc' := congrArg boundaryMean heq
  rw [map_add,boundaryMean_constant,boundaryMean_TC,add_zero] at hc'
  rw [hc']
  exact heq

/-- **原弱解除去圆周均值后的 Neumann 表示**　设 $`s=(K,h,u)` 为原标量弱解，
$`k,b,w` 为闭盘连续函数，满足 $`k=K,\ w=u` 于闭盘及 $`b=h` 于圆周。
则 $`\mathcal T(k,b,w)=w`。 -/
theorem fixed_of_solution (s : Solution) (hk : EqOn (diskExtension k) s.K X)
    (hb : EqOn (diskExtension b) s.h Y) (hu : EqOn s.u (diskExtension w) X) :
    curvatureOperator k b w = w := by
  have ha : (∫ x, density (diskExtension k) (diskExtension w) x ∂area) = s.A X := by
    rw [Solution.A,Measure.restrict_eq_self_of_ae_mem area_mem]
    refine integral_congr_ae ?_
    filter_upwards [area_mem] with x hx
    rw [density,density,hk hx,hu hx]
  have hℓ : (∫ x, lineDensity (diskExtension b) (diskExtension w) x ∂ds) = s.B X := by
    rw [Solution.B,Measure.restrict_eq_self_of_ae_mem
      (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx)]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with x hx
    rw [lineDensity,lineDensity,hb hx,hu (sphere_subset_closedBall hx)]
  let d := curvatureSource k b w
  have hd : totalSource d = 0 := (curvatureSource_total_iff k b w).mpr (by rw [ha,hℓ,s.balance])
  refine (curvatureOperator_fixed_iff k b w).mpr ⟨hd,disk_representation hd ?_⟩
  intro φ hφ hn
  have h₁ : Test φ := fun _ _ ↦ hφ.contDiffAt.of_le (by decide)
  have h2 : (∫ x, diskExtension w x * Δ φ x ∂area) = ∫ x, s.u x * Δ φ x ∂area := by
    refine integral_congr_ae ?_
    filter_upwards [area_mem] with x hx
    rw [hu hx]
  obtain ⟨hf,hg⟩ := curvatureSource_apply k b w
  have h3 : (∫ x, d.1 x * φ x ∂area) = -2 * ∫ x, density s.K s.u x * φ x ∂area := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hf,area_mem] with x hx hy
    rw [show d.1 x = _ from hx,density,density,hk hy,hu hy,mul_assoc]
  have h4 : (∫ t, d.2 t * φ (circleMap 0 1 t) ∂arc) =
      2 * ∫ x, (lineDensity s.h s.u x - 1) * φ x ∂ds := by
    have hi := int_ds ((s.contB.sub (continuousOn_const (c := 1))).mul h₁.trace)
    rw [ds,integral_map (f := fun x ↦ (lineDensity s.h s.u x - 1) * φ x)
      (continuous_circleMap 0 1).aemeasurable hi.aestronglyMeasurable,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg] with t ht
    have hy : circleMap 0 1 t ∈ Y := circleMap_mem_sphere 0 zero_le_one _
    rw [show d.2 t = _ from ht,lineDensity,lineDensity,hb hy,hu (sphere_subset_closedBall hy),
      mul_assoc]
  have h5 : (∫ x, s.u x * fderiv ℝ φ x x ∂ds) = 0 := by
    refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
    simp only [hn _ hx,mul_zero,Pi.zero_apply]
  rw [h2,h3,h4]
  linarith only [h5,s.weak φ h₁,test_green s.reg hφ]

/-- **给定闭盘函数是不动点的充要条件**　设 $`K,H\in\mathrm{Test}`，$`h=H` 于圆周。
给定闭盘连续函数 $`k,b,w` 且 $`k=K` 于闭盘、$`b=h` 于圆周，则
$`\mathcal T(k,b,w)=w` 当且仅当存在 $`s\in\mathrm{Solution}` 使
$`s.K=K,\ s.h=h`，且 $`s.u=w` 于闭盘。 -/
theorem fixed_iff_solution (hK : Test K) (hH : Test H) (hh : EqOn h H Y)
    (hk : EqOn (diskExtension k) K X) (hb : EqOn (diskExtension b) h Y) :
    curvatureOperator k b w = w ↔
      ∃ s : Solution, s.K = K ∧ s.h = h ∧ EqOn s.u (diskExtension w) X := by
  refine ⟨solution_of_fixed hK hH hh hk hb,?_⟩
  rintro ⟨s,rfl,rfl,he⟩
  exact fixed_of_solution s hk hb he

/-- **连续函数的闭盘代表元**　若 $`f` 在闭盘连续，则有 $`w\in C(X,\mathbb R)`，
其圆盘延拓在闭盘上与 $`f` 一致。 -/
theorem disk_representative {f : Scalar} (hf : ContinuousOn f X) :
    ∃ w : DiskFunction, EqOn (diskExtension w) f X := by
  refine ⟨⟨X.domRestrict f,continuousOn_iff_continuous_domRestrict.mp hf⟩,?_⟩
  intro x hx
  change f (diskValue x) = f x
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hx)]

/-- **原弱解满足经典方程与点态边界条件**　设 $`s=(K,h,u)` 是圆盘原弱解，
$`K\in C^\infty(D)` 且 $`K\le0` 于开盘，在圆周 $`h=H` 且
$`H\in\mathrm{Test}`。则 $`u\in C^\infty(D)`，
$`-\Delta u=2K e^u` 于开盘，$`\partial_\nu u+2=2h e^{u/2}` 于圆周逐点成立。 -/
theorem Solution.classical (s : Solution) (hK : ContDiffOn ℝ ∞ s.K (ball 0 1))
    (hn : ∀ x ∈ ball 0 1, s.K x ≤ 0) (hH : Test H) (hh : EqOn s.h H Y) :
    (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * s.K x * exp (s.u x)) ∧
    (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * s.h x * exp (s.u x / 2)) := by
  obtain ⟨k,hk⟩ := disk_representative s.regK.continuousOn
  obtain ⟨b,hb⟩ := disk_representative hH.cont
  obtain ⟨w,hw⟩ := disk_representative s.reg.cont
  have he := fixed_of_solution s hk ((hb.mono sphere_subset_closedBall).trans hh.symm) hw.symm
  obtain ⟨hd,hu⟩ := (curvatureOperator_fixed_iff k b w).mp he
  let d := curvatureSource k b w
  obtain ⟨hf,hg⟩ := curvatureSource_apply k b w
  have ha : d.1 =ᵐ[area] fun x ↦ -2 * (|s.K x| * exp (diskExtension w x)) := by
    filter_upwards [hf,area_mem] with x hf' hx
    rw [show d.1 x = _ from hf',density,hk hx]
  have hc : d.2 =ᵐ[arc] fun t ↦ 2 * (H (circleMap 0 1 t) *
      exp (diskExtension w (circleMap 0 1 t) / 2) - 1) := by
    filter_upwards [hg] with t hg'
    have hy : circleMap 0 1 t ∈ Y := circleMap_mem_sphere 0 zero_le_one _
    rw [show d.2 t = _ from hg',lineDensity,hb (sphere_subset_closedBall hy)]
  refine ⟨fixed_interior hu ha hw.symm hK hn,fun x hx ↦ ?_⟩
  rw [hh hx]
  exact fixed_normal hd hu ha hc s.regK.continuousOn hH s.reg hw.symm x hx

/-- **不动点存在与原经典弱解存在的等价性**　设 $`K,H\in\mathrm{Test}`，
$`K\le0` 且在开盘光滑，$`h=H` 于圆周。设 $`k,b` 为闭盘连续函数，
$`k=K` 于闭盘、$`b=h` 于圆周。则 $`\mathcal T(k,b,\cdot)` 存在不动点当且仅当
存在 $`s=(K,h,u)\in\mathrm{Solution}` 且 $`u\in C^\infty(D)`，
$`-\Delta u=2K e^u` 于开盘、$`\partial_\nu u+2=2h e^{u/2}` 于圆周逐点成立。 -/
theorem exists_fixed_iff_classical (hK : Test K) (hsm : ContDiffOn ℝ ∞ K (ball 0 1))
    (hn : ∀ x ∈ ball 0 1, K x ≤ 0) (hH : Test H) (hh : EqOn h H Y)
    (hk : EqOn (diskExtension k) K X) (hb : EqOn (diskExtension b) h Y) :
    (∃ w, curvatureOperator k b w = w) ↔
      ∃ s : Solution, s.K = K ∧ s.h = h ∧
        (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * K x * exp (s.u x)) ∧
        (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * h x * exp (s.u x / 2)) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,rfl,rfl,_⟩ := solution_of_fixed hK hH hh hk hb hw
    exact ⟨s,rfl,rfl,s.classical hsm hn hH hh⟩
  · rintro ⟨s,rfl,rfl,_,_⟩
    obtain ⟨w,hw⟩ := disk_representative s.reg.cont
    exact ⟨w,fixed_of_solution s hk hb hw.symm⟩

end GeometricAnalysis.NegativeLiouville
end

