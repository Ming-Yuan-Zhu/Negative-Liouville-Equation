module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathGlue
public import TauCeti.Analysis.Calculus.TangentCone.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 光滑系数路径与弱解列的系数收敛
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {A : Set ℂ} {t : ℕ → ℝ} {s : ℝ} {F : ℝ → Scalar}

/-- **紧集上参数路径的一致收敛**　设 $`A\subset\mathbb C` 紧，
$`f:[0,1]\times A\to E` 连续，$`E` 为一致空间。若 $`t_n\in[0,1]` 且
$`t_n\to s\in[0,1]`，则 $`f(t_n,\cdot)` 于 $`A` 上一致收敛到 $`f(s,\cdot)`。 -/
theorem path_uniform {E : Type*} [UniformSpace E] {f : ℝ → ℂ → E}
    (hA : IsCompact A) (hf : ContinuousOn ↿f (Icc 0 1 ×ˢ A))
    (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hlim : Tendsto t atTop (𝓝 s)) :
    TendstoUniformlyOn (fun n ↦ f (t n)) (f s) atTop A :=
  TendstoUniformlyOn.seq_tendstoUniformlyOn
    (((isCompact_Icc.prod hA).uniformContinuousOn_of_continuous hf).tendstoUniformlyOn hs) t
    (tendsto_nhdsWithin_iff.mpr ⟨hlim,.of_forall ht⟩)

/-- **光滑参数族的空间微分连续**　设 $`A\subset\mathbb C`，函数 $`F` 在
$`[0,1]\times A` 每点为 $`C^1`。则空间微分 $`(s,x)\mapsto D_xF(s,x)`
在该集合上连续。 -/
theorem path_fderiv_continuous
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ A, ContDiffAt ℝ 1 ↿F p) :
    ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (F p.1) p.2) (Icc 0 1 ×ˢ A) := by
  intro p hp
  have hc : ContDiffAt ℝ 1 (Function.uncurry fun q : ℝ × ℂ ↦ F q.1) (p,p.2) :=
    (hf p hp).comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv (m := 0) hc contDiffAt_snd (by norm_num)).continuousAt.continuousWithinAt

/-- **光滑族的切片正则性**　若 $`F` 在 $`(s,z)\in\mathbb R\times\mathbb C`
处为 $`C^m`，则 $`F_s` 在 $`z` 处为 $`C^m`。 -/
theorem smooth_slice {z : ℂ} {m : ℕ∞ω} (hf : ContDiffAt ℝ m ↿F (s,z)) :
    ContDiffAt ℝ m (F s) z :=
  hf.comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- **曲率路径的闭盘一阶一致收敛**　若 $`F` 在 $`[0,1]\times X` 每点为
$`C^1` 且 $`[0,1]\ni t_n\to s\in[0,1]`，则 $`D_XF_{t_n}` 在闭盘上一致收敛到
$`D_XF_s`。 -/
theorem path_fderiv_convergence
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ X, ContDiffAt ℝ 1 ↿F p)
    (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hlim : Tendsto t atTop (𝓝 s)) :
    TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (F (t n)) X) (fderivWithin ℝ (F s) X) atTop X := by
  apply path_uniform (f := fun u ↦ fderivWithin ℝ (F u) X) (isCompact_closedBall _ _) _ ht hs hlim
  refine (path_fderiv_continuous hf).congr ?_
  intro p hp
  exact ((smooth_slice (hf p hp)).differentiableAt one_ne_zero).fderivWithin
    (TauCeti.uniqueDiffOn_closedBall 0 zero_lt_one _ hp.2)

/-- **边界路径的切向导数收敛**　若 $`F` 在 $`[0,1]\times Y` 每点为
$`C^1` 且 $`[0,1]\ni t_n\to s\in[0,1]`，则
$`(F_{t_n}\circ\gamma)'` 在 $`\mathbb R` 上一致收敛到 $`(F_s\circ\gamma)'`，
其中 $`\gamma(\theta)=e^{i\theta}`。 -/
theorem path_trace_convergence
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Y, ContDiffAt ℝ 1 ↿F p)
    (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hlim : Tendsto t atTop (𝓝 s)) :
    TendstoUniformly (fun n ↦ deriv (F (t n) ∘ circleMap 0 1))
      (deriv (F s ∘ circleMap 0 1)) atTop := by
  let T (u : ℝ) (x : ℂ) := fderiv ℝ (F u) x (x * Complex.I)
  have hT : ContinuousOn ↿T (Icc 0 1 ×ˢ Y) :=
    (path_fderiv_continuous hf).clm_apply (continuousOn_snd.mul continuousOn_const)
  have he (u : ℝ) (hu : u ∈ Icc 0 1) (θ : ℝ) :
      deriv (F u ∘ circleMap 0 1) θ = T u (circleMap 0 1 θ) :=
    (HasFDerivAt.comp_hasDerivAt θ ((smooth_slice (hf (u,circleMap 0 1 θ)
      ⟨hu,circleMap_mem_sphere _ zero_le_one _⟩)).differentiableAt one_ne_zero).hasFDerivAt
      (hasDerivAt_circleMap 0 1 θ)).deriv
  have h := path_uniform (isCompact_sphere _ _) hT ht hs hlim
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn θ
  rw [he _ hs,he _ (ht n)]
  exact hn _ (circleMap_mem_sphere _ zero_le_one _)

/-- **光滑数据路径诱导系数收敛**　设 $`F_s,B_s` 分别在 $`[0,1]\times X`
和 $`[0,1]\times Y` 每点联合 $`C^1`，$`[0,1]\ni t_n\to s\in[0,1]`。
若 $`F_s<0` 于闭盘，$`B_s>0` 于圆周，且圆盘弱解列满足
$`K_n=F_{t_n},\ h_n|_Y=B_{t_n}|_Y`，则 $`K_n\to F_s,\ h_n\to B_s`
分别在闭盘和圆周上 $`C^1` 收敛。 -/
theorem converges_of_joint {B : ℝ → Scalar} {u : ℕ → Solution}
    (hf : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ X, ContDiffAt ℝ 1 ↿F p)
    (hb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Y, ContDiffAt ℝ 1 ↿B p)
    (ht : ∀ n, t n ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hlim : Tendsto t atTop (𝓝 s))
    (hk : ∀ x ∈ X, F s x < 0) (hh : ∀ x ∈ Y, 0 < B s x)
    (heK : ∀ n, (u n).K = F (t n)) (heh : ∀ n, EqOn (u n).h (B (t n)) Y) :
    Converges u (F s) (B s) := by
  have hb' : ContDiffOn ℝ 1 (B s) Y :=
    fun x hx ↦ (smooth_slice (hb (s,x) ⟨hs,hx⟩)).contDiffWithinAt
  refine ⟨fun x hx ↦ (smooth_slice (hf (s,x) ⟨hs,hx⟩)).contDiffWithinAt,
    hb'.comp_contDiff (contDiff_circleMap _ _)
      (circleMap_mem_sphere _ zero_le_one),hk,hh,?_,?_,?_,?_⟩
  · simp_rw [heK]
    exact path_uniform (isCompact_closedBall _ _)
      (fun p hp ↦ (hf p hp).continuousAt.continuousWithinAt) ht hs hlim
  · simp_rw [heK]
    exact path_fderiv_convergence hf ht hs hlim
  · exact (path_uniform (f := B) (isCompact_sphere _ _)
      (fun p hp ↦ (hb p hp).continuousAt.continuousWithinAt) ht hs hlim).congr
        (.of_forall fun n ↦ (heh n).symm)
  · have he (n : ℕ) : (u n).h ∘ circleMap 0 1 = B (t n) ∘ circleMap 0 1 :=
      funext fun θ ↦ heh n (circleMap_mem_sphere _ zero_le_one θ)
    simp_rw [he]
    exact path_trace_convergence hb ht hs hlim

end GeometricAnalysis.NegativeLiouville
end

