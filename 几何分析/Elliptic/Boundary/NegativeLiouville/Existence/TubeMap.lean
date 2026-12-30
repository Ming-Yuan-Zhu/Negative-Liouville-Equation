module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TubeCompact

set_option doc.verso true

/-!
# 乘积空间中的横向不动点映射

设 $`V` 为实赋范空间，$`E=V\times\mathbb C` 赋予最大值范数。记
$`R:\mathbb R\times E\to E`，$`p:\mathbb C\to\mathbb R\times E`，
$`B:\mathbb C\to\mathcal L(E)`，$`C\in\mathbb R`。
-/

public noncomputable section
open Set Metric
namespace GeometricAnalysis.NegativeLiouville

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **横向不动点映射**　对 $`t\in\mathbb R,z\in\mathbb C,y\in E` 记
$`N=y-(Ct)^{-1}B(z)(R(p(z)+t(1,Cy))-R(p(z)))`，
置 $`F(t,z,y)=(z+N_2,N)`。 -/
@[expose] def tubeMap (R : ℝ × (V × ℂ) → (V × ℂ)) (p : ℂ → ℝ × (V × ℂ))
    (B : ℂ → ((V × ℂ) →L[ℝ] (V × ℂ)))
    (C t : ℝ) (x : ℂ × (V × ℂ)) : ℂ × (V × ℂ) :=
  let z := x.1
  let y := x.2
  let N := y - (C*t)⁻¹ • B z (R (p z + t • ((1:ℝ), C • y)) - R (p z))
  (z + N.2,N)

variable {R : ℝ × (V × ℂ) → (V × ℂ)} {p : ℂ → ℝ × (V × ℂ)}
    {D B : ℂ → ((V × ℂ) →L[ℝ] (V × ℂ))} {C : ℝ}

/-- **正参数横向映射的连续性**　若 $`p,B` 在闭盘连续，$`R` 连续且 $`C>0`，
则 $`F` 在 $`0<t\le1,\ \|(z,y)\|\le1` 上联合连续。 -/
theorem tubeMap_continuous (hp : ContinuousOn p X) (hB : ContinuousOn B X)
    (hr : Continuous R) (hc : 0 < C) :
    ContinuousOn (Function.uncurry (tubeMap R p B C)) (Ioc 0 1 ×ˢ closedBall 0 1) := by
  rw [show closedBall (0:ℂ × (V × ℂ)) 1 = X ×ˢ closedBall (0:(V × ℂ)) 1 from
    (closedBall_prod_same (0:ℂ) (0:(V × ℂ)) 1).symm]
  let S := Ioc (0:ℝ) 1 ×ˢ X ×ˢ closedBall (0:(V × ℂ)) 1
  have h₁ : ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ p q.2.1) S :=
    hp.comp (by fun_prop) (fun _ h ↦ h.2.1)
  have h₂ : ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ B q.2.1) S :=
    hB.comp (by fun_prop) (fun _ h ↦ h.2.1)
  have h₃ : ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ (C*q.1)⁻¹) S :=
    (continuousOn_const.mul continuousOn_fst).inv₀ (fun q h ↦ (mul_pos hc h.1.1).ne')
  have h₄ : ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ p q.2.1 + q.1 • ((1:ℝ), C • q.2.2)) S :=
    h₁.add (by fun_prop)
  have h₅ : ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ q.2.2 - (C*q.1)⁻¹ • B q.2.1
      (R (p q.2.1 + q.1 • ((1:ℝ), C • q.2.2)) - R (p q.2.1))) S :=
    (show ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ q.2.2) S from by fun_prop).sub
      (h₃.smul (h₂.clm_apply ((hr.comp_continuousOn h₄).sub (hr.comp_continuousOn h₁))))
  exact ((show ContinuousOn (fun q : ℝ × ℂ × (V × ℂ) ↦ q.2.1) S from by fun_prop).add
    h₅.snd).prodMk h₅

/-- **横向映射在远离零的参数区间上的紧性**　设 $`C,s>0`，$`p,B` 在闭盘连续。
若 $`D:\overline D\to\mathcal L(E)` 连续，每个 $`z\in\overline D` 满足
$`I-D(z)` 为紧算子、$`B(z)D(z)=I`，且 $`x\mapsto x_2-R(x)` 将有界集映到相对紧集，
则 $`F` 在 $`s\le t\le1,\ \|(z,y)\|\le1` 上的像有紧闭包。 -/
theorem tubeMap_compact (hp : ContinuousOn p X) (hD : ContinuousOn D X) (hB : ContinuousOn B X)
    (hd : ∀ z ∈ X, IsCompactOperator (ContinuousLinearMap.id ℝ (V × ℂ) - D z))
    (hi : ∀ z ∈ X, ∀ y, B z (D z y) = y)
    (hr : ∀ A : Set (ℝ × (V × ℂ)), Bornology.IsBounded A →
      IsCompact (closure ((fun q ↦ q.2 - R q) '' A)))
    (hc : 0 < C) {s : ℝ} (hs : 0 < s) :
    IsCompact (closure (Function.uncurry (tubeMap R p B C) '' (Icc s 1 ×ˢ closedBall 0 1))) := by
  rw [show closedBall (0:ℂ × (V × ℂ)) 1 = X ×ˢ closedBall (0:(V × ℂ)) 1 from
    (closedBall_prod_same (0:ℂ) (0:(V × ℂ)) 1).symm]
  have hk := tube_compact hp hD hB hd hi hr hc hs
  let G := fun q : ℂ × (V × ℂ) ↦ (q.1 + q.2.2,q.2)
  have hx : IsCompact X := isCompact_closedBall _ _
  have hG := (hx.prod hk).image (show Continuous G by unfold G; fun_prop)
  apply hG.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hG.isClosed
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(q.2.1,(tubeMap R p B C q.1 q.2).2),⟨hq.2.1,subset_closure ⟨q,hq,rfl⟩⟩,rfl⟩

/-- **横向不动点的原方程与零参数条件**　设 $`C,t>0,z\in\mathbb C,y\in E`，
$`B(z)` 单射。若 $`F(t,z,y)=(z,y)`，则
$`y_2=0` 且 $`R(p(z)+t(1,Cy))=R(p(z))`。 -/
theorem tubeMap_fixed {t : ℝ} {z : ℂ} {y : (V × ℂ)}
    (hi : Function.Injective (B z)) (hc : 0 < C) (ht : 0 < t)
    (hf : tubeMap R p B C t (z,y) = (z,y)) :
    y.2 = 0 ∧ R (p z + t • ((1:ℝ), C • y)) = R (p z) := by
  let A := R (p z + t • ((1:ℝ), C • y)) - R (p z)
  have h₁ : z + (y - (C*t)⁻¹ • B z A).2 = z := congrArg Prod.fst hf
  have h₂ : y - (C*t)⁻¹ • B z A = y := congrArg Prod.snd hf
  rw [h₂,add_eq_left] at h₁
  refine ⟨h₁,sub_eq_zero.mp (show A = 0 from hi ?_)⟩
  rw [map_zero]
  exact (smul_eq_zero.mp (sub_eq_self.mp h₂)).resolve_left (inv_pos.mpr (mul_pos hc ht)).ne'

end GeometricAnalysis.NegativeLiouville
end

