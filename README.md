# Prescribing negative Gaussian curvature and geodesic curvature on the disk

**Mingyuan Zhu** · Lean 4 formalization

I will prepare a manuscript presenting these results and their proofs as soon as possible.

[Main results (one-page PDF)](output/pdf/Results.pdf) · [Lean statements](Checks/MainResults.lean)

We study the scalar Liouville equation on the unit disk $\mathbb D$ with prescribed Gaussian curvature $K$ and boundary geodesic curvature $h$.

$$
\begin{cases}
-\Delta u=2K e^u & \text{in }\mathbb D,\\
\partial_\nu u+2=2h e^{u/2} & \text{on }\partial\mathbb D.
\end{cases}
$$

Here $\nu$ denotes the outward unit normal. For $K<0$ on $\overline{\mathbb D}$, set $\mathfrak D=h/\sqrt{|K|}$ on $\partial\mathbb D$.

## 1. Existence

Suppose $K$ is smooth up to the boundary and strictly negative on $\overline{\mathbb D}$, and $h$ is smooth with $\mathfrak D>1$ on $\partial\mathbb D$. Let $H$ be the harmonic extension of $h$. Near the boundary, define

$$
\Phi=H+\sqrt{H^2+K}.
$$

If $\nabla\Phi$ is nowhere zero on $\partial\mathbb D$ and winds nontrivially around the origin, the equation admits a solution $u\in C^1(\overline{\mathbb D})\cap C^\infty(\mathbb D)$.

[WindingExistence.lean](几何分析/Elliptic/Boundary/NegativeLiouville/Existence/WindingExistence.lean) proves `exists_solution_of_winding`. The definition `curvatureWinding K h` uses the harmonic extension of $h$ and the gradient taken from inside the closed disk. By convention it returns zero if the boundary field is discontinuous or has a zero.

## 2. Blow-up without a Morse index bound

Let $u_n$ be $C^1$ weak solutions with $K_n\to K<0$ in $C^1(\overline{\mathbb D})$ and $h_n\to h>0$ in $C^1(\partial\mathbb D)$. Let $S$ consist of the limits of sequences $x_n\in\overline{\mathbb D}$ with $u_n(x_n)\to+\infty$. If $S$ is nonempty, exactly one of the following holds.

- Every point of $S$ lies on the boundary with $\mathfrak D=1$, and $\int_{\mathbb D}e^{u_n}\,dx\to+\infty$.
- $S=\{p\}$ for a boundary point with $\mathfrak D(p)>1$. The areas stay bounded, $u_n\to-\infty$ locally uniformly away from $p$, and the boundary potential satisfies
  $\partial_\tau(h+\sqrt{h^2+K})(p)=0$.

[KWGeneral.lean](几何分析/Elliptic/Boundary/NegativeLiouville/Existence/KWGeneral.lean) proves `blowup_dichotomy` and the tangential condition `kw_general_tangent`. Both statements use only the given curvature data.

## Verification

The Lean version is pinned in `lean-toolchain`. Lake resolves Mathlib, TauCeti and the other dependencies from `lake-manifest.json`. From the repository root, build the project and check the main statements.

```sh
lake build
lake env lean Checks/MainResults.lean
```

The three statements use only `propext`, `Classical.choice` and `Quot.sound`. The [full verification file](Checks/NegativeLiouvilleExistence.lean) checks the types and axiom dependencies of 522 declarations.

```sh
lake env lean Checks/NegativeLiouvilleExistence.lean
```

## Source scope and assistance

The [scalar Liouville proof](几何分析/Elliptic/Boundary/NegativeLiouville) uses [nine supporting modules](几何分析/DiskAnalysis). They contain the Neumann kernel and Green representation on the disk, boundary regularity of potentials, complex differentiation, harmonic extension, disk geometry, a Fredholm lemma and two integral identities. The proof does not import any Toda system or Moser–Trudinger theorem.

The author chose the problem and directed the project. ChatGPT and Codex assisted with the formalization, including Lean code generation, debugging and checking. They also contributed to mathematical arguments for the reduction near the degenerate family of solutions and the continuation by degree.
