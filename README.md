# Strict planar Neumann–Dirichlet eigenvalue comparison

**Authors** Yulong Li, Quanyu Tang, Zuoqin Wang, and Haiqi Zhang.

Codex formalized the authors’ original informal proof in Lean 4.

## Theorem

Let $\Omega\subset\mathbb{R}^2$ be a nonempty bounded Lipschitz open set. Write
$\lambda_k(\Omega)$ and $\mu_k(\Omega)$ for the Dirichlet and Neumann eigenvalues
of the nonnegative Laplacian, ordered with multiplicity and indexed from one.
The Neumann sequence starts at $\mu_1(\Omega)=0$. For every $k\geq 1$,

$$
\mu_{k+2}(\Omega)<\lambda_k(\Omega).
$$

The Lean theorem is [`PalomarPlanarComparison.main_result`](Solution.lean).
If $\Omega$ has $r$ connected components, the proof also gives
$\mu_{k+r+1}(\Omega)<\lambda_k(\Omega)$.
See [the component-dependent shift](PlanarEigenvalueComparison/OpenSetComparison.lean).

## Formalization

The proof on each connected Lipschitz domain formalizes the period equations
at Dirichlet resonance and the Fourier argument that yields two negative
directions for the Helmholtz form.
See [the connected case](PlanarEigenvalueComparison/Main.lean).

For a general Lipschitz open set, the development proves that its connected
components are finitely many Lipschitz domains. Restriction and extension by
zero give an eigenspace decomposition for the weak Dirichlet and Neumann
Laplacians. The proof adds the Dirichlet count at or below the threshold and the
Neumann count strictly below it over the components.
See [the spectral count identities](PlanarEigenvalueComparison/ComponentSpectrum.lean).

## Verification

The toolchain and Mathlib revision are pinned. Run the Lean build and axiom
audit from the repository root.

```sh
lake exe cache get
lake build +Solution
lake env lean verification/Audit.lean
```

[`Challenge.lean`](Challenge.lean) states the theorem for Palomar and
[`Solution.lean`](Solution.lean) proves it. The proof imports the domain,
Sobolev, and spectral definitions from
[`PlanarEigenvalueComparison/Definitions.lean`](PlanarEigenvalueComparison/Definitions.lean).
After changing these definitions, run `python3 scripts/update-challenge.py`
to regenerate the standalone Challenge. On Linux with bubblewrap, run
`bash scripts/verify-comparator.sh`. It compiles and exports the Challenge
with Lean, Mathlib, and Mathlib's dependencies. It then compares the exports and
replays the proof with Lean, `nanoda`, and `con-ron`. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`. GitHub Actions runs both checks.

Licensed under [Apache-2.0](LICENSE).
