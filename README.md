# Strict planar Neumann–Dirichlet eigenvalue comparison

**Authors** Yulong Li, Quanyu Tang, Zuoqin Wang, and Haiqi Zhang.

Codex formalized the authors’ original informal proof in Lean 4.

## Theorem

Let $\Omega\subset\mathbb{R}^2$ be a bounded, connected Lipschitz domain. Write
$\lambda_k(\Omega)$ and $\mu_k(\Omega)$ for the Dirichlet and Neumann eigenvalues
of the nonnegative Laplacian, ordered with multiplicity and indexed from one.
The Neumann sequence starts at $\mu_1(\Omega)=0$. For every $k\geq 1$,

$$
\mu_{k+2}(\Omega)<\lambda_k(\Omega).
$$

The Lean theorem is [`PalomarPlanarComparison.main_result`](Solution.lean).

## Formalization

The development defines the planar Lipschitz-domain class, complex Sobolev
form domains, and ordered weak Laplacian spectra. It formalizes the period
equations, their behavior at Dirichlet resonance, and the Fourier argument
that yields two negative directions for the Helmholtz form. Spectral counting
then gives the strict inequality in [the main proof](PlanarEigenvalueComparison/Main.lean).

## Verification

The toolchain and Mathlib revision are pinned. Run the Lean build and axiom
audit from the repository root.

```sh
lake exe cache get
lake build +Solution
lake env lean verification/Audit.lean
```

[`Challenge.lean`](Challenge.lean) states the theorem for Palomar and
[`Solution.lean`](Solution.lean) proves it. The comparator configuration checks
the statement and permits `propext`, `Classical.choice`, and `Quot.sound`.
On Linux with bubblewrap, run `bash scripts/verify-comparator.sh` to replay the
proof with Lean, `nanoda`, and `con-ron`. GitHub Actions runs both checks.

Licensed under [Apache-2.0](LICENSE).
