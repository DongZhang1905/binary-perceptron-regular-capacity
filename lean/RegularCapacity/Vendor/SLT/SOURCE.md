# SLT source and modifications

This directory contains selected Lean proofs from [Statistical Learning Theory in Lean 4](https://github.com/YuanheZ/lean-stat-learning-theory/tree/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT), pinned at commit `d0f506f0a695018265dccb33bcb05e2f5ca1c876`. The original copyright and author lines are retained in each file. See [LICENSE](LICENSE) for the Apache License, Version 2.0.

## Scope

The files correspond to the same paths under the upstream `SLT/` directory. Local modules are prefixed with `RegularCapacity.Vendor.` and keep their upstream declaration namespaces. Only dependencies of results used by this project are included.

## Port from Lean and mathlib 4.32.0 to 4.36.0

All files have local import paths or attribution headers, normalized whitespace and applicable updates of deprecated names. The changes below concern proof scripts and supporting lemmas.

- `SubGaussian.lean` makes the positive and negative exponential integrability arguments explicit.
- `HansonWright.lean` packages a Gaussian pushforward identity as a `HasLaw`, supplies the zero variance case explicitly, updates product monotonicity, measurability and pushforward instances, and specifies the integrability proof of the finite sum over cuts. The theorem used here is `HansonWright.hanson_wright_inequality`. Its hypotheses, norm definitions and conclusion are unchanged.

- `CoveringNumber.lean` retains the general and Euclidean-ball sections through `coveringNumber_euclideanBall_le` and omits the unrelated later sections and their probability-mass-function imports.
- The Gaussian Sobolev approximation and log-Sobolev arguments use the current measurability conditions for $L^p$ estimates, the revised Hölder and convergence lemmas and explicit continuous products. Three unused approximation lemmas were removed from `GaussianSobolevDense/Mollification.lean` (`eLpNorm_tendsto_zero_of_tendstoUniformly_restrict`, `eLpNorm_tendsto_zero_of_tendstoUniformly_general`, `mollify_L2_convergence_continuous`).
- The product-space and convergence arguments supply explicit index types, measurable sets and probability instances. In `GaussianPoincare/EfronSteinApp.lean` the helper on Rademacher values takes an explicit a.e. measurability hypothesis, discharged for the coordinates. The characteristic-function calculation uses current complex scalar multiplication lemmas. Some individual proof budgets were increased.
- `GaussianLipConcen.lean` specifies the measure and functions in the integrable product. The exported theorem used here, `GaussianLipConcen.gaussian_lipschitz_concentration`, has the same hypotheses and conclusion as upstream. The headers of this theorem, the Hanson–Wright inequality and the Euclidean covering bound were compared with the pinned source. The adapted proofs were compiled and audited in the project environment.

The matrix reindexing, trace calculation, parameter choices, net argument, dimension-dependent tail estimates and links to the column and row events are project proofs in [Gaussian](../../Gaussian). The project audit checks the transitive axiom dependencies of these adapted modules separately from the project module count.
