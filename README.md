# Unconditional Measurable Unit-Distance Density and Chromatic Number Bounds in $\mathbb{R}^7$ and $\mathbb{R}^{11}$ (Lean 4)

A standalone, Palomar Comparator–compatible Lean 4.35.0 formalization over Mathlib establishing unconditional upper bounds on the supreme centered-cube upper density $m_1(\mathbb{R}^d)$ of Lebesgue-measurable unit-distance-avoiding sets and consequent lower bounds on the **measurable** chromatic number $\chi_m(\mathbb{R}^d)$ in dimensions $7$ and $11$:

$$m_1(\mathbb{R}^7) \le \frac{1833}{200000} = 0.009165 < \frac{1}{109}, \qquad \chi_m(\mathbb{R}^7) \ge 110,$$

$$m_1(\mathbb{R}^{11}) \le \frac{3333}{5000000} = 0.0006666 < \frac{1}{1500}, \qquad \chi_m(\mathbb{R}^{11}) \ge 1501.$$

| Dimension | Cited preprint bound (Davies, Oct 2026) | Cited Arb certificate (Crocker, Oct 2026) | This Lean 4 proof | Improvement over cited bounds |
| --- | --- | --- | --- | --- |
| $d = 7$ | $m_1 \le 0.010261216$, $\chi_m \ge 98$ | $m_1 \le 0.0093374777402$, $\chi_m \ge 108$ | $m_1 \le \frac{1833}{200000} = 0.009165$, $\chi_m \ge 110$ | $-0.001096216$ in $m_1$ ($+12$ in $\chi_m$) vs. Davies; $-0.0001724777402$ in $m_1$ ($+2$ in $\chi_m$) vs. Crocker |
| $d = 11$ | $m_1 \le 0.00072303784$, $\chi_m \ge 1384$ | $m_1 \le 0.000670498338$, $\chi_m \ge 1492$ | $m_1 \le \frac{3333}{5000000} = 0.0006666$, $\chi_m \ge 1501$ | $-0.00005643784$ in $m_1$ ($+117$ in $\chi_m$) vs. Davies; $-0.000003898338$ in $m_1$ ($+9$ in $\chi_m$) vs. Crocker |

> **Scope of Literature Comparisons:** The comparisons above are restricted to the cited benchmarks of Davies ([arXiv:2610.12301](https://arxiv.org/abs/2610.12301)) and Crocker ([doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776)), together with the earlier cited works of Bachoc–Passuello–Thiery (2015) and DeCorte–de Oliveira Filho–Vallentin (2022). No exhaustive literature search has been performed to determine whether tighter bounds exist elsewhere; broader literature-wide priority beyond these cited benchmarks is unknown.

> **Trust Boundary Disclosure (Measurable vs. Ordinary Chromatic Number):**
> Every theorem in this repository is proved unconditionally in Lean 4 for **Lebesgue-measurable** unit-distance-avoiding sets (`NullMeasurableSet A volume`) and **Lebesgue-measurable** colorings (`IsMeasurableUnitDistanceColoring`), establishing bounds on $m_1(\mathbb{R}^d)$ and $\chi_m(\mathbb{R}^d)$. Transferring $\chi_m(\mathbb{R}^7) \ge 110$ and $\chi_m(\mathbb{R}^{11}) \ge 1501$ to the **ordinary** (possibly non-measurable) chromatic number $\chi(\mathbb{R}^d)$ relies externally on James Davies's theorem $\chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ ([arXiv:2610.12301](https://arxiv.org/abs/2610.12301)), which is **not** formalized in this package. No theorem in `Challenge.lean` or `Solution.lean` claims a bound on ordinary $\chi(\mathbb{R}^d)$.

## Formalized Statements (`Challenge.lean`)

All public definitions and the 9 target theorems live in `Challenge.lean` (namespace `UnitDistanceDensity7D11D`, mirrored identically by `UnitDistanceDensity7D11D/ChallengeDefs.lean` and proved in `Solution.lean`):

1. `UnitDistanceDensity7D11D.exists_measurableUnitDistanceColoring` — for every $d \in \mathbb{N}$, there exists a finite proper Lebesgue-measurable unit-distance coloring of $\mathbb{R}^d$ (confirming that the `sInf` defining `measurableChromaticNumber d` is non-vacuous).
2. `UnitDistanceDensity7D11D.upperCubeDensity_dim7_le_1833_div_200000` — every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^7$ satisfies $\overline{d}(A) \le 1833 / 200000$.
3. `UnitDistanceDensity7D11D.unitDistanceSupremeDensity_dim7_le_1833_div_200000` — $m_1(\mathbb{R}^7) \le 1833 / 200000$.
4. `UnitDistanceDensity7D11D.not_exists_measurableUnitDistanceColoring_dim7_of_lt_110` — no proper Lebesgue-measurable $k$-coloring of $\mathbb{R}^7$ exists for $k < 110$.
5. `UnitDistanceDensity7D11D.measurableChromaticNumber_dim7_ge_110` — $\chi_m(\mathbb{R}^7) \ge 110$.
6. `UnitDistanceDensity7D11D.upperCubeDensity_dim11_le_3333_div_5000000` — every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^{11}$ satisfies $\overline{d}(A) \le 3333 / 5000000$.
7. `UnitDistanceDensity7D11D.unitDistanceSupremeDensity_dim11_le_3333_div_5000000` — $m_1(\mathbb{R}^{11}) \le 3333 / 5000000$.
8. `UnitDistanceDensity7D11D.not_exists_measurableUnitDistanceColoring_dim11_of_lt_1501` — no proper Lebesgue-measurable $k$-coloring of $\mathbb{R}^{11}$ exists for $k < 1501$.
9. `UnitDistanceDensity7D11D.measurableChromaticNumber_dim11_ge_1501` — $\chi_m(\mathbb{R}^{11}) \ge 1501$.

All 9 theorems depend solely on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Proof Architecture

The formalization is organized into four layers:

1. **Public Specification & Export (`Challenge.lean`, `Solution.lean`, `UnitDistanceDensity7D11D/ChallengeDefs.lean`, `UnitDistanceDensity7D11D/MainTheorems.lean`)**
   - `Challenge.lean` imports only Mathlib and Lean core, exposes zero `_private` constants, and defines `Space`, `centeredCube`, `IsUnitDistanceAvoiding`, `cubeDensityAt`, `upperCubeDensity`, `unitDistanceDensitySet`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, and `measurableChromaticNumber`.
2. **Dimension-Generic Analytic & Fixed-Point Core (`UnitDistanceDensity7D11D/Core/`)**
   - `EuclideanPeriodization.lean`: Borel-subset and compact inner-regularity reductions, finite-additivity coloring obstruction, explicit periodic subcube coloring for every $d$, thickened unit-distance separation, and periodic embedding onto `UnitAddTorus (Fin d)`.
   - `TorusSpectralDual.lean`: Multidimensional torus Parseval autocorrelation identity, radial scale-derivative transfer (`tsum_scale_deriv_transfer`), isotropic planar frame averages (`PlanarRotationFrame`), spectral nonnegativity of planar integer hypermetric cuts (`PlanarHypermetricCut`), and the general radial spectral-dual upper density theorem.
   - `KernelFixedPoint.lean` & `TrigHornerSoundness.lean`: Zero-Mathlib `Nat`/`Bool`/`List` sign-magnitude fixed-point arithmetic (`SInt`) and $2^{31}$-scale range-reduced Horner $(\sin, \cos)$ evaluator, together with its real-analytic soundness bridge to Mathlib's `Real.sin`, `Real.cos`, and `Real.pi` bounds.
3. **Dimension 7 Spectral Dual & Pure-Kernel Certificate (`UnitDistanceDensity7D11D/Dim7/`)**
   - Ultraspherical kernels $\Omega_5, \Omega_7$ and the 3-rung derivative ladder $\Omega_7 \to \Omega_5 \to \operatorname{sinc} \to \cos$ (`SphericalProfiles.lean`), 7D plane-frame rotational averaging (`RotationalAverage.lean`), spectral dual instantiation (`SpectralDual.lean`), and soundness bridge (`IntervalChecker.lean`, `TrigHornerSoundness.lean`, `IntervalSoundness.lean`).
   - Original rational dual certificate (`CertificateData.lean` + 4 band modules `CertificateLowBand` through `CertificateHighBand`): 4 exact rational planar/collinear hypermetric cuts (1 planar 4-point Pythagorean T-configuration and 3 collinear alternating-weight chains) over 19 positive rational radii (including unit radius), near-origin quadratic positivity on $(0, 1]$, tail positivity on $[336, \infty)$, and **2,687** contiguous midpoint-Taylor subintervals covering $[1, 336]$ checked in Lean's kernel via `decide +kernel`.
4. **Dimension 11 Spectral Dual & Pure-Kernel Certificate (`UnitDistanceDensity7D11D/Dim11/`)**
   - Ultraspherical kernels $\Omega_5, \Omega_7, \Omega_9, \Omega_{11}$ and the 5-rung derivative ladder $\Omega_{11} \to \Omega_9 \to \Omega_7 \to \Omega_5 \to \operatorname{sinc} \to \cos$ (`SphericalProfiles.lean`), 11D plane-frame rotational averaging (`RotationalAverage.lean`), spectral dual instantiation (`SpectralDual.lean`), and soundness bridge (`IntervalChecker.lean`, `TrigHornerSoundness.lean`, `IntervalSoundness.lean`).
   - Original rational dual certificate (`CertificateData.lean` + 10 band modules `CertificateOriginBand` through `CertificateFarAsymptoticBand`): 6 exact rational planar/collinear hypermetric cuts (2 planar 4-point Pythagorean T-configurations and 4 collinear alternating-weight chains) over 22 positive rational radii (including unit radius), near-origin positivity on $(0, 1]$, tail positivity on $[1008, \infty)$, and **6,271** contiguous midpoint-Taylor subintervals covering $[1, 1008]$ checked in Lean's kernel via `decide +kernel`.

## Building and Verification

Requires Lean `v4.35.0` (managed automatically by `elan` via `lean-toolchain`):

```bash
# Fetch prebuilt Mathlib oleans and build Challenge and Solution
lake exe cache get
lake build Challenge Solution

# Verify Solution against Challenge using Lean 4.35.0's built-in Comparator
lake comparator --config comparator.json
```

## Provenance, Contributions, Prior Work, and License

This repository is a self-contained Lean 4.35.0 formalization with original rational planar-hypermetric certificates (`Dim7` and `Dim11`) and contains no reused third-party certificate data or code. Consistent with the structured disclosure in [`formalization.yaml`](formalization.yaml):

- **Human author and responsible maintainer:** **Toru Tanaka** holds project direction, human oversight, and review/verification responsibility as the responsible human author and maintainer.
- **AI agent contributions:** Agentic LLM workflows operating under Toru Tanaka's supervision materially contributed to the mathematical formulation of the shared torus Parseval, scale-derivative, and planar integer hypermetric dual framework, the numerical discovery of the rational spectral-dual certificates, the Lean 4.35.0 formalization of all proof and kernel-checked interval certificate modules, and standalone repository packaging and preflight auditing.
- **Verification and review status:** All 9 theorems in `Challenge.lean` are mechanically verified by Lean 4.35.0's kernel and Palomar Comparator using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No independent human mathematical peer review has been performed yet.
- **Prior work and priority scope:** A live Palomar Registry catalog check on 2026-12-10 found no prior formalization of unit-distance upper density bounds or measurable chromatic number bounds in $\mathbb{R}^7$ or $\mathbb{R}^{11}$. Reported improvements are strictly relative to the cited benchmarks below (Davies 2026 and Crocker 2026, as well as the earlier bounds of Bachoc–Passuello–Thiery 2015 and DeCorte–de Oliveira Filho–Vallentin 2022); broader literature-wide priority beyond the cited benchmarks is unknown.

### References

- D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*, Mathematika **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. **12**(6) (2010), 1417–1428, [doi:10.4171/JEMS/236](https://doi.org/10.4171/JEMS/236) ([arXiv:0808.1822](https://arxiv.org/abs/0808.1822)).
- C. Bachoc, A. Passuello, and A. Thiery, *The density of sets avoiding distance 1 in Euclidean space*, Discrete Comput. Geom. **53**(4) (2015), 783–808, [doi:10.1007/s00454-015-9668-z](https://doi.org/10.1007/s00454-015-9668-z) ([arXiv:1401.6140](https://arxiv.org/abs/1401.6140)).
- E. DeCorte, F. M. de Oliveira Filho, and F. Vallentin, *Complete positivity and distance-avoiding sets*, Math. Program. **191** (2022), 487–558, [doi:10.1007/s10107-020-01562-6](https://doi.org/10.1007/s10107-020-01562-6) ([arXiv:1804.09099](https://arxiv.org/abs/1804.09099)).
- L. Ivanov and N. Glushkova, *New upper bounds for the chromatic numbers of Euclidean spaces*, [arXiv:2609.20436](https://arxiv.org/abs/2609.20436) (2026).
- J. Davies, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (2026).
- C. Crocker, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776).

Licensed under the [MIT License](LICENSE).
