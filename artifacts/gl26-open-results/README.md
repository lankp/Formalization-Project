# The open results of [GL26]: what the library has and what is missing

The 47 results of [GL26] (`manuscripts/GL26/main.tex`) whose line in `Preprints/GL26.todo` reads
"open", less Lemma 2.3, in the order of the manuscript.  Each section quotes the printed statement
(the TeX, verbatim, is in the appendix), names the declarations of the library, of AxiomMath and of
Mathlib that prove it or come close, says what is missing, the tier the statement needs and a size
estimate, and puts the result in one of four groups:

* **tag**: a declaration's statement already implies the printed one; a tag and a docstring;
* **short**: the ingredients are present, under about 80 lines;
* **substantial**: more;
* **third tier**: the statement needs modules that only `FourierMukaiFull.lean` reaches.

Tiers are those of the roots that import a module (`FourierMukai.lean`, `FourierMukaiSpaces.lean`,
`FourierMukaiFull.lean`) and of `results/axiommath-used.tsv`.  Every declaration name was checked
by search in the tree.

## Summary

| # | label | group | tier | size (Lean lines) | key declaration |
|---|---|---|---|---|---|
| Ex 1.8 | `ex:generic_elliptic_fibration` | substantial | third | 1000–1500 | the existence of a proper flat model (Liu §10.1.1) is absent; the rest combines `isEquivalenceOn_transformOver_idealSheaf_unconditional`, `isOpen_FMLocus_fmLocus_and_preimage_eq_unconditional` |
| Ex 2.1 | `ex:regular_ring` | substantial | third | 500–900 | ingredients: AxiomMath 066Z, `dqcZ_compactlyGenerated_unconditional` |
| Ex 2.2 | `2.2` | tag | third | 0 (20–40 for `Z = \|X\|`) | `dqcZ_compactlyGenerated_unconditional`, AxiomMath `Space.isCompactObject_iff_isPerfect` (09M8); printed for schemes |
| Rmk 2.12 | `2.12` | substantial | third | 40–80 (iso), 400–800 (non-iso) | AxiomMath `isIso_coherator_map_smallEtalePushforwardTrace` (0E58) |
| Ex 2.17 | `2.17` | substantial | third | 400–700 | none (`qcHomPullbackMap` is the map) |
| Rmk 2.27 | `rem:FMP_is_equivalence_relation` | substantial | third | 250–400 | all ingredients present (Lemmas 2.25, 2.26, `AreFourierMukaiPartners`) |
| Rmk 3.11 | `rmk:topological_fact_for_stacks` | tag | third now, second after a move | 0 (15 to move) | `SpacesVerified.Lemma39.exists_isClosedPt_mem_closure` (`FourierMukai/Perfectness/ClosedPoints.lean`) |
| Rmk 4.2 (1) | `rmk:relative_perfects1` | tag | third | 0 | `dbqc_of_isRelativelyPerfect_unconditional` |
| Rmk 4.2 (2) | `rmk:relative_perfects2` | tag (commentary) | second | 0–5 | `RelativeFM.Spaces.IsRelativelyPerfect` |
| Rmk 4.2 (3) | `rmk:relative_perfects3` | substantial | third | 250–450 | ingredients: `tag08F3`, `preservesCoproducts_pullQc` |
| Rmk 4.2 (4) | `rmk:relative_perfects4` | substantial | third | 60–100 on (3), + 300–600 for the comparison with AxiomMath's `HasFiniteTorDimension` | `hasFiniteFlatDimension_of_perf_unconditional` |
| Rmk 5.2 | `rmk:quasi-perfect_morphisms` | (b) short, (d) substantial | third | (b) 35; (d) 1500+ | none (no quasi-perfect morphism defined) |
| Rmk 5.5 | `5.5` | tag (bibliographic) | third | 0 | `boxObjIsCompactGeneratorQcStatement_holds_unconditional` |
| Ex 5.8 | `ex:relative_perfect_and_quasi_do_not_coincide` | substantial | third | 300–500 | none |
| Prop 5.12 | `prop:stacky_f_perf_…` | short (tagged already, with parts) | third | 20–30 | `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional` and `tensorComparisonQc_naturality_left_unconditional` (`FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackDischarge.lean`) |
| Rmk 5.17 | `5.17` | tag (cross-reference) | third | 0 | `isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect` |
| Rmk 6.3 | `rem:pseudocoherent_kernel_…` | short | third | 25–40 | `isRelPerfOver_of_isEquivalenceOn_unconditional`, `isPseudoCoherent_of_dminusCoh` |
| Rmk 6.6 | `6.6` | tag (bibliographic) | third | 0 | `Lemma65.perf_iff_forall_dbCoh_tensorObj_push_residueRep` |
| Rmk 6.9 | `rmk:fm_cube_pullback` | substantial | third | 100–180 | ingredients present; on the older `FMCube` |
| Ex 6.17 | `ex:relative_perf_counterexample` | substantial | third | 500–800 | none |
| Rmk 6.19 | `rem:comparison_stacks_project` | substantial | third + unbuilt AxiomMath modules | 600–1000 | AxiomMath `Space.IsPerfectRelativeTo` (0DKN) |
| Rmk 7.5 (2) | `rem:mate_of_iso_needs_not_be_iso` | short | Mathlib | 30–45 | `RelativeFM.unit_isMate`, Mathlib `GrpCat.adj` (counterexample at `PEmpty`) |
| Rmk 7.16 | `7.16` | tag | third | 0–10 | `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap` |
| Rmk 7.18 (1) | `rem:hor_pasting_bc1` | tag (bibliographic) | third (abstract: Mathlib) | 0 | `theta_vert_comp_qc`, `upperTimesXi_vert_comp` |
| Rmk 7.18 (2) | `rem:hor_pasting_bc2` | tag + instance | abstract Mathlib, instance third | 20 | `PullPushData.theta_horiz_comp` (`FourierMukai/Mates/ThetaPasting.lean`) |
| Rmk 7.22 (1) | `rem:hor_pasting_beta1` | tag (bibliographic) | third | 0 | `beta_vert_comp_qc_unconditional` |
| Rmk 7.22 (2) | `rem:hor_pasting_beta2` | substantial | abstract Mathlib, instance third | 120–180 | AxiomMath 0E5E; no `beta_horiz_comp` |
| Rmk 7.23 (1) | `rem:abstract_nonsense_for_base_change1` | short | Mathlib | 40–70 | `PullPushData`, `mate_eq_iff_unitSquare` |
| Rmk 7.23 (2) | `rem:abstract_nonsense_for_base_change2` | short | Mathlib | 50–100 | Mathlib pseudofunctors into `Adj Cat` |
| Rmk 7.23 (3) | `rem:abstract_nonsense_for_base_change3` | substantial | abstract Mathlib, instances third | 300–500 | `PullPseudofunctor.toPullPushData` |
| Rmk 7.23 (4) | `rem:abstract_nonsense_for_base_change4` | substantial | Mathlib | 120–200 | none; Mathlib `Adjunction.op` |
| Rmk 7.23 (6) | `rem:abstract_nonsense_for_base_change6` | substantial | Mathlib | 100–180 | `theta_vert_comp`, `xi_vert_comp`, `beta_vert_comp` |
| Rmk 8.2 | `8.2` | tag | third | 0–15 | `RelativeFM.Spaces.Reflexive.reflexMap` |
| Ex 8.4 | `ex:relative_dualizing_is_bounded` | short | third | 60–100 | `dbCoh_qcHom_upperTimes_structure` |
| Rmk 10.3 | `10.3` | tag | third | 0 | `isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup` |
| Rmk 10.4 | `10.4` | tag | third | 0–5 | `RelativeFM.Spaces.BaseChange.unitSquare_alphaQc_betaQc` |
| Rmk 10.6 | `10.6` | (a) short, (b) substantial | (a) Mathlib, (b) third | (a) 25–40, (b) 150–400 | (a) as Rmk 7.5 (2); (b) `isIso_mateEquiv_symm_alphaQc_unconditional` |
| Rmk 10.7 | `rem:ff_descent` | short | third | 30–40 | Mathlib `unit_mateEquiv_symm`, inside `isIso_map_unit_iff_of_mates` |
| Rmk 10.8 | `10.8` | tag | third | 0–10 | `closedPointFiniteType` |
| Rmk 10.10 | `10.10` | short | third | 40–60 | steps inside `isRelPerfOver_of_isEquivalenceOn` |
| Rem 11.2 | `rem:elliptic_fibration` | definition | second | 0 | `RelativeFM.Spaces.Elliptic.IsEllipticFibration` |
| Ex 11.3 | `ex:elliptic_fibrations` | substantial | third + unbuilt AxiomMath modules (0BFQ, 0FW1) | 400–1000 | `IsGenusOneCurve.of_isPullback`, AxiomMath 0E18 |
| Rmk 12.6 | `12.6` | nothing to state | – | 0 | – |
| Ex 12.10 | `ex:fm_locus_counterexample` | substantial | third | 800–1500 | `fmLocus`, `fibreTransform` |
| Rmk C.2 | `C.2` | short | Mathlib | 50–80 | `RelativeFM.Adjunction.existsUnique_twist_eq` (functors), `Bicategorical.twist_twistLeft`, `conjugateAutMulEquiv`; parts tagged now as variants of `cmp:lem:units` |
| Ex C.4 | `cmp:ex:unit` | substantial | third + unbuilt AxiomMath (0FDC) | 2000–4000 | `transformOverMapQc`, `twist_and_unitsComparisonIso_spec` |
| Rmk C.5 | `cmp:rem:enhanced` | (e) short; (b)–(d) third; (a) not formalizable now | (e) Mathlib | (e) 40–80 | `Bicategorical.unitsComparisonIso_spec` |

### By group

* **Mathlib alone, doable here** (about 900–1400 lines in all): Rmk 7.5 (2) with Rmk 10.6 (a), Rmk
  7.23 (1), (2), (4), (6), the abstract parts of Rmk 7.18 (2), 7.22 (2) and 7.23 (3), Rmk C.2, Rmk C.5
  (e).
* **Second tier, doable here**: Rmk 3.11 (after moving `exists_isClosedPt_mem_closure` out of the
  third-tier `FourierMukai/Perfectness/ClosedPoints.lean`, proved from AxiomMath's spectral-space
  lemma), Rmk 4.2 (2) (commentary), Rem 11.2 (a definition).
* **Tag of a third-tier declaration** (no full build here; a tag and a docstring, built by the
  full-tier worker): Ex 2.2, Rmk 4.2 (1), 5.5, 5.17, 6.6, 7.16, 7.18 (1), 7.22 (1), 8.2, 10.3, 10.4, 10.8;
  Prop 5.12 needs a part-free corollary.
* **Short in the third tier**: Rmk 5.2 (b), 6.3, 8.4, 10.7, 10.10, and the instances of 7.18 (2).
* **Substantial in the third tier**: Ex 1.8, 2.1, Rmk 2.12, Ex 2.17, Rmk 2.27, 4.2 (3), (4), 5.2
  (d), Ex 5.8, Rmk 6.9, Ex 6.17, Rmk 6.19, Rmk 10.6 (b), Ex 11.3, Ex 12.10, Ex C.4, Rmk C.5 (b)–(d).

## The maintainer's readings

The maintainer's answers to the questions the survey raised.  The manuscript stands as printed.

1. **Rmk 3.11**: `X` is quasi-compact and quasi-separated, as in Proposition 3.12.
2. **Ex 1.8**: an "elliptic curve over `κ(η)`" is a smooth proper geometrically connected curve of
   genus one with a rational point.
3. **Rmk 4.2 (3)**: read "any `E ∈ D_qc(Y)` is `f`-perfect if and only if …".  **Rmk 4.2 (4)**:
   read `Lf^*M` for "`E ⊗ Lf^*M`"; the global bound is the definition, as printed; the comparison
   with AxiomMath's étale-local `Space.HasFiniteTorDimension` is not part of the remark.
4. **Rmk 5.2 (d)**: the sentences citing [De Deyn–Lank–Manali Rahul 2025b] are citations, not
   results of [GL26]; the result is "`f` is quasi-perfect if and only if `O_Y` is
   `f`-quasi-perfect".
5. **Rmk 7.23 (6)**: the exchange `θ ↔ ξ` and the self-duality of `β` are stated after transposing
   the square.  **Rmk 7.23 (4)**: the formal content is the duality of (3.6.2) and (3.6.2)^op, with
   the conjugate bijection along `op`.
6. **Rmk 10.3** is bibliographic: nothing to state.  **Rmk 10.6**: the result is that a mate of an
   isomorphism need not be one (Rmk 7.5 (2)); the comparison with [Bergh–Schnürer 2020, Prop. 4.9]
   is commentary.
7. **Ex 2.2**: the tagged declaration is the statement for algebraic spaces.  The comparison of
   `D_qc` on the Zariski and étale sites of a scheme, which the printed statement for schemes
   needs, is to be formalized; no publication before it.
8. **Rmk 2.12**: the result is the isomorphism (Stacks 0E58); "not an isomorphism in general" is
   not stated.
9. **Rmk C.5**: item (a) ([Ben-Zvi–Francis–Nadler 2010], stable ∞-categories) and item (g) (an
   open question) are not stated.
10. **Ex 11.3**: the Lean statement assumes `Y` proper over `k` explicitly.
11. **Nothing to state**: Rmk 4.2 (2), 5.5, 6.6, 10.3, 12.6.  Every other remark and example is
    to be formalized.

## Points for the orchestrator

* **The vocabulary of a second-tier statement.**  `Preprints/Spaces/` may import only Mathlib,
  AxiomMath and `FourierMukai/…/Defs.lean`; there is no `Defs.lean` for algebraic spaces (the
  library's `Dqc`, `Perf`, `transform`, `IsRelativelyPerfect`, …), so a geometric result of GL26
  cannot be stated in `Preprints/Spaces/GL26.lean` without a new `Defs.lean`, a change to the
  trusted base.
* **The `.todo` reasons.**  Rmk 12.6 announces future work and asserts nothing; Rem 11.2 is a
  definition (`check_preprints.py` counts the environment kind "reminder"); Prop 5.12 is tagged
  already, with parts, in `FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackDischarge.lean`,
  and lacks only a part-free corollary under the printed hypotheses; the parts of Rmk C.2 are tagged
  as variants of `cmp:lem:units` and want the tag `C.2`.
* **Tags by number.**  The unlabelled results (10.3, 10.4, 10.6, 10.8, 10.10, C.2, …) would carry
  the first tags of the form `@[paper GL26 "10.4"]`.  Rmk 7.5 (2) and Rmk 10.6 (a) are the same
  claim: one declaration with two tags.
* **Tiers of existing modules.**  `FourierMukai/Mates/ThetaPasting.lean`,
  `FourierMukai/Mates/BetaPasting.lean` and `FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean` import only
  Mathlib-tier modules but are imported by `FourierMukaiSpaces.lean`.
* **Mathlib first.**  Mathlib has adjoint pairs of pseudofunctors as pseudofunctors into `Adj Cat`
  (with `AlgebraicGeometry.Scheme.Modules.pseudofunctor`); Rmk 7.23 (1)–(4) should be stated on
  them.
* **The older layer.**  Rmk 6.9 is about the cube of `FourierMukai/Scheme/FMCube.lean`.
* **Sources.**  Nee92, BvdB03, Rou08, Liu02, LN07, GVLMRP25, DLMR25b, BS20, HP24, BZFN10 are cited
  by these results and not registered in `sources.toml`.
* **Naming.**  `exists_isClosedPt_mem_closure` lives in a namespace `Lemma39`, against the naming
  rules.

## Proposal for step 2

The Mathlib-tier group first (Rmk 7.5 (2)/10.6 (a), 7.23 (1), (2), (4), (6), C.2, C.5 (e), then the
abstract parts of 7.18 (2), 7.22 (2), 7.23 (3)), stated in `Preprints/GL26.lean` against
`FourierMukai/CategoricalPreliminaries/Defs.lean`; then the second-tier Rmk 3.11 once its hypothesis
is settled.  The tags of third-tier declarations are a short task for the worker with the full
build.

## Survey, §1–§4

Read-only survey of the repository at commit `222ac134d`.  Tiers are read from the root files
(`FourierMukai.lean`, `FourierMukaiSpaces.lean`, `FourierMukaiFull.lean`) and from
`results/axiommath-used.tsv`.  "Not built" means an AxiomMath module absent from that tsv.
Every name below was checked by grep.

---

### ex:generic_elliptic_fibration (Example 1.8)

#### 1. Printed statement
Let `S` be a quasi-compact regular scheme of Krull dimension one with generic point `η`, and `C` a geometrically connected
elliptic curve over `κ(η)`.  The example asserts four things:
- (a) **Existence.**  There is a proper flat `f : Y → S`, with `Y` a scheme of Krull dimension 2,
  such that `Y ×_S Spec κ(η) ≅ C`.  This is cited from [Liu02, §10.1.1, Prop. 10.1.8, Rem. 10.1.11].
  It is a theorem of another work, so it has to be proved.
- (b) The fibre of `Φ_{𝓘_{Δ_f}}` at `η` is an autoequivalence (Theorem 1.7 and Proposition 11.4).
- (c) `FM(𝓘_{Δ_f})` is open in `|S|` and contains `η` (Theorem 1.2).  Hence it contains all but
  finitely many closed points of `S`.
- (d) For `S = Spec ℤ`, the fibre is an autoequivalence at all but finitely many primes.

**Flag (rendering).**  The library works over algebraic spaces (`AlgebraicSpaces B S hS`) and has
no notion of "elliptic curve over a field" beyond Weierstrass cubics: AxiomMath's
`Weierstrass.projOf` for a Mathlib `WeierstrassCurve` (used in
`FourierMukai/Examples/EllipticFibration/GenusOneNonVacuity.lean`).  "Elliptic curve" has to be
rendered, either as a Weierstrass cubic with `IsElliptic`, or as "smooth proper geometrically
connected of genus 1 with a rational point".

#### 2. Existing declarations
- (b) and (c) are built from existing third-tier theorems:
  - `RelativeFM.SpacesVerified.isEquivalenceOn_transformOver_idealSheaf_unconditional`
    (Theorem 1.7 for the ideal sheaf itself), in
    `FourierMukai/Examples/EllipticFibration/AutoequivalenceDischarge.lean`.
  - `RelativeFM.SpacesVerified.nonempty_baseChangeKernel_idealSheaf_iso_unconditional`
    (Proposition 11.4), in `FourierMukai/Examples/EllipticFibration/Discharge.lean`.
  - `RelativeFM.SpacesVerified.isOpen_FMLocus_fmLocus_and_preimage_eq_unconditional`
    (Theorem 1.2), in `FourierMukai/Openness/LociFromRelativeDualizingDischarge.lean`.
  - `RelativeFM.SpacesVerified.isEquivalenceOn_tfae_unconditional` (Remark 2.6, to pass from
    `D^b_coh` to `D_qc`), in `FourierMukai/Invariance/InducedEquivalenceDischarge.lean`.
  - `Spaces.Statements.FMLocus` (`FourierMukai/Statements/Notions.lean`).
  - The structure `Spaces.Elliptic.IsEllipticFibration`
    (`FourierMukai/Examples/EllipticFibration/Fibration.lean`).
  - The pattern for showing that a Weierstrass cubic over a field is an elliptic fibration:
    `isEllipticFibration_ellipticFibrationXCubedMinusX`
    (`FourierMukai/Examples/EllipticFibration/FibrationNonVacuity.lean`, for `y² = x³ − x` over ℚ).
- (a) has nothing in the library or AxiomMath (no Dedekind schemes, no models of curves).
  Mathlib has some tools: `ProjectiveSpectrum/*`, scheme-theoretic image in
  `AlgebraicGeometry/IdealSheaf/Subscheme.lean`, and flat ⇔ torsion-free in
  `RingTheory/Flat/TorsionFree.lean`.
- In short: key ingredients only.

#### 3. What is missing
- (a) The model, in full.  For example: take the scheme-theoretic closure of the Weierstrass cubic
  in `ℙ²_S`.  It is proper; it is flat because it is torsion-free over a Dedekind base; its generic
  fibre is `C`; and it has dimension 2 by the dimension formula for a dominant finite-type
  morphism to a 1-dimensional base.  The model must then be put in the site `B` and turned into an
  algebraic space.
- That a general elliptic curve over `κ(η)` gives an `IsEllipticFibration` over `Spec κ(η)`.
  Gorenstein follows from smooth ⇒ regular ⇒ Gorenstein, using AxiomMath's
  `Duality.GorensteinSchemes.Regular` as in the non-vacuity file.
- The assembly of (b) and (c): base change of `𝓘_Δ` to the generic fibre, then Theorem 1.7 on the
  fibre, then the conversion from `D^b_coh` to `D_qc`.
- (c) and (d) need a topological fact: a nonempty open subset of a Noetherian irreducible
  1-dimensional `|S|` is cofinite in the closed points.

#### 4. Tier needed
Third tier.  Theorems 1.2 and 1.7 are only in `FourierMukaiFull`.

#### 5. Size estimate
- (a): ~800–1200 lines.
- (b)–(d): ~200–300 lines.
- Total: ~1000–1500.

#### 6. Category
Needs the third tier (and substantial).

---

### ex:regular_ring (Example 2.1)

#### 1. Printed statement
- (i) For `X = Spec R` with `R` regular (Noetherian), the thick closure `⟨𝒪_X⟩` equals
  `D^b_coh(X)`.
- (ii) For `X` affine Noetherian, `Z ⊆ X` closed and `P ∈ Perf(X)` with `Supp P = Z`:
  `⟨P⟩ = Perf(X) ∩ D^b_{coh,Z}(X)`.  This is cited from [Neeman 1992, Lemma 1.2], the core of the
  Hopkins–Neeman thick subcategory theorem.

Both are genuine assertions.  (ii) is a theorem of another work, so it has to be proved.  Both
statements look true: for `R` Noetherian regular, a finite module has finite projective dimension
globally, because the loci `pd ≤ n` are open and cover the quasi-compact `Spec R`.

#### 2. Existing declarations
- (i), ring level: AxiomMath's
  `isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology` (Stacks 066Z), in
  `StacksFrontier/Homology/Perfect/Regular.lean`, tier `full`.  For `R` regular, perfect objects
  of `D(R)` are the bounded ones with finite cohomology.
- (i), scheme level (Zariski site): Stacks 0FDC is
  `Stacks.AlgebraicGeometry.PerfectCohomology.isPerfect_iff_isBoundedCoherent_of_isRegular`, in
  `StacksFrontier/AlgebraicGeometry/Perfect/RegularBoundedCoherentPerfect.lean`.  That module is
  **not built**.
- Thick closure equals the compact (= perfect) objects, for a compact perfect generator:
  `RelativeFM.SpacesVerified.dqcZ_compactlyGenerated_unconditional`, in
  `FourierMukai/AlgebraicSpace/Supported/Discharge.lean` (third tier).  It packages Stacks 0AEC,
  0AED and 0GFD for `D_{qc,Z}(X)` with `X` qcqs and `Zᶜ` quasi-compact.
- Support results that (ii) can use:
  - `PointsSupport.supp_eq_derivedFibreSupport_unconditional` (GL26 Lemma 2.9).
  - The support lemmas of `FourierMukai/AlgebraicSpace/Supported/`.
- Nothing states (i) or (ii).  Key ingredients only.

#### 3. What is missing
- (i) Two steps:
  - Over the regular affine space `Spec R`, `D^b_coh = Perf`.  Transport 066Z through the
    comparison of `D_qc` of an affine algebraic space with `D(R)`; or use étale-locality of
    perfectness (Lemma 3.7, Proposition 3.12) together with 066Z on affine charts.
  - `⟨𝒪⟩ = Perf` on an affine space: `𝒪` is a compact generator, then Stacks 09SR/0GFD.
- (ii) The Neeman lemma.  A short route uses the existing compact-generation API:
  - Let `E ∈ D_{qc,Z}` with `Hom(P[n], E) = 0` for all `n`.
  - Then `RΓ(P^∨ ⊗ E) = 0`, so `P^∨ ⊗ E = 0` because `X` is affine.
  - So `Supp E ∩ Supp P = ∅`, since the support of a tensor product with a perfect complex is the
    intersection.  Hence `E = 0`.
  - So `P` is a compact generator of `D_{qc,Z}(X)`.  Then `dqcZ_compactlyGenerated_unconditional`
    (0GFD, 0AED) gives `⟨P⟩ = Perf_Z(X) = Perf(X) ∩ D^b_{coh,Z}(X)`.
  - The support-of-tensor lemma and the conservativity of `RΓ` on affines need checking.
- [Nee92] (Neeman, *The chromatic tower for D(R)*) must be registered in `sources.toml` and
  `results/LITERATURE.md`.

#### 4. Tier needed
Third tier (the `Supported/Discharge.lean` and 066Z modules are `full`).

#### 5. Size estimate
- (i): ~200–400 lines.
- (ii): ~300–500 lines.
- Total: ~500–900.

#### 6. Category
Substantial (third tier).

---

### 2.2 (Example 2.2)

#### 1. Printed statement
For a qcqs **scheme** `X`:
- (i) `D_qc(X)^c = Perf(X)`;
- (ii) `Perf(X)` has a classical generator [BvdB03, Thm 3.1.1];
- (iii) for `Z ⊆ X` closed with quasi-compact complement, `D_{qc,Z}(X)` is compactly generated by
  one object [Rou08, Thm 6.8];
- (iv) hence `Perf(X) ∩ D_{qc,Z}(X)` has a classical generator.

These are genuine assertions, cited from other works.

#### 2. Existing declarations
- `RelativeFM.SpacesVerified.dqcZ_compactlyGenerated_unconditional`
  (`FourierMukai/AlgebraicSpace/Supported/Discharge.lean`, third tier).  For a qcqs **algebraic
  space** `X` and a closed `T` with compact complement, it proves:
  - `HasCoproducts (DqcZ X T)`;
  - there is a perfect `P` that is compact, is a generator (`IsPaperGenerator`), and satisfies
    `triangEnvelope {P} = compact objects`;
  - compact ⇔ perfect.

  This is (iii) and (iv) verbatim, for algebraic spaces.  With `T = |X|` it gives (i) and (ii).
- (i) directly: AxiomMath `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect` (Stacks 09M8),
  in `StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectCompactQcqs.lean`, tier `full`.
- AxiomMath also has the scheme (Zariski) forms:
  - `Stacks.Duality.isCompactObject_iff_isPerfect`, in
    `.../Duality/CompactGeneration/CompactPerfect.lean`, tier `full`;
  - `isCompactObject_iff_isPerfect` (`Perfect/QuasiCoherentDerived/QcqsCompactIsPerfect.lean`),
    not built;
  - `@[stacks 09IS]` in `DerivedQCoh/PerfectGeneratorInduction.lean`, not built.
- In short: the algebraic-space version is proved as stated.

#### 3. What is missing
- A tag.  The (ii)/(iv) "classical generator" clause is the `triangEnvelope` clause.
- Optionally a ~20–40 line corollary at `T = |X|` that identifies `DqcZ X univ` with `D_qc(X)`,
  for (i) and (ii).
- **Flag:** the printed statement is for schemes.  The space version implies it only through the
  identification of a scheme's Zariski `D_qc` with the étale-site `D_qc` of its represented space,
  which the library does not prove.  Under the library's convention (geometry over algebraic
  spaces) the space version is the natural generalization.  Confirm with the orchestrator that it
  is accepted.
- [BvdB03] and [Rou08] are not in `sources.toml`; the Stacks tags 09M8, 0AEC, 0AED and 0GFD stand
  in for them.

#### 4. Tier needed
Third tier, as the existing declaration stands.

#### 5. Size estimate
Tag only, ~0 lines.  ~20–40 with the `T = |X|` corollary.

#### 6. Category
Tag an existing declaration.

---

### 2.12 (Remark 2.12)

#### 1. Printed statement
For a morphism `f : X → Y` of qcqs algebraic spaces, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`:
- (i) there are canonical maps
  - (A) `Rf_* ℝHom(L, f^×K) → ℝHom(Rf_*L, K)`, with sheaf `ℝHom` in `D(𝒪)`;
  - (B) `Rf_* 𝐑Hom(L, f^×K) → 𝐑Hom(Rf_*L, K)`, with the coherated `𝐑Hom`;
- (ii) (B) is the image of (A) under the coherator (Stacks 0GG4, Lemma 2.11);
- (iii) (B) is an isomorphism (Stacks 0E58);
- (iv) (A) is not an isomorphism in general (Stacks 0GEU).

The opening sentence ("no surprise") is commentary.  (iii) and (iv) are the mathematical
content; (iv) is an existence statement (a counterexample).

#### 2. Existing declarations
All in AxiomMath:
- (A): `AlgebraicGeometry.Space.smallEtalePushforwardTrace` (Stacks 0E57), in
  `StacksFrontier/AlgebraicGeometry/Spaces/DualityPushforwardTrace.lean`, tier `full`.
- (iii): `AlgebraicGeometry.Space.isIso_coherator_map_smallEtalePushforwardTrace` (0E58), same
  file: `DQ.map (trace)` is an isomorphism for any coherator `DQ`.
- (ii): `AlgebraicGeometry.Space.coheratorPushforwardSheafHomIso`,
  `isIso_coherator_counit_pushforward_sheafHom` and `isIso_coherator_counit_sheafHom_pushforward`
  (0GG4), in `.../Spaces/DualityPushforwardTraceCriterion.lean`, tier `full`.
- Lemma 2.11 in the library: `qcHomIso`, `qcHomIsoSheafHomObj`, and related, tagged
  `lem:internal_hom` in `FourierMukai/AlgebraicSpace/InternalHom/Discharge.lean`.
- (iv): `Stacks.Duality.AffineLine.uncoheratedTrace_example` (0GEU), in
  `StacksFrontier/AlgebraicGeometry/Duality/AffineLineUncoheratedTrace.lean`, **not built**.  It is
  for **schemes** (`Spec R`, the affine line, on Zariski sheaves), in corrected form.  AxiomMath
  notes that 0GEU as printed is false for a field, and holds for `R = ℤ`
  (`uncoheratedTrace_example_int`).
- In short: (iii) is proved, up to the identification (ii); (iv) only as a scheme/Zariski variant.

#### 3. What is missing
- The assembly of (ii) and (iii) for (B): rewrite `DQ(Rf_*ℝHom)` and `DQ(ℝHom)` as
  `Rf_*𝐑Hom` and `𝐑Hom` via 0GG4 and Lemma 2.11.  ~40–80 lines.
- (iv) over algebraic spaces: a qcqs `f` (the affine line over `Spec ℤ`), with `L = 𝒪`,
  `K = 𝒪`, for which `smallEtalePushforwardTrace` is not an isomorphism.
  - Either redo AxiomMath's 0GEU argument on the small étale site: the target is
    `∏_{n≥0} 𝒪_Y`, which is not quasi-coherent, while the source is in `D_qc`.
  - Or transport the scheme example through a Zariski/étale comparison of `D_qc` for schemes.
- **Flag:** "not an isomorphism in general" must be read as "there exist `f`, `L`, `K` for which
  it is not".  The source (Stacks 0GEU) is itself false for some rings, as AxiomMath records.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
- ~40–80 lines for (ii) and (iii).
- ~400–800 lines for (iv) over algebraic spaces.

#### 6. Category
Substantial (third tier).

---

### 2.17 (Example 2.17)

#### 1. Printed statement
Let `A = k[ε]/(ε²)` and `i : Spec k → Spec A`.  The example claims:
- `1_{Spec A}` is flat and of finite presentation, `k` is pseudo-coherent, and `A` is perfect
  relative to `Spec A`;
- `RHom_A(k, A) ≅ k`;
- `H^{-j}(Li^*RHom_A(k, A)) ≅ k` for all `j ≥ 0`;
- `H^{-1}(RHom_k(Li^*k, Li^*A)) = 0`.

**Main claim:** the base change map `Li^*RHom_A(k, A) → RHom_k(Li^*k, Li^*A)` (the map `ρ` of
Lemma 2.16) is **not** an isomorphism.

This is a genuine counterexample, showing that Lemma 2.16's hypotheses are needed: `k` is not
perfect, and `i` is not of finite tor-dimension.  The statement looks correct.

#### 2. Existing declarations
- The map `ρ`: `RelativeFM.Spaces.qcHomPullbackMap`
  (`FourierMukai/AlgebraicSpace/InternalHom/Pullback.lean`, third tier).
- The positive cases:
  - `RelativeFM.SpacesVerified.isIso_qcHomPullbackMap_coheratorAdj_of_perf_unconditional`
    (Lemma 2.16 (1)), in `FourierMukai/AlgebraicSpace/InternalHom/Discharge.lean`;
  - `isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent_unconditional` (Lemma 2.16 (2)), in
    `.../InternalHom/PullbackDischarge.lean`.
- "Perfect relative to `Spec A`" is Stacks' notion: AxiomMath's `IsPerfectRelativeTo` (0DKN),
  which the library does not use.
- No counterexample exists.  Ring-level derived tensor and Hom are in AxiomMath
  (`Homology/TorAmplitude`, `Homology/Perfect`); Mathlib has `Ext` but no derived tensor.
- In short: none for the main claim.

#### 3. What is missing
- A dual-numbers computation: the 2-periodic free resolution of `k` over `A`, `Ext`/`Tor` in each
  degree, and `RHom_A(k, A) ≅ k`.
- Its transport to the étale-site `D_qc(Spec A)` and `D_qc(Spec k)`, via the comparison of
  affine `D_qc` with `D(R)`.
- The identification of `qcHomPullbackMap i` on these objects.
- The final step: compare `H^{-1}` of the two sides and conclude that the map is not an
  isomorphism.
- The side claims (flatness, pseudo-coherence, relative perfectness) are short.
- A ring-level statement alone (in `D(ModuleCat A)`) would not imply the printed sheaf statement
  without the affine comparison.

#### 4. Tier needed
Third tier (the `ρ` map and its API are in `FourierMukaiFull`).

#### 5. Size estimate
~400–700 lines.

#### 6. Category
Substantial (third tier).

---

### rem:FMP_is_equivalence_relation (Remark 2.27)

#### 1. Printed statement
Let `S` be Noetherian.  Fourier–Mukai `S`-partnership (there is a bounded pseudo-coherent `K` with
`Φ_K : D_qc(Y₁) → D_qc(Y₂)` an equivalence) is an equivalence relation on proper flat morphisms of
Noetherian algebraic spaces over `S`:
- **reflexive**: `K = RΔ_*𝒪_Y`;
- **symmetric**: the right adjoint `Φ_{K^r}` is an equivalence, and `K^r ∈ D^b_coh`;
- **transitive**: `K₂ ⋆ K₁` is pseudo-coherent, `Φ_{K₂⋆K₁} ≅ Φ_{K₂}Φ_{K₁}`, and Remark 6.3 makes
  it bounded.

These are genuine assertions.

#### 2. Existing declarations
- Definition: `RelativeFM.Spaces.Openness.AreFourierMukaiPartners`
  (`FourierMukai/Openness/Partners.lean`, third tier).  Only base change is proved
  (`areFourierMukaiPartners_baseChange`, `..._unconditional`).
- Reflexive:
  - `RelativeFM.SpacesVerified.nonempty_transformOver_diagKernel_iso` (Lemma 2.25), in
    `FourierMukai/IntegralTransform/Kernels/Discharge.lean`;
  - `RelativeFM.Spaces.Properness.dbCoh_push_of_isProper`
    (`FourierMukai/BaseChange/Properness/PreservesPerfect.lean`), or
    `RelativeFM.Spaces.Dbcoh.dbCoh_push_of_isProper`
    (`FourierMukai/BaseChange/BoundedCoherent/Coherent.lean`);
  - `RelativeFM.Spaces.Elliptic.isProperHom_diagonal` and `dbCoh_structureObj`
    (`FourierMukai/Examples/EllipticFibration/Coherence.lean`).  Its `dbCoh_diagCone` already
    proves `RΔ_*𝒪 ∈ D^b_coh` inline.
- Transitive:
  - `RelativeFM.SpacesVerified.nonempty_transformOver_comp_iso_convolution` (Lemma 2.26);
  - `Kernels.convolution` (`FourierMukai/IntegralTransform/Kernels/Convolution.lean`);
  - pseudo-coherence: `RelativeFM.SpacesVerified.pseudoCoherentPullback` (08H4),
    `RelativeFM.Spaces.Dbcoh.isPseudoCoherent_tensorObj` (09J9 (2) on Noetherian spaces), and
    `RelativeFM.SpacesVerified.properPushforwardMinusCoh`
    (`FourierMukai/Openness/RelativelyPerfectFreeQcDischarge.lean`);
  - boundedness, i.e. Remark 6.3 (itself open): combine
    `RelativeFM.SpacesVerified.isRelPerfOver_of_isEquivalenceOn_dqc_unconditional` (Remark 2.7,
    case `D_qc`) with `RelativeFM.SpacesVerified.dbqc_of_isRelativelyPerfect_unconditional`
    (Remark 4.2 (1)).
- Symmetric:
  - `RelativeFM.SpacesVerified.BaseChangeAdjoints.exists_adjunction_rightAdjointKernel`
    (Proposition 9.3 (1), which gives `Φ_K ⊣ Φ_{K^r}` and `K^r ∈ D^b_coh`), in
    `FourierMukai/BaseChange/Adjoints/AdjointKernelDischarge.lean`;
  - `isRelPerfOver_of_isEquivalenceOn_dqc_unconditional` (gives the relative perfectness that
    hypothesis needs);
  - `RelativeFM.Spaces.Openness.spanTransformIso` (`FourierMukai/Openness/IsoTransport.lean`), to
    turn the span transform on `Y₁ ×_S Y₂` into `transformOver f₂ f₁` on `Y₂ ×_S Y₁` along the swap.
- In short: every ingredient exists; the three statements do not.

#### 3. What is missing
- Three theorems: `areFourierMukaiPartners_refl`, `_symm` and `_trans`, under the hypotheses
  `S'` Noetherian, `Y_i` Noetherian, `f_i` proper flat.
- Remark 6.3 as a lemma (~20 lines).
- The swap transport for symmetry.
- The pseudo-coherence of the convolution, with Noetherianity of `Y₁ ×_S Y₂ ×_S Y₃`
  (`Dbcoh.isNoetherianSpace_of_isProperHom`).
- `isProperHom_diagonal` should move out of `Examples/` to a general file.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
~250–400 lines.

#### 6. Category
Substantial (third tier).

---

### rmk:topological_fact_for_stacks (Remark 3.11)

#### 1. Printed statement
A quasi-separated algebraic space is decent (Stacks 03I7); a decent space has a Kolmogorov `|X|`
(03K3); a nonempty quasi-compact Kolmogorov space has a closed point (005E).  **Hence every
`p ∈ |X|` is a generalization of a closed point.**  The three cited facts are the proof; the last
sentence is the assertion.

**Flag:** the remark does not state its hypothesis on `X`.  The argument needs `X` quasi-compact
**and** quasi-separated (the context of Proposition 3.12).  For a non-quasi-compact `X` the
conclusion can fail.

#### 2. Existing declarations
- **`RelativeFM.SpacesVerified.Lemma39.exists_isClosedPt_mem_closure`**
  (`FourierMukai/Perfectness/ClosedPoints.lean`, line 506, third tier).  Its statement:
  `IsQuasiCompactSpace X → IsAbsolutelyQuasiSeparated X → ∀ q, ∃ p, IsClosedPt p ∧ p ∈ closure {q}`.
  This is exactly the printed claim.  Its docstring already says "GL26 Remark 3.11"; it is
  untagged.
- Related: `RelativeFM.Spaces.Points.exists_isClosedPt_of_isClosed`
  (`FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean`, **second tier**; Noetherian `X`).
- AxiomMath ingredients:
  - `isDecentSpace_of_isAbsolutelyQuasiSeparated` (spaces tier);
  - `t0Space_points_of_isDecentSpace` (`Spaces/Decent/Sober.lean`, spaces tier);
  - `spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated`
    (`Spaces/SpectralPoints.lean`, spaces tier).
- The existing proof uses `compactSpace_pts`.  That depends on
  `exists_specFppfOver_surjective_etale_chart` (`Spaces/Perfect/RelativelyPerfectClosedFibre.lean`,
  tier `full`), which is why the declaration is third tier.
- In short: proves it as stated.

#### 3. What is missing
- A tag `@[paper GL26 "rmk:topological_fact_for_stacks"]` and the docstring format.
- Recommended: move the theorem to `FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean`, next to
  `exists_isClosedPt_of_isClosed`, and prove it from
  `spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated` (compact and T₀).
  That puts it in the second tier and removes the forbidden namespace `Lemma39` (which carries a
  result number).

#### 4. Tier needed
Second tier suffices (as it stands it is third tier).

#### 5. Size estimate
Tag only, ~0 lines.  ~15 lines with the move to the second tier.

#### 6. Category
Tag an existing declaration.

---

### rmk:relative_perfects1 (Remark 4.2 (1))

#### 1. Printed statement
Every `f`-perfect `E ∈ D_qc(Y)` lies in `D^b_qc(Y)`.  This is a genuine (easy) assertion: take
`A = 𝒪_X`.

#### 2. Existing declarations
- **`RelativeFM.SpacesVerified.dbqc_of_isRelativelyPerfect_unconditional`**
  (`FourierMukai/RelativelyPerfect/Discharge.lean`, line 124, third tier).  Its statement is
  `IsRelativelyPerfect f E → Dbqc Y E`, for every morphism `f`.  Its docstring says
  "Remark 4.2 (1)"; it is untagged.
- It wraps `RelativeFM.Spaces.RelPerfect.dbqc_of_isRelativelyPerfect`
  (`FourierMukai/RelativelyPerfect/Bounded.lean`, line 266, third tier).  Its one premise,
  `StructureSheafQcohInput`, is proved by `structureSheafQcoh` from AxiomMath's
  `qcohDerived_singleFunctor_structureModule` (`Spaces/CompactGeneration/AffineGenerator.lean`,
  tier `full`).
- In short: proves it as stated.

#### 3. What is missing
The tag `@[paper GL26 "rmk:relative_perfects1"]` and the docstring format ("Source statement: …").

#### 4. Tier needed
Third tier (as it stands).

#### 5. Size estimate
Tag only, ~0 lines.

#### 6. Category
Tag an existing declaration.

---

### rmk:relative_perfects2 (Remark 4.2 (2))

#### 1. Printed statement
Commentary.  [ATJLSS23, 3.1] requires `E` pseudo-coherent, but Definition 4.1 does not.  "The
results of this section hold without this extra hypothesis."  Later only pseudo-coherent
relatively perfect complexes are considered.

The only mathematical content is that the results of §4 need no pseudo-coherence.  The rest is
bibliographic comparison or a statement of intent.  **Flag:** essentially commentary; it says
nothing beyond the hypotheses of the §4 results.

#### 2. Existing declarations
- `RelativeFM.Spaces.IsRelativelyPerfect` (`FourierMukai/RelativelyPerfect/Basic.lean`, tagged
  `def:relative_perf_stacks`, **second tier**) has no pseudo-coherence clause.
- None of the §4 tagged theorems in `FourierMukai/RelativelyPerfect/Discharge.lean` takes an
  `IsPseudoCoherent` hypothesis (checked):
  - `dbqc_push_of_isQuasiCompact_of_isQuasiSeparated_unconditional`;
  - `quasiAffinePushReflectsBoundedStatement_unconditional`;
  - `isRelativelyPerfect_pull_of_isQuasiAffineHom_unconditional`;
  - `isRelativelyPerfect_of_pull_of_isPullback_unconditional`;
  - `isRelativelyPerfect_of_flatLocally_unconditional`;
  - `isRelativelyPerfect_iff_etaleLocally_unconditional`.
- The comparison with ATJLSS23's notion is not asserted, and not formalized.
- In short: the content already holds.

#### 3. What is missing
- Nothing mathematical.
- A tag, for example `@[paper GL26 "rmk:relative_perfects2"]` on `IsRelativelyPerfect`, with the
  docstring noting that no pseudo-coherence is imposed and that the §4 results do not assume it.
- Alternatively, ask the orchestrator whether a pure comment is listed at all in
  `Preprints/GL26.todo`.

#### 4. Tier needed
Second tier (the definition).

#### 5. Size estimate
Tag and docstring, ~0–5 lines.

#### 6. Category
Tag an existing declaration (commentary).

---

### rmk:relative_perfects3 (Remark 4.2 (3))

#### 1. Printed statement
For `f : Y → X` a morphism of qcqs algebraic spaces and `E ∈ D_qc(Y)`:

> `E` is `f`-perfect ⇔ there is `[a, b]` with `H^j(E ⊗^L Lf^*M) = 0` for all `j ∉ [a, b]` and
> all `M ∈ Qcoh(X)`.

The printed proof:
- (⇒) The direct sum `M = ⊕ M_n` and summands of `H^j`.
- (⇐) Every `B ∈ D^b_qc(X)` is finitely built from its cohomology sheaves `H^i(B)[-i]`
  ([GVLMRP25, Lemma 2.5]), and `D^b_qc` is thick.

A genuine assertion.  **Flag (typos):**
- "for any E is f-perfect" should read "any E is f-perfect iff".
- The hypothesis of (⇒) is `f`-perfectness, written as `E ⊗ Lf^*D^b_qc(X) ⊆ D^b_qc(Y)`.

The mathematics is correct.

#### 2. Existing declarations
- `RelativeFM.Spaces.IsRelativelyPerfect` (Definition 4.1).
- Coproducts:
  - `Tag08F3Input` / `RelativeFM.SpacesVerified.tag08F3` (direct sums in `D_qc`), in
    `FourierMukai/AlgebraicSpace/Supported/Discharge.lean`;
  - `RelativeFM.SpacesVerified.preservesCoproducts_pullQc` (`Lf^*` on `D_qc` preserves
    coproducts), in `FourierMukai/Duality/TorLocus/ProjectiveCoproducts.lean`;
  - `preservesCoproducts_tensorQcBi_flip_obj` (`FourierMukai/Duality/TorLocus/SigmaFiniteTorDimension.lean`).
- Triangle closure of `D^b`: `RelativeFM.Spaces.Dbcoh.dbCoh_obj₃`, and `Perfectness.dbqc_of_iso`.
- In short: key ingredients only.  Neither direction is stated.

#### 3. What is missing
- (⇒): `H^j` commutes with coproducts in `D_qc(Y)`; a direct sum of quasi-coherent modules is
  quasi-coherent and is the coproduct of the degree-0 objects; then the summand argument.
- (⇐): a lemma "a bounded `B ∈ D_qc` lies in the triangulated (thick) envelope of
  `{H^i(B)[-i]}`", by induction on amplitude through truncation triangles.  Then the boundedness
  argument with the uniform `[a, b]`.
- [GVLMRP25] must be registered in `sources.toml` and `results/LITERATURE.md` if its Lemma 2.5 is
  formalized as such.

#### 4. Tier needed
Third tier (the coproduct API of `Duality/TorLocus`, and Stacks 06UQ/08F3, are `full`).

#### 5. Size estimate
~250–450 lines.

#### 6. Category
Substantial (third tier).

---

### rmk:relative_perfects4 (Remark 4.2 (4))

#### 1. Printed statement
"Recall" that `f` (qcqs) has finite tor-dimension if there is `[a, b]` with `H^j(Lf^*M) = 0` for
`j ∉ [a, b]` and all `M ∈ Qcoh(X)`.  The remark claims:
- (4a) `𝒪_Y` is `f`-perfect ⇔ `f` has finite tor-dimension (by (3));
- (4b) in that case every perfect complex on `Y` is `f`-perfect (Proposition 3.12);
- (4c) conversely, if every perfect complex is `f`-perfect, then `𝒪_Y` is, and so `f` has finite
  tor-dimension.

**Flag (typo):** the recalled definition prints `H^j(E ⊗^L Lf^*M)` with `E` unbound; it should be
`H^j(Lf^*M)` (that is, `E = 𝒪_Y`).

**Flag (definition):** the recalled "finite tor-dimension" is a global uniform bound.  The library
must not define a second notion (hard rule 5).  AxiomMath's
`AlgebraicGeometry.Space.HasFiniteTorDimension` is étale-local: ring maps of affine étale chart
squares have finite Tor dimension.  So (4a) needs, for qcqs `f`, the equivalence of the global
uniform bound with AxiomMath's notion; or a ruling from the maintainer that (4a) is read with the
recalled definition.

#### 2. Existing declarations
- `AlgebraicGeometry.Space.HasFiniteTorDimension`
  (`StacksFrontier/AlgebraicGeometry/Spaces/HasFiniteTorDimension.lean`, tier `full`).  It is used
  by the library, for example in `isIso_qcHomPullbackMap_of_isPseudoCoherent_unconditional`.
- (4b): `RelativeFM.SpacesVerified.hasFiniteFlatDimension_of_perf_unconditional`
  (`FourierMukai/Perfectness/Discharge.lean`, line 166, third tier) gives a perfect `P` finite
  flat dimension.  Then `P ⊗ Lf^*A ≅ P ⊗ (𝒪_Y ⊗ Lf^*A)` is bounded once `𝒪_Y` is `f`-perfect.
- (4c): trivial, since `𝒪_Y` is perfect: `QuasiPerfectRest.perf_structureObj`.
- In short: ingredients for (4b) and (4c); nothing for (4a).

#### 3. What is missing
- (4a): (3) at `E = 𝒪_Y`, plus the unitor `𝒪_Y ⊗ Lf^*M ≅ Lf^*M`.  Then the comparison of the
  uniform bound with AxiomMath's `HasFiniteTorDimension` for qcqs `f` with `Y` quasi-compact.  Use
  finitely many affine étale charts, flat base change to affine charts, and the ring-level Tor
  amplitude.
- (4b), (4c): short corollaries, ~30–60 lines given (4a).

#### 4. Tier needed
Third tier.

#### 5. Size estimate
- ~60–100 lines on top of (3), if read with the recalled definition.
- +~300–600 lines for the comparison with AxiomMath's étale-local `HasFiniteTorDimension`.

#### 6. Category
Substantial (third tier; depends on (3)).

## Survey, §5–§6

Repository: `/home/user/Formalization-Project-Orchestration` (read only; nothing built).
Tier of a FourierMukai module = the root that imports it (`FourierMukai.lean`,
`FourierMukaiSpaces.lean`, `FourierMukaiFull.lean`); tier of an AxiomMath module = column 3 of
`results/axiommath-used.tsv`.  Facts used throughout:

* `FourierMukai/RelativelyPerfect/Basic.lean` (`IsRelativelyPerfect`, `IsQuasiPerfect`, Defs 4.1
  and 5.1) is second tier, but `𝒪_X ∈ D_qc(X)` is AxiomMath's
  `StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentStructureSheaf` (tier **full**), so every
  statement below that needs `𝒪` as an object of `D_qc` (or `IsQuasiPerfect`/`IsRelativelyPerfect`
  of `𝒪`) is **third tier**.  Its unconditional form is `RelativeFM.SpacesVerified.structureSheafQcoh`
  (`FourierMukai/RelativelyQuasiPerfect/Discharge.lean:113`, third tier).
* All "`…_unconditional`" declarations cited below are in `…Discharge.lean` modules imported only
  by `FourierMukaiFull.lean` (checked one by one with grep on the three roots).
* None of the cited outside papers (Lipman–Neeman 2007, De Deyn–Lank–Manali Rahul 2025b,
  Guisado Villalgordo–Lank–Manali Rahul–Pavic 2025, Dutta–Lank–Manali Rahul 2025, Alonso
  Tarrío–Jeremías López–Sancho de Salas 2023) is registered in `sources.toml`; Nee23 is.

---

### rmk:quasi-perfect_morphisms — Remark 5.2

#### 1. Printed statement
Four sentences:
(a) *Definition/citation*: `f` is **quasi-perfect** if `Rf_*` sends perfect complexes to perfect
complexes [Lipman–Neeman 2007].
(b) *Genuine claim*: `f` is quasi-perfect iff `𝒪_Y` is `f`-quasi-perfect (Def 5.1; `f` a morphism
of qcqs spaces).  Trivial: `𝒪_Y ⊗^L P ≅ P`.
(c) *Commentary*: Def 5.1 is a relative version of this notion.
(d) *Genuine claim, cited* [DeDeyn/Lank/ManaliRahul:2025b, arXiv:2508.10845]: for proper
morphisms of Noetherian algebraic spaces, quasi-perfectness can be checked on the étale local
rings of the target, on their completions and on their (strict) Henselizations; and the locus over
which a proper morphism is quasi-perfect is open.

#### 2. Existing declarations
* No definition of a quasi-perfect *morphism* anywhere (grep of `FourierMukai/`, `StacksProject/`,
  Mathlib for `QuasiPerfect`: only the object-level `RelativeFM.Spaces.IsQuasiPerfect`,
  `FourierMukai/RelativelyPerfect/Basic.lean:59`).
* Ingredients for (b): `RelativeFM.Spaces.BoxGeneration.leftUnitIso`
  (`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/BoxProduct.lean:236`, `𝒪_X ⊗^L K ≅ K`),
  `QuasiPerfect.structureSheafQc` (`FourierMukai/RelativelyQuasiPerfect/Bounded.lean:252`) with
  `SpacesVerified.structureSheafQcoh`; `RingedSite.IsPerfect.of_iso` (AxiomMath, used e.g. in
  `FourierMukai/BaseChange/Adjoints/RelativeDualizingBaseChange.lean`).  The same pattern is
  `RelPerfect.dbqc_of_isRelativelyPerfect` (`FourierMukai/RelativelyPerfect/Bounded.lean:266`).
* Related to (d), not implying it: AxiomMath's perfect morphisms `Space.IsPerfect`
  (`StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/Perfect.lean:65`, tier full)
  and the library's `isPerfect_iff_hasFiniteTorDimension` (`FourierMukai/Duality/FiniteTorDimension.lean:159`);
  the open loci `SpacesVerified.Lemma67.isOpen_setOf_exists_represents_perf_pull`
  (`FourierMukai/Perfectness/Locus/IsOpen.lean:204`, Lemma 6.7) and
  `SpacesVerified.isOpen_relPerfLocusFst/Snd` (`FourierMukai/Openness/Locus/RelativelyPerfectDischarge.lean:117,150`,
  Prop 12.8).  The latter need `f` flat in the relevant slot, so they do not give the
  quasi-perfect locus of a non-flat proper `f`.  Nothing on étale local rings, strict
  Henselizations or completions of algebraic spaces in the library.

#### 3. What is missing
* (b): a definition `IsQuasiPerfectHom f := ∀ P, Perf Y P → Perf X ((push f).obj P)` (~10 lines,
  in `RelativelyPerfect/Basic.lean` or `RelativelyQuasiPerfect/`) and the iff (~25 lines) from
  `leftUnitIso`, `structureSheafQc`, `IsPerfect.of_iso`.
* (d): all of DLM25b: base change of `Rf_*` to `Spec 𝒪^{(sh)}_{X,x̄}`, `Spec 𝒪^h`, `Spec 𝒪^∧`;
  descent of perfectness along these (faithfully flat) maps; the local criterion; the openness.
  Large and the objects (strict Henselization of a space at a geometric point, completion) are not in
  the library; AxiomMath coverage would have to be checked separately.
* **Flag (ambiguity, ask the maintainer):** "the locus over which a proper morphism is
  quasi-perfect is open" is trivially true if the locus is defined as the union of opens `U` with
  `f|_{f⁻¹U}` quasi-perfect; the substantive reading is pointwise ("`x` such that the base change
  of `f` to `Spec 𝒪_{X,x}` (or the étale local ring) is quasi-perfect").  Which reading, and which
  of the three local rings, has to be fixed before a statement can be pinned.

#### 4. Tier needed
Third tier ((b) needs `𝒪_Y ∈ D_qc(Y)`, tier full; (d) a fortiori).

#### 5. Size estimate
(a)+(b): ~35 lines.  (d): ~1500+ lines (a paper).

#### 6. Category
**substantial** (because of (d); (b) alone would be "short", third tier).

---

### 5.5 — Remark 5.5

#### 1. Printed statement
"Lemma 5.4 (`lem:neeman2023cor5_10`) is a version of [Nee23, Corollary 5.10] for the small étale
site."  **Purely bibliographic commentary**: it asserts no new mathematics.  The cited fact,
Nee23 Cor. 5.10, is (per the remark and Lemma 5.4's label) the scheme/Zariski version of Lemma
5.4: for qcqs schemes `Y_i → S` with compact generators `P_i` of `D_qc(Y_i)`, the box product
`Lg₁^*P₁ ⊗^L Lg₂^*P₂` compactly generates `D_qc(Y₁ ×_S Y₂)`.  (The exact hypotheses of Nee23 Cor.
5.10 were not checked: the paper's text is not in the repository.)

#### 2. Existing declarations
* Lemma 5.4 itself: `RelativeFM.SpacesVerified.boxObjIsCompactGeneratorQcStatement_holds_unconditional`
  (`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/Discharge.lean:103`, tagged
  `lem:neeman2023cor5_10`), statement `Spaces.BoxGeneration.BoxObjIsCompactGeneratorQcStatement`
  (`…/BoxGeneration/BoxProduct.lean:410`); third tier.  Applied to represented spaces it proves the
  scheme case **for `D_qc` of the small étale site**.
* For the Zariski reading: AxiomMath's Stacks 071Q, `AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence`
  (in `StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleDerivedEquivalence.lean`,
  tier full).  No `@[paper Nee23 "5.10"]` tag exists (Nee23 tags in the library: 5.20, 6.2, 6.5,
  6.9, 6.10, 9.12, 11.13, 13.11).

#### 3. What is missing
If the remark is to be tagged only: nothing beyond deciding to tag Lemma 5.4's declaration with the
remark (or to record it as commentary).  If the cited Nee23 Cor. 5.10 is to be proved as stated
(Zariski `D_qc` of schemes): transport of Lemma 5.4 along 071Q, which needs the equivalence to be
compatible with `Lg^*`, `⊗^L` and compactness (~200–400 lines), plus a `@[paper Nee23 "5.10"]`
tag and a check of Nee23's exact hypotheses.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
Tag only (~0–5 lines) for the remark; ~200–400 for Nee23 Cor. 5.10 in the Zariski setting.

#### 6. Category
**tag an existing declaration** (the remark is commentary; the substantive cited fact is
"substantial" if required).  **Flag: bibliographic.**

---

### ex:relative_perfect_and_quasi_do_not_coincide — Example 5.8

#### 1. Printed statement
(a) *Genuine*: for any morphism `f : Y → Spec k` to (the spectrum of) a field, `𝒪_Y` is
`f`-perfect.  (b) *Genuine, existential*: if `f` is not proper, `𝒪_Y` need not be `f`-quasi-perfect,
i.e. there is a (qcqs, non-proper) `f : Y → Spec k` with `𝒪_Y` not `f`-quasi-perfect.  (c)
Conclusion: the two notions differ in general (∃ `f`, `E` with `E` `f`-perfect and not
`f`-quasi-perfect).

#### 2. Existing declarations
* (a), for flat `f`: `RelativeFM.Spaces.RelPerfect.dbqc_pull_of_isFlat`
  (`FourierMukai/RelativelyPerfect/Bounded.lean:207`, `Lf^*D^b_qc ⊆ D^b_qc` for flat `f`) and the
  unit isomorphisms `BoxGeneration.leftUnitIso`; the identity case is
  `RelativeFM.Spaces.RelPerfect.isRelativelyPerfect_id_unitD` (`FourierMukai/RelativelyPerfect/NonVacuity.lean:59`),
  whose proof is the template.  Flatness: `RelativeFM.Spaces.Points.isFlatHom_fieldMap`
  (`FourierMukai/AlgebraicSpace/Points/CommonRepresentative.lean:78`) only for maps between field
  spectra; nothing for an arbitrary space over `Spec k`.
* (b): nothing.  No negative statement `¬ IsQuasiPerfect …` in the library.

#### 3. What is missing
* (a): "every morphism of algebraic spaces to `Spec k` is flat" (étale charts + every module over a
  field is flat; ~40–80 lines), then `𝒪_Y ⊗^L Lf^*A ≅ Lf^*A ∈ D^b_qc` (~20 lines).
* (b): a concrete counterexample, e.g. `Y = Spec K → Spec k` for an infinite field extension (or
  `𝔸¹_k → Spec k`), and a proof that `Rf_*𝒪_Y` is not perfect: pushforward along an affine morphism
  computed on global sections, and "perfect over `Spec k` ⇒ finite-dimensional cohomology" (via
  pseudo-coherent ⇒ coherent cohomology, Stacks 08IK/08E8, and coherent over a field ⇒ finite
  dimension).  ~200–400 lines.
* A field as an algebraic space is available as `fieldSpace` (`FourierMukai/AlgebraicSpace/Points/Residual.lean:69`)
  / represented spaces.

#### 4. Tier needed
Third tier (`𝒪_Y ∈ D_qc`).

#### 5. Size estimate
~300–500 lines.

#### 6. Category
**substantial**.

---

### prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor — Proposition 5.12

#### 1. Printed statement
For `f : Y → X` a morphism of qcqs algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect, for all
`G, B ∈ D_qc(X)` the canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B → 𝐑𝓗om(E, f^×(G ⊗^L B))`, natural
in `G` and `B`, is an isomorphism.  A genuine theorem.

#### 2. Existing declarations
**Already proved and tagged (with parts)**, in `FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackDischarge.lean`
(third tier); the `@[paper GL26` attribute is split over two lines, which is why a one-line grep
for `@[paper GL26 "prop:stacky…"` misses it:
* `RelativeFM.SpacesVerified.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_unconditional`
  (line 170), tagged `"(isomorphism, natural in B)"`: for `f` with `IsQcqsHom hZ f`, `X`
  quasi-compact, coherators `adjY`, `adjX`, `E` `f`-quasi-perfect and `G ∈ D_qc(X)`, the natural
  transformation `QuasiPerfectRest.tensorComparisonQcNatTrans … f … adjY E G` (in `B`) is an
  isomorphism.
* `RelativeFM.SpacesVerified.tensorComparisonQc_naturality_left_unconditional` (line 198), tagged
  `"(naturality in G)"`.
* Underlying: `RelativeFM.Spaces.QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`
  (`FourierMukai/RelativelyQuasiPerfect/UpperShriekPullback.lean:284`); the morphism agrees with
  GL26's adjoint description by `homEquiv_symm_tensorComparison`
  (`FourierMukai/RelativelyQuasiPerfect/TensorComparison.lean:224`).
* `results/COVERAGE.md` (row Prop 5.12, status P) and `results/TAGS.md` (line 59) already list it.

These prove the printed statement up to packaging: the hypothesis `IsQcqsHom hZ f`
(`FourierMukai/Duality/Basic.lean:83`: `Y` qc, `Y` qs, `X` qs, `f` qc, `f` qs) plus `X` quasi-compact
follows from "`Y`, `X` qcqs" exactly as in the as-stated corollary of Prop 5.16,
`RelativeFM.SpacesVerified.isIso_bidualNu_of_isQuasiPerfect` (same file, line 245, using
`isQuasiCompact_of_isQuasiCompactSpace` and `isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`).

#### 3. What is missing
A corollary "as stated" with the hypotheses `Y`, `X` quasi-compact and (absolutely)
quasi-separated, deriving `IsQcqsHom`, and a part-free `@[paper GL26 "prop:…"]` tag (Prop 5.16's
pattern, which is listed "after stage 5").  Optionally bundle the two naturalities (an iso of
bifunctors), but the two tagged parts together already imply the printed statement.
**Flag (inconsistency):** `Preprints/GL26.todo` says "open" while `COVERAGE.md` says P and the tags
exist; once the corollary is added the line should be "after stage 5" like
`prop:ballard_quasi_perfect_involution`.

#### 4. Tier needed
Third tier (where the declarations are).

#### 5. Size estimate
~20–30 lines.

#### 6. Category
**short** (borderline "tag an existing declaration": the tagged statements already imply the
printed one modulo two existing lemmas).

---

### 5.17 — Remark 5.17

#### 1. Printed statement
"A variation of Proposition 5.16 (`prop:ballard_quasi_perfect_involution`) for `f^!` is proved in
Lemma 8.5 (`lem:involution_for_f_perfect`)."  **Commentary / forward reference**: its mathematical
content is Lemma 8.5 (for `f` proper between Noetherian spaces and `E` `f`-perfect
pseudo-coherent, `E → 𝐑𝓗om(𝐑𝓗om(E, f^!𝒪_X), f^!𝒪_X)` is an isomorphism).

#### 2. Existing declarations
`RelativeFM.SpacesVerified.Reflexive.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`
(`FourierMukai/Reflexivity/InvolutionDischarge.lean:139`, tagged `lem:involution_for_f_perfect`,
listed "after stage 5" in the todo): proves Lemma 8.5 as stated (and derived reflexivity).  Prop
5.16: `RelativeFM.SpacesVerified.isIso_bidualNu_of_isQuasiPerfect`
(`FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackDischarge.lean:245`).

#### 3. What is missing
Only a tag (e.g. `@[paper GL26 "5.17"]` on the Lemma 8.5 declaration) and a docstring sentence;
nothing mathematical.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
Tag only, ~0–3 lines.

#### 6. Category
**tag an existing declaration**.  **Flag: commentary** (cross-reference only).

---

### rem:pseudocoherent_kernel_inducing_equiv_is_bounded — Remark 6.3

#### 1. Printed statement
Let `f_i : Y_i → S` be proper morphisms of Noetherian algebraic spaces and `K ∈ D^-_coh(Y₁ ×_S Y₂)`.
If `Φ_K : D_qc(Y₁) → D_qc(Y₂)` is an equivalence, then `K ∈ D^b_coh(Y₁ ×_S Y₂)`.  The rest is a
proof sketch (via relative perfectness over `Y₂`, Remark 4.2 (1), 09M8, Props 5.6, 6.2), plus the
side claim "alternatively `K` is relatively perfect over `Y₁`" (via Remark 2.7, Prop 6.8).

#### 2. Existing declarations (all third tier)
* `RelativeFM.SpacesVerified.isRelPerfOver_of_isEquivalenceOn_unconditional`
  (`FourierMukai/Invariance/InducedEquivalenceDischarge.lean:102`, tagged `rem:rel_perfect_is_free`;
  statement `Spaces.Statements.IsRelPerfOverOfIsEquivalenceOnStatement`,
  `FourierMukai/Statements/Main.lean:238`): same hypotheses, its first disjunct is
  `IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)`; conclusion `K` relatively perfect over
  **both** `Y₁` and `Y₂` (so the side claim is covered).
* Remark 4.2 (1): `RelativeFM.SpacesVerified.dbqc_of_isRelativelyPerfect_unconditional`
  (`FourierMukai/RelativelyPerfect/Discharge.lean:124`): `f`-perfect ⇒ `D^b_qc`.
* Pseudo-coherence: `RelativeFM.Spaces.Properness.isPseudoCoherent_of_dminusCoh`
  (`FourierMukai/BaseChange/Properness/PerfectnessCoincide.lean:75`, Stacks 08IK) with
  `SpacesVerified.properness08IK` (`FourierMukai/BaseChange/Properness/Discharge.lean:87`).
* Noetherianity of `Y₁ ×_S Y₂`: `RelativeFM.Spaces.Dbcoh.isProperHom_snd`,
  `RelativeFM.Spaces.Dbcoh.isNoetherianSpace_of_isProperHom`
  (`FourierMukai/BaseChange/BoundedCoherent/Coherent.lean:93,97`) with
  `SpacesVerified.properNoetherian` (`FourierMukai/BaseChange/BoundedCoherent/Discharge.lean:73`).
* `DbCoh X E := Dbqc X E ∧ IsPseudoCoherent X E` (`FourierMukai/AlgebraicSpace/Categories.lean:134`).

#### 3. What is missing
One corollary: Remark 2.7 (`Or.inl`) ⇒ `IsRelPerfOverSnd` ⇒ `Dbqc` (Remark 4.2 (1)); `DminusCoh` +
Noetherian ⇒ pseudo-coherent; hence `DbCoh`.  Plus the tag.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
~25–40 lines.

#### 6. Category
**short**.

---

### 6.6 — Remark 6.6

#### 1. Printed statement
"Lemma 6.5 (`lem:perfectness_via_coherence`) implicitly appears in the proof of
[Dutta/Lank/ManaliRahul:2025, Lemma 3.4] when loc. cit. references
[AlonsoTarrio/JeremiasLopez/SanchodeSalas:2023, Theorem 2.3(3)]."  **Purely bibliographic**: a
historical statement about the proof in another paper; no mathematical assertion beyond Lemma 6.5,
and not formalizable as such.

#### 2. Existing declarations
Lemma 6.5: `RelativeFM.SpacesVerified.Lemma65.perf_iff_forall_dbCoh_tensorObj_push_residueRep`
(`FourierMukai/BaseChange/Properness/PerfectViaCoherent.lean:141`, tagged
`lem:perfectness_via_coherence`, "after stage 6" in the todo).

#### 3. What is missing
Nothing mathematical.  Either tag the Lemma 6.5 declaration with the remark, or (better) ask the
maintainer whether a purely bibliographic remark should be listed as a result at all.  The cited
results (DLM25 Lemma 3.4, ATJLSS23 Thm 2.3(3)) are not stated in the remark, so there is no
statement to formalize.

#### 4. Tier needed
Third tier (if tagged on the Lemma 6.5 declaration).

#### 5. Size estimate
Tag only, ~0–3 lines.

#### 6. Category
**tag an existing declaration**.  **Flag: purely bibliographic.**

---

### rmk:fm_cube_pullback — Remark 6.9

#### 1. Printed statement
In Setup 2.20 (`t : T → S` a morphism of Noetherian spaces, `f₁`, `f₂` proper flat, the cube of
base changes) with `t` quasi-affine: (i) `t'`, `t₁`, `t₂` are quasi-affine; (ii) every space of the
cube is Noetherian; (iii) `D_qc(Y_i)` has a compact generator `G_i`; (iv) `D_qc(Y₁ ×_S Y₂)` is
compactly generated by `Lp₁^*G₁ ⊗^L Lp₂^*G₂`; (v) `D_qc(Y₁ ×_S T)`, `D_qc(Y₂ ×_S T)`,
`D_qc(Y₁ ×_S T ×_S Y₂)` are compactly generated by `Lt₁^*G₁`, `Lt₂^*G₂`,
`L(t')^*(Lp₁^*G₁ ⊗^L Lp₂^*G₂)`.  All genuine (easy consequences).

#### 2. Existing declarations (ingredients, all present)
* Setup: `RelativeFM.SpacesVerified.IsFMCubeSetup` (`FourierMukai/BaseChange/Discharge.lean:136`,
  tagged `setup:fm_cube_pullback`) on `RelativeFM.FMCube` (`FourierMukai/Scheme/FMCube.lean`, the
  older layer; fields `isPullback_Y₁₂`, `isPullback_Y₁T`, `isPullback_Y₂T`, `isPullback₁`,
  `isPullback₂`).
* (i): AxiomMath's `IsQuasiAffineHom.of_isPullback` (Stacks 03WO), used in
  `FourierMukai/BaseChange/Adjoints/RelativeDualizingBaseChange.lean:356` and
  `FourierMukai/BaseChange/BoundedCoherent/QuasiAffineBaseChange.lean:149`.
* (ii): `Dbcoh.isProperHom_fst/snd`, `Dbcoh.isNoetherianSpace_of_isProperHom`
  (`FourierMukai/BaseChange/BoundedCoherent/Coherent.lean:88–97`) with `SpacesVerified.properNoetherian`.
* (iii): `RelativeFM.SpacesVerified.exists_isCompactGeneratorQc_unconditional`
  (`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/Discharge.lean:179`).
* (iv): Lemma 5.4, `SpacesVerified.boxObjIsCompactGeneratorQcStatement_holds_unconditional`
  (same file, line 103), stated for the chosen `pullback f₁ f₂`.
* (v): Lemma A.7 at `W = |X|`: `RelativeFM.Spaces.BaseChangeAdjoints.isCompactGeneratorQc_pullQc`
  (`FourierMukai/BaseChange/Adjoints/PullbackGenerator.lean:90`) with
  `SpacesVerified.isCompactObject_and_isPaperGenerator_pullZ_obj_of_isQuasiAffineHom_unconditional`
  (`FourierMukai/PreferredEquivalence/Discharge.lean:122`, tagged `lem:pullback_compact_generator`)
  discharging `PullbackCompactGeneratorStatement`.
* No declaration packages the remark (grep for `rmk:fm_cube_pullback` / "Remark 6.9": none).

#### 3. What is missing
A theorem (or a few) on `C : FMCube`, `IsFMCubeSetup hZ C`, `IsQuasiAffineHom C.t` collecting
(i)–(v): two applications of 03WO for `t'`; Noetherianity of the six spaces through proper base
change; transport of Lemma 5.4 from `pullback f₁ f₂` to the cube's `Y₁₂` along the canonical iso
(compact generation and `Lg^*` along an isomorphism of spaces); three applications of
`isCompactGeneratorQc_pullQc`.  Noetherian ⇒ qcqs needed for the hypotheses of these lemmas.
Note: the cube structure lives in `FourierMukai/Scheme/` (the layer to be removed); the statement
should follow whatever replaces `FMCube`.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
~100–180 lines.

#### 6. Category
**substantial** (all ingredients present; the size comes from the cube bookkeeping and the
transport of Lemma 5.4 to the cube's fibre product).

---

### ex:relative_perf_counterexample — Example 6.17

#### 1. Printed statement
`S = Spec ℤ`, `Y₁ = Y₂ = S`, `f₁ = f₂ = id`; primes `p₁ < p₂ < ⋯`; `t_n : Spec 𝔽_{p_n} → S`;
`K := 𝒪_S ⊕ ⨁_{n≥1} (t_n)_*𝒪[n] ∈ D^-_coh(S)`.  Claims: (a) `K ∈ D^-_coh(S)`; (b) for a
representative `t : Spec k → S` of `p ∉ {p_n}`, `Lt^*K ≅ 𝒪`; (c) for `p = p_n`,
`Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]`; (d) so every `Lt^*K ∈ D^b_coh(Spec k)` and is relatively perfect over
each factor `Spec k`; (e) `K` is not bounded below, hence not relatively perfect over either factor
`S` (take `A = 𝒪_S`); (f) hence the boundedness hypothesis `K ∈ D^b_coh` in Prop 6.15 (2), (3) and
Thm 6.16 cannot be dropped.  All genuine and (checked by hand) correct: `𝔽_p ⊗^L_ℤ k` is `0` if
`char k ≠ p` and `k ⊕ k[1]` if `char k = p`.  (f) is a meta-claim, formalizable as the negation of
the statements of Prop 6.15 (2)/(3) and Thm 6.16 ((3)/(3_closed)/(3_closed_some) ⇒ (1)) with
`D^b_coh` weakened to `D^-_coh`.

#### 2. Existing declarations
None for the example.  Relevant: Prop 6.15/Thm 6.16 tags in
`FourierMukai/BaseChange/BoundedCoherent/Reflecting.lean` and `QuasiAffineBaseChange.lean`;
`dbqc_of_isRelativelyPerfect_unconditional` for (e); `hZ : B.Contains (⊤_ Scheme)` provides
`Spec ℤ` in the site.  `Spec ℤ` appears only in the older layer
(`FourierMukai/Scheme/NeemanAffineSupport.lean`).  No negative statement of relative perfectness
anywhere.

#### 3. What is missing
Everything: `Spec ℤ` as an algebraic space with its closed points `Spec 𝔽_p`; the countable
coproduct `K` in `D(𝒪_S)` and its cohomology sheaves (coherence, unboundedness); `Lt^*` commuting
with coproducts; the Tor computation `L t^*(t_p)_*𝒪` for every field point `t` (classification of
field-valued points of `Spec ℤ` by characteristic); `D^b` objects over a field are relatively perfect
over `id`; then the negations of Prop 6.15 (2)/(3), Thm 6.16 without boundedness.

#### 4. Tier needed
Third tier.

#### 5. Size estimate
~500–800 lines.

#### 6. Category
**substantial** (third tier).

---

### rem:comparison_stacks_project — Remark 6.19

#### 1. Printed statement
For `f : Y → X` flat and locally of finite presentation between qcqs spaces: (a) *definition /
citation*: Stacks 0DKN (also Lieblich 2006) calls a pseudo-coherent `E ∈ D(𝒪_Y)` `X`-perfect if it
locally has finite Tor dimension as an object of `D(f⁻¹𝒪_X)`; (b) **genuine claim**: for
pseudo-coherent `E` (in `D_qc(Y)`), `X`-perfect (0DKN) ⇔ `f`-perfect (Def 4.1); proof sketch: both
notions are étale local (Thm 4.8, Stacks 0DKQ), then [GuisadoVillalgordo/Lank/ManaliRahul/Pavic:2025,
Prop. 3.1]; (c) *commentary*: Def 4.1 needs neither flatness nor pseudo-coherence; (d)
*commentary*: in the flat case Stacks 0DKT, 0DKX, 0GFK, 0GFL give alternative proofs of parts of
Thm 6.? (`thm:stacky_all_coincide`) and Thm 1.5 (`introthm:base_change`) (vague, "parts"); the paper's
proofs are independent.

#### 2. Existing declarations
* AxiomMath 0DKN: `AlgebraicGeometry.Space.IsPerfectRelativeTo`
  (`StacksFrontier/AlgebraicGeometry/Spaces/Perfect/Relative.lean:179`, tier spaces) and
  `IsPerfectRelativeToCanonical` (`…/Spaces/Perfect/RelativeSubcategory.lean:434`, tier full).
  Same ambient category as the library's `D B S hS Y` (`FourierMukai/AlgebraicSpace/Categories.lean:82`).
* AxiomMath 0DKQ: `AlgebraicGeometry.Space.isPerfectRelativeToCanonical_tfae_chartDiagram`
  (`…/Spaces/Perfect/RelativeSchemeCharts.lean:380`) — **module not in
  `results/axiommath-used.tsv`, i.e. not built by the project**; TFAE including "for every affine
  chart square, `RΓ(U, E)` is pseudo-coherent over `Γ(U)` and of finite Tor dimension over `Γ(V)`".
  0DKT `isPerfectRelativeToCanonical_smallEtaleDerivedModulePullback` (`RelativeBaseChange.lean`,
  full), 0GFK `isPerfectRelativeToCanonical_iff_isLocallyBoundedBelow`
  (`RelativeFibrewiseBoundedBelow.lean`, not built), 0DKX `isPerfect_derivedPushforward_and_isIso_baseChange`
  (`Quot/RelativeDerivedHomDualProved.lean`, not built).
* GL26 side: Thm 4.8 `RelativeFM.SpacesVerified.isRelativelyPerfect_iff_etaleLocally_unconditional`
  (`FourierMukai/RelativelyPerfect/Discharge.lean:252`).  The uniform-bound characterisation of
  Remark 4.2 (3) (needed in the affine step) is **not** formalized (`rmk:relative_perfects3` is
  "open").
* `results/AXIOMMATH_MAP.md` §A.6 records: "AxiomMath does not prove this comparison, and the
  repository does not use 0DKN."

#### 3. What is missing
The comparison (b): Remark 4.2 (3) (uniform Tor-amplitude bound against `Qcoh(X)`); the affine case
(GVLMP25 Prop. 3.1: for `R → A` flat of finite presentation and `M` pseudo-coherent over `A`,
`M ⊗^L_R N` bounded for all bounded `N` ⇔ `M` of finite Tor dimension over `R`), with the
dictionary `D_qc(Spec A) ≃ D(A)` compatible with `⊗^L` and pullback; gluing through Thm 4.8 and
0DKQ (adds the unbuilt AxiomMath module `RelativeSchemeCharts` and its closure to the build).
GVLMP25 should be registered in `sources.toml` / `LITERATURE.md`.  (c), (d) are commentary; (d)
is too vague to state ("parts of").

#### 4. Tier needed
Third tier, plus AxiomMath modules not currently built by the project
(`StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSchemeCharts`).

#### 5. Size estimate
~600–1000 lines.

#### 6. Category
**substantial** (needs the third tier and new AxiomMath modules).  **Flag:** (d) is commentary
with no precise statement.

## Survey, §7–§8

Repository: `/home/user/Formalization-Project-Orchestration`.  All names below were checked by
grep.  Tiers of FourierMukai modules are those of the root files that import them
(`FourierMukai.lean` = Mathlib alone, `FourierMukaiSpaces.lean` = second tier,
`FourierMukaiFull.lean` = third tier); tiers of AxiomMath modules come from
`results/axiommath-used.tsv`.

Two general observations first:

* **Tier anomaly.** `FourierMukai/Mates/ThetaPasting.lean`, `FourierMukai/Mates/BetaPasting.lean`
  and `FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean` import only Mathlib-tier modules
  (`CategoricalPreliminaries.Mates.BaseChange`, `CategoricalPreliminaries.Thickness`), but are
  imported by `FourierMukaiSpaces.lean`.  Their content (the abstract `PullPushData` results) fits
  the Mathlib tier; AGENTS.md ("Tiers": imported by the root of the lowest tier it fits) says they
  belong in `FourierMukai.lean`.  Several items below rely on them.
* **Mathlib already has the notion of an adjoint pair of pseudofunctors.**  Mathlib's
  `CategoryTheory.Bicategory.Adj` (`Mathlib/CategoryTheory/Bicategory/Adjunction/Adj.lean`) has
  adjunctions as 1-morphisms and conjugate pairs as 2-morphisms (`Adj.Hom₂.conjugateEquiv_τl`), so
  a pseudofunctor `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat` is exactly Lipman's adjoint pair
  `(^*, _*)` ((3.6.7)(d)(i)–(iii)), and `LocallyDiscrete S ⥤ᵖ Adj Cat` is exactly a pair
  `(_*, ^×)` in the sense of Remark 7.23(2) (1-morphisms of `Adj` point along the left adjoint).
  Mathlib's own instance: `AlgebraicGeometry.Scheme.Modules.pseudofunctor`
  (`Mathlib/AlgebraicGeometry/Modules/Sheaf.lean`).  The library's
  `RelativeFM.BaseChangeMates.PullPushData` (`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`)
  is the same data unbundled; its docstring explains why Mathlib's `Pseudofunctor ... Cat` is not
  used (the `Cat.Hom` wrappers).  Mathlib's `Adjunction.leftAdjointCompIso`,
  `leftAdjointCompIso_assoc`, `leftAdjointCompIso_comp_id`, `leftAdjointCompIso_id_comp`
  (`Mathlib/CategoryTheory/Adjunction/CompositionIso.lean`) transfer pseudofunctor structure from
  right adjoints to left adjoints by conjugation (the dual of the library's
  `FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean`).  Hard rule 5 ("Mathlib first") is relevant to items
  7.23(1)–(4).

---

### rem:mate_of_iso_needs_not_be_iso — Remark 7.5 (2)

#### 1. Printed statement
The mate of an isomorphism need not be an isomorphism: by 7.5(1) (the unit of `F ⊣ G` is the
right mate of `id_F`), any adjunction whose unit (or counit) is not invertible is a
counterexample, e.g. the free–forgetful adjunction between sets and groups.  The pointers
("Nonetheless, see Lemma 7.11"; "in the geometric setting ... see Lemmas 9.1, 7.20") are
commentary.  Genuine assertion: there exist adjunctions `adj, adj'` and an invertible `α` whose
mate is not invertible; concretely, the mate of `𝟙` for `Set ⇄ Grp` is not invertible.

#### 2. Existing declarations
* `RelativeFM.unit_isMate` (`FourierMukai/CategoricalPreliminaries/Mates/Calculus.lean`, tagged
  `rem:unit_counit_is_mate` "for functors, unit"): `mate Adjunction.id adj (𝟙 (𝟭 C ⋙ F)) =
  (𝟭 C).leftUnitor.hom ≫ adj.unit`.  Key ingredient.
* Bicategorical version `RelativeFM.Bicategorical.mateEquiv_id_eq_unit`
  (`.../Mates/Bicategory.lean`).
* Mathlib: `GrpCat.free`, `GrpCat.adj : GrpCat.free ⊣ forget GrpCat`
  (`Mathlib/Algebra/Category/Grp/Adjunctions.lean`); unit components are `FreeGroup.of`.
* No counterexample declaration exists (grep for `not_isIso` / `¬ IsIso (mate` finds none).

#### 3. What is missing
A theorem such as
`¬ IsIso (mate Adjunction.id GrpCat.adj (𝟙 (𝟭 (Type u) ⋙ GrpCat.free)))` (or an existential
`∃ ... , IsIso α ∧ ¬ IsIso (mate adj adj' α)`), proved from `unit_isMate` and the fact that
`FreeGroup.of : PEmpty → FreeGroup PEmpty` is not surjective (`1` is not in its image), so the
unit is not an isomorphism in `Type`.

#### 4. Tier
Mathlib alone (`CategoricalPreliminaries/Mates/Calculus.lean` or a small file next to it).

#### 5. Size
~30–45 lines.

#### 6. Category
**short**.

---

### 7.16 — Remark 7.16

#### 1. Printed statement
Bergh–Schnürer [Example 4.4] and Stacks 0E5D give two definitions of the `^*`-`^×` base change
map `β`; Lemma-Definition 7.15 shows they agree: description 7.15(1) (right mate of `θ⁻¹` for
`Rp_* ⊣ p^×`) is Bergh–Schnürer's definition, and description 7.15(2) made explicit is the
composite (eq:base_change_mate_formula)
`L(q')^*p^× → L(q')^*p^×Rq_*Lq^* → L(q')^*Rq'_*(p')^×Lq^* → (p')^×Lq^*` (unit of `Lq^* ⊣ Rq_*`,
`ξ⁻¹`, counit of `L(q')^* ⊣ Rq'_*`), which is exactly Stacks 0E5D and coincides with Lipman
Exercise (3.10.4)(b)'.  Genuine mathematical content: (a) the left mate of `ξ⁻¹` is that explicit
composite (formal, by Mathlib's `mateEquiv_symm_apply`); (b) the mate of `θ⁻¹` equals the
Stacks 0E5D map on `D_qc`.  "Is Bergh–Schnürer's definition" and "coincides with Lipman's
exercise" are bibliographic identifications (Lipman's description is the same composite).

#### 2. Existing declarations
* `RelativeFM.SpacesVerified.BaseChangeAdjoints.upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`
  (`FourierMukai/BaseChange/Adjoints/BetaBaseChangeMap.lean`, untagged): for a fibered square of
  qcqs algebraic spaces with `hθ : IsIso θ` and `hTor : TorIndependent ...`, `upperTimesBeta`
  (= 7.15(1), the mate of `θ⁻¹`) equals AxiomMath's
  `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap` (Stacks 0E5D,
  `StacksFrontier/AlgebraicGeometry/Spaces/DualityBaseChangeMap.lean`), which AxiomMath defines as
  `RightAdjointBaseChange.map` = exactly the composite "unit of `Lg ⊣ Rg`, inverse of
  `ξ = rightAdjointMate`, counit of `Lg' ⊣ Rg'`"
  (`StacksFrontier/CategoryTheory/Adjunction/RightAdjointBaseChange.lean`, line 101).  **Proves
  the geometric statement as printed.**
* `RelativeFM.SpacesVerified.BaseChangeAdjoints.rightAdjointBaseChange_map_eq_mateEquiv_inv`
  (`FourierMukai/BaseChange/Adjoints/UpperShriekBaseChange.lean`): the abstract form, for any four
  adjunctions: AxiomMath's 0E5D composite = `mateEquiv adjF adjF' (inv θ)` (= Bergh–Schnürer).
* Abstract, Mathlib tier: `RelativeFM.BaseChangeMates.PullPushData.betaLeftMate_eq_beta`
  (tagged `def:upper_star_upper_cross_bc` "abstract setting"); geometric
  `RelativeFM.Spaces.Mates.betaLeftMate_eq_beta_qc` (`FourierMukai/Mates/BaseChangeMorphisms.lean`,
  tagged `def:upper_star_upper_cross_bc`).
* Mathlib's `@[simps] mateEquiv` gives `mateEquiv_symm_apply`, the explicit composite for the left
  mate (`betaLeftMate`).

#### 3. What is missing
Only the tag `@[paper GL26 "7.16"]` and a docstring (number, `Source statement: …`) on
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`.  Optional polish: drop the
redundant hypothesis `hθ` (it follows from `hTor` by
`isIso_theta_of_torIndep_unconditional`, `FourierMukai/Mates/Discharge.lean`), ~10 lines; and an
abstract component formula `PullPushData.betaLeftMate_app` (~15 lines, Mathlib tier) if the
explicit composite is wanted for the abstract `PullPushData`.

#### 4. Tier
Third tier (`BetaBaseChangeMap.lean` and AxiomMath's `DualityBaseChangeMap`, tier `full`).

#### 5. Size
Tag only, ~0–10 new lines (+~15 optional abstract formula).

#### 6. Category
**tag an existing declaration** (in the third tier).

---

### rem:hor_pasting_bc1 — Remark 7.18 (1)

#### 1. Printed statement
Lemma 7.17(1) (θ pastes horizontally) is Lipman (3.7.2)(iii) and Stacks 0E47; Lemma 7.17(2)
(ξ pastes horizontally) is claimed without proof at the end of the proof of Stacks 0E5F; the
paper's proofs use the mate calculus (Lemma 7.8).  Purely bibliographic/commentary: the
mathematical content is Lemma 7.17 itself (both parts), which is already proved.

#### 2. Existing declarations
* `RelativeFM.Spaces.Mates.theta_vert_comp_qc` (7.17(1)) and
  `RelativeFM.Spaces.Mates.upperTimesXi_vert_comp` (7.17(2)) in
  `FourierMukai/Mates/BaseChangeMorphisms.lean` (tagged with the 7.17 labels).  **Prove the
  statements cited.**
* Abstract: `RelativeFM.BaseChangeMates.PullPushData.theta_vert_comp`, `xi_vert_comp`
  (`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`, Mathlib tier), proved by mates
  (Mathlib's `mateEquiv_hcomp`, `conjugateEquiv_*`), as the remark says.
* AxiomMath's 0E47 for the AxiomMath base change map:
  `Stacks.Cohomology.DerivedBaseChangePasting.derivedBaseChangeMap_horizontal`
  (`StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/BaseChangePastingOnRingedTopoi.lean`,
  tier full); `theta_eq_squareBaseChange` (`BetaBaseChangeMap.lean`) identifies the library's `θ`
  with AxiomMath's `squareBaseChange`.

#### 3. What is missing
Only tags: `@[paper GL26 "rem:hor_pasting_bc1" "(Lemma 7.17 (1), Stacks 0E47)"]` on
`theta_vert_comp_qc` and `... "(Lemma 7.17 (2), claimed in Stacks 0E5F)"` on
`upperTimesXi_vert_comp`, with docstring paragraphs.  (Check that `scripts/tags.py` accepts two
GL26 tags on one declaration; `Double.lean` already carries a GL26 and a KS74 tag on one.)

#### 4. Tier
Third tier for the geometric declarations (`BaseChangeMorphisms.lean`); Mathlib alone if the
abstract declarations are tagged instead.

#### 5. Size
Tag only, ~0 new lines.

#### 6. Category
**tag an existing declaration** (purely bibliographic remark).

---

### rem:hor_pasting_bc2 — Remark 7.18 (2)

#### 1. Printed statement
The analogue of Lemma 7.17(1) for *vertical* pasting of fibered squares holds (Stacks 0E46,
Lipman (3.7.2)(ii)): for squares stacked along `p₁, p₂` the base change map `θ` of the composite
square is `(Rp'₂_* θ_s) ∘ (θ_t Rp₁_*)` under the identifications `R(p₁≫p₂)_* ≅ Rp₂_*Rp₁_*`.
A genuine assertion (stated, not proved, in the paper).

#### 2. Existing declarations
* `RelativeFM.BaseChangeMates.PullPushData.theta_horiz_comp` (with `theta_horiz_comp_app`,
  `isIso_theta_horiz_comp`) in `FourierMukai/Mates/ThetaPasting.lean`: exactly this statement for
  any `PullPushData` and any commutative squares (more general than fibered); its docstring
  already says "GL26 Remark `rem:hor_pasting_bc2`", but it carries no tag.  Used in
  `FourierMukai/Mates/TorConverse.lean` at `dqcPullPushData`.  **Proves the statement in the
  abstract setting**; the printed statement is its instance at
  `RelativeFM.Spaces.Mates.dqcPullPushData` (= `pullPushDataQc`, Lemma 2.13).
* AxiomMath 0E46: `Stacks.Cohomology.DerivedBaseChangePasting.derivedBaseChangeMap_comp`
  (`.../BaseChangePastingOnRingedTopoi.lean` and
  `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangePasting.lean`, tier
  full); `derivedBaseChangeMapOfTwoIso_vertical` (`BaseChangeVerticalPastingOfToposHom.lean`, not
  in `axiommath-used.tsv`, i.e. not built by the project).

#### 3. What is missing
Following the pattern of Lemma 7.17: tag `PullPushData.theta_horiz_comp` with
`@[paper GL26 "rem:hor_pasting_bc2" "abstract setting"]` and add the geometric instance
`theta_horiz_comp_qc` next to `theta_vert_comp_qc` in `FourierMukai/Mates/BaseChangeMorphisms.lean`
(one-line proof `(dqcPullPushData hZ).theta_horiz_comp s t`, ~20 lines with the statement),
tagged `rem:hor_pasting_bc2`.  (If tagging the abstract theorem alone is accepted, nothing new.)

#### 4. Tier
Abstract result: Mathlib alone in content (but its module is rooted in `FourierMukaiSpaces.lean`,
see the anomaly above).  Geometric instance: third tier (`dqcPullPushData` is in
`FourierMukai/Mates/Qcqs.lean`, imported by `FourierMukaiFull.lean`).

#### 5. Size
Tag + ~20 lines.

#### 6. Category
**tag an existing declaration** (plus a ~20-line geometric instance in the third tier).

---

### rem:hor_pasting_beta1 — Remark 7.22 (1)

#### 1. Printed statement
Lemma 7.21(2) (the `^*`-`^×` map `β` pastes horizontally) is the compatibility proven in Stacks
0E5F, whose proof strategy is the paper's second proof; the paper's proof makes the mate
operations explicit.  Purely bibliographic/commentary; the content is Lemma 7.21(2).

#### 2. Existing declarations
* `RelativeFM.SpacesVerified.beta_vert_comp_qc_unconditional` (`FourierMukai/Mates/Discharge.lean`,
  tagged `lem:upper_star_upper_cross_pastes_horizontally` "for squares with invertible θ"), from
  `RelativeFM.Spaces.Mates.beta_vert_comp_qc` (`FourierMukai/Mates/BaseChange.lean`) and the
  abstract `RelativeFM.BaseChangeMates.PullPushData.beta_vert_comp`
  (`FourierMukai/Mates/BetaPasting.lean`).  For fibered tor-independent squares θ is invertible
  (`isIso_theta_of_torIndep_unconditional`), so this is 7.21(2).
* AxiomMath 0E5F for the 0E5D map:
  `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap_horizontal`
  (`StacksFrontier/AlgebraicGeometry/Spaces/DualityBaseChangeMap.lean`, tier full); by
  `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap` the two maps agree.

#### 3. What is missing
Only a tag `@[paper GL26 "rem:hor_pasting_beta1"]` (with a docstring citing Stacks 0E5F) on
`beta_vert_comp_qc_unconditional`.

#### 4. Tier
Third tier (Mathlib alone if the abstract `PullPushData.beta_vert_comp` is tagged).

#### 5. Size
Tag only, ~0 new lines.

#### 6. Category
**tag an existing declaration** (purely bibliographic remark).

---

### rem:hor_pasting_beta2 — Remark 7.22 (2)

#### 1. Printed statement
The analogue of Lemma 7.21(2) for *vertical* pasting of fibered (tor-independent) squares holds
(Stacks 0E5E): for squares stacked along `p₁, p₂`, `β` of the composite square is the composite
of the two `β`s, under `(p₁≫p₂)^× ≅ p₁^× p₂^×` (the conjugate of `R(p₁≫p₂)_* ≅ Rp₂_*Rp₁_*`).  A
genuine assertion (cited, not proved).

#### 2. Existing declarations
* AxiomMath 0E5E: `AlgebraicGeometry.Space.quasicoherentDerivedRightAdjointBaseChangeMap_vertical`
  (`StacksFrontier/AlgebraicGeometry/Spaces/DualityBaseChangeMap.lean`, tier full): exactly the
  statement for the 0E5D map, with the composite right adjoints identified by
  `RightAdjointBaseChange.rightAdjointCompIso` of `quasicoherentDerivedPushforwardCompIso`.
  **Proves the statement as printed (for AxiomMath's map), but is not a library declaration.**
* `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap` (`BetaBaseChangeMap.lean`)
  identifies the library's `β` (`upperTimesBeta`) with the 0E5D map.
* Abstract ingredients: `PullPushData.theta_horiz_comp` (`ThetaPasting.lean`),
  `PullPushData.beta_vert_comp` (horizontal only, `BetaPasting.lean`), Mathlib's
  `mateEquiv_vcomp`, `mateEquiv_hcomp`, `conjugateEquiv_*`.  No `beta_horiz_comp` exists.

#### 3. What is missing
A library theorem carrying the tag.  Two routes:
* (a) abstract `PullPushData.beta_horiz_comp` (Mathlib tier): β is the right mate of θ⁻¹
  (7.15(1)); invert `theta_horiz_comp`; mates commute with the pasting in this direction
  (Mathlib's `mateEquiv_vcomp`, the library's `mateEquiv_whisker`); the right adjoint of
  `Rp₂_*Rp₁_*` is identified with `(p₁≫p₂)^×` by the conjugate of `pushComp` (Mathlib
  `conjugateEquiv_comp`, `Adjunction.comp`).  ~100–150 lines, plus a ~25-line instance at
  `dqcPullPushData`/`upperTimesAdj` in the third tier.
* (b) restate 0E5E for `upperTimesBeta` in the third tier by rewriting with
  `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`; requires identifying the
  library's composite-right-adjoint iso (conjugate of `dqcPullPushData.pushComp`, defined in
  `FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean` as a conjugate) with AxiomMath's
  `rightAdjointCompIso`/`quasicoherentDerivedPushforwardCompIso`; ~50–90 lines.

#### 4. Tier
Route (a): Mathlib alone for the abstract theorem, third tier for the instance on `D_qc`.
Route (b): third tier.

#### 5. Size
~120–180 lines (a) or ~50–90 (b).

#### 6. Category
**substantial** (route (a)); route (b) is shorter but **needs the third tier**.

---

### rem:abstract_nonsense_for_base_change1 — Remark 7.23 (1)

#### 1. Printed statement
For a category `S`, a pair `(^*, _*)` of a contravariant and a covariant pseudofunctor is
*adjoint* if Lipman (3.6.7)(d) holds; and (3.6.7)(d)(iii) "just means" that the isomorphisms
`f^*g^* → (gf)^*` and `(gf)_* → g_*f_*` are conjugate, because Lipman's diagrams (3.6.2) and
(3.6.2)^op are conditions (3) (unit square) and (2) (counit square) of Lemma 7.4
(`lem:morph_adj`).  A definition plus one genuine assertion: Lipman's (iii) ⇔ conjugacy.
(Lipman (3.6.7)(d)(iv),(v), the monoidal and Δ refinements, are item (5), not in this group.)

#### 2. Existing declarations
* `RelativeFM.BaseChangeMates.PullPushData` (`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`):
  exactly (3.6.7)(d)(i)–(iii) in the conjugacy form (fields `adj`, `conj_comp`, `conj_id`; its
  docstrings cite Lipman (3.6.2)).  Builder `RelativeFM.BaseChangeMates.PullPseudofunctor.toPullPushData`
  (`FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean`).
* Mathlib: `Pseudofunctor (LocallyDiscrete Sᵒᵖ) (Adj Cat)` is the same notion (see the general
  observation above).
* Lemma 7.4 (2),(3): `RelativeFM.mate_eq_tfae`, `RelativeFM.mate_eq_iff_counitSquare`,
  `mate_eq_iff_unitSquare` (`.../Mates/Calculus.lean`, `CounitSquare`/`UnitSquare` in
  `FourierMukai/CategoricalPreliminaries/Defs.lean`); bicategorical
  `RelativeFM.Bicategorical.mateEquiv_eq_tfae`.  Mathlib: `unit_conjugateEquiv`,
  `conjugateEquiv_counit` (`Mathlib/CategoryTheory/Adjunction/Mates.lean`).
* No declaration states "Lipman's diagram (3.6.2) commutes ⇔ `conj_comp`".

#### 3. What is missing
A lemma (in `CategoricalPreliminaries/Mates/BaseChange.lean`): for pseudofunctor data with
adjunctions, `conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom =
(pushComp f g).inv` ⇔ the unit form of (3.6.2) ⇔ the counit form (3.6.2)^op (and the same for
`pullId`/`pushId`), as `List.TFAE`, from Lemma 7.4 specialized to conjugates (identity vertical
functors) or directly from Mathlib's `unit_conjugateEquiv`/`conjugateEquiv_counit`; then tag
`PullPushData` (definition part) and this lemma.  Lipman's exact diagram (3.6.2) has to be
transcribed from Lipman's Notes (not in the repository; `sources.toml` should register it if not
already).  Optionally a bridge `PullPushData S ≃ (LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat)` to honour
"Mathlib first" (~100–150 lines, not required).

#### 4. Tier
Mathlib alone.

#### 5. Size
~40–70 lines (tag on `PullPushData` + TFAE lemma).

#### 6. Category
**short**.

---

### rem:abstract_nonsense_for_base_change2 — Remark 7.23 (2)

#### 1. Printed statement
Definition: a pair `(_*, ^×)` of a covariant and a contravariant pseudofunctor on `S` is adjoint
if (i) `X_* = X^×` for all `X`; (ii) for each `f`, `f_* ⊣ f^×` (bifunctorial Hom-isomorphisms);
(iii) the isomorphisms `(gf)_* → g_*f_*` and `f^×g^× → (gf)^×` are conjugate.  A definition; no
assertion beyond it.
The Hom-isomorphism is `Hom_{Y_*}(f_*C, D) ≅ Hom_{X^×}(C, f^×D)` for `C ∈ X_*`, `D ∈ Y^×`.

#### 2. Existing declarations
* None as a structure.  The abstract §7.2 setting deliberately takes the right adjoints `f^×` as
  arguments (`PullPushData.xi`, `beta`, `xi_vert_comp`), not as a pseudofunctor.
* Mathlib: `Pseudofunctor (LocallyDiscrete S) (Adj Cat)` is exactly this notion (left adjoints
  `f_*` covariant, right adjoints `f^×` contravariant, structure 2-cells conjugate pairs).
* Equivalently, by Mathlib's `Adjunction.op` (`F ⊣ G → G.op ⊣ F.op`), an adjoint pair in sense (2)
  is a `PullPushData S` with `obj X := (X^×)ᵒᵖ`, `pull f := (f^×).op`, `push f := (f_*).op` (this
  is half of the duality of item (4)); Mathlib lacks a lemma relating `conjugateEquiv` and `op`.

#### 3. What is missing
A definition of the notion: either a structure `PushCrossData S` (mirroring the fields of
`PullPushData`: values, `pushComp`, `crossComp`, unit isomorphisms, the pseudofunctor axioms,
`adj f : push f ⊣ cross f`, conjugacy), ~70–100 lines, or (Mathlib first) an abbreviation for
`LocallyDiscrete S ⥤ᵖ Adj Cat` with API, ~30–60 lines, or via `op` and `PullPushData` plus a
`conjugateEquiv`/`op` lemma (~40–60 lines).  A non-vacuity example (constant data, as
`constPullPushData`).

#### 4. Tier
Mathlib alone.

#### 5. Size
~50–100 lines.

#### 6. Category
**short** to **substantial** depending on the encoding; ~80 lines is the honest estimate
(**substantial** if a full unbundled structure is written).

---

### rem:abstract_nonsense_for_base_change3 — Remark 7.23 (3)

#### 1. Printed statement
Definition: an *adjoint triple of pseudofunctors* `(^*, _*, ^×)` on `S`: `^*`, `^×`
contravariant, `_*` covariant, `(^*, _*)` adjoint in sense (1) and `(_*, ^×)` in sense (2).
**Theorem (existence and uniqueness)**: given a contravariant `^*` *or* a covariant `_*`
pseudofunctor on `S` and, for each `f`, a fixed adjoint triple `f^* ⊣ f_* ⊣ f^×`, the data extend
uniquely to an adjoint triple of pseudofunctors (Lipman (3.6.8.1) and its dual).  **Instances**:
`D_qc` of quasi-compact separated schemes (Lipman (3.10)) and of quasi-compact quasi-separated
algebraic spaces (Lemma 2.13).  Genuine assertions: the existence/uniqueness theorem and the two
instances (the scheme instance is a cited fact).

#### 2. Existing declarations
* Existence of the `_*` structure from `^*`: `RelativeFM.BaseChangeMates.PullPseudofunctor`,
  `PullPseudofunctor.toPullPushData`, `PullPseudofunctor.push_assoc`, `push_id_comp`,
  `push_comp_id` (`FourierMukai/CategoricalPreliminaries/Mates/PullPseudofunctor.lean`; Mathlib-only content, rooted in the
  second tier): defines the push structure isomorphisms as conjugates and proves coherence.
  This is Lipman (3.6.8.1) for one pair.
* Mathlib: `Adjunction.leftAdjointCompIso`, `leftAdjointIdIso`, `leftAdjointCompIso_assoc`,
  `leftAdjointCompIso_comp_id`, `leftAdjointCompIso_id_comp`
  (`Mathlib/CategoryTheory/Adjunction/CompositionIso.lean`): the other direction (structure of
  left adjoints from that of right adjoints), i.e. the dual builder.
* Instance ingredients on qcqs spaces: `RelativeFM.SpacesVerified.pullPushDataQc`
  (`FourierMukai/BaseChange/MorphismOfAdjointsDischarge.lean`, tagged
  `lem:spacey_Lipman_Hashimoto` "(adjoint pair of pseudofunctors)") = `dqcPullPushData`
  (`FourierMukai/Mates/Qcqs.lean`); right adjoints `RelativeFM.Spaces.Mates.upperTimesAdj`
  (`Mates/Qcqs.lean`, Stacks 0E55 via AxiomMath) for every morphism of `Sp`.
* Uniqueness: immediate from bijectivity of Mathlib's `conjugateEquiv` /
  `conjugateIsoEquiv`, but not stated anywhere.
* No adjoint-triple structure exists.

#### 3. What is missing
* the structure "adjoint triple of pseudofunctors" (on top of items (1),(2)), ~40 lines;
* existence from `^*`: `toPullPushData` (exists) plus the `^×` structure as conjugate of `_*`'s
  (a second application of the same construction to `push ⊣ cross`, or a generic
  "right-adjoint pseudofunctor from left-adjoint pseudofunctor" builder; ~150–200 lines if
  OfPull's proof is generalized/duplicated);
* existence from `_*`: the `^*` structure from Mathlib's `leftAdjointCompIso` API and the `^×`
  structure as above, ~80–120 lines;
* uniqueness: the structure isomorphisms of the other two pseudofunctors are forced by the
  conjugacy conditions, ~30–50 lines;
* instance for qcqs algebraic spaces: `dqcPullPushData` with `upperTimesAdj`, ~40–80 lines (third
  tier);
* instance for quasi-compact separated schemes (Lipman (3.10)): a cited fact; either via schemes
  as algebraic spaces or AxiomMath's derived categories of schemes; the older layer
  `FourierMukai/Scheme/` is being removed.  Needs a decision by the orchestrator/maintainer.

#### 4. Tier
Definition, existence, uniqueness: Mathlib alone.  Instances: third tier.

#### 5. Size
~300–500 lines in total (~250–400 Mathlib tier, ~50–100 third tier).

#### 6. Category
**substantial** (instance part **needs the third tier**).

---

### rem:abstract_nonsense_for_base_change4 — Remark 7.23 (4)

#### 1. Printed statement
Duality principle for adjoint triples: from an adjoint triple `(^*, _*, ^×)` on `S` define
`(^⋆, _⋆, ^+)` on `S` by `X^⋆ := (X^×)^op`, `X_⋆ := (X_*)^op`, `X^+ := (X^*)^op`,
`f^⋆ := (f^×)^op`, `f_⋆ := (f_*)^op`, `f^+ := (f^*)^op`; this is again an adjoint triple of
pseudofunctors.  Then the italic meta-principle: every diagram built from the data of adjoint
triples has a dual diagram (swap `^*` and `^×`, keep `_*`, reverse arrows).  Genuine assertion:
the dual data form an adjoint triple (adjunctions from Mathlib's `Adjunction.op`:
`f_* ⊣ f^×` gives `(f^×)^op ⊣ (f_*)^op`, `f^* ⊣ f_*` gives `(f_*)^op ⊣ (f^*)^op`; the
pseudofunctor structures are the `op` of the old ones; conjugacy is preserved by `op`).  The
italic sentence is a **meta-statement** with no single Lean rendering; its usable content is
the dual construction (and, optionally, that dualizing twice gives back the triple), and its
consequences are item (6).

#### 2. Existing declarations
* None for triples.  Mathlib: `CategoryTheory.Adjunction.op`
  (`Mathlib/CategoryTheory/Adjunction/Opposites.lean`); no Mathlib lemma relating
  `conjugateEquiv`/`mateEquiv` with `op` (grep finds none).
* The library proves 7.17(2) by conjugation, not by duality (`PullPushData.xi_vert_comp`).

#### 3. What is missing
The construction `AdjointTriple.dual` with the proof that it is an adjoint triple (pseudofunctor
axioms of the `op` data, adjunctions by `Adjunction.op`, conjugacy via a new lemma
"`conjugateEquiv` commutes with `op`", ~30 lines), the involutivity `dual (dual T) ≅ T`
(optional), a docstring rendering the meta-principle as what the construction gives.  Depends on
item (3)'s structure.

#### 4. Tier
Mathlib alone.

#### 5. Size
~120–200 lines (on top of item (3)).

#### 6. Category
**substantial**.  Flag: the italic "each diagram ... dual diagram" is a meta-principle, not a
statement; the formal content is the construction.

---

### rem:abstract_nonsense_for_base_change6 — Remark 7.23 (6)

#### 1. Printed statement
For an adjoint triple of pseudofunctors, Definitions 7.13, 7.14, 7.15 (`θ`, `ξ`, `β`) make
sense; under the duality of (4), `θ_□` and `ξ_□` are swapped and `β_□` is self-dual; the proof of
Lemma 7.17(1) works verbatim, hence by duality Lemma 7.17(2) holds in this generality; the proof
of Lemma 7.21(2) also works verbatim.  Genuine assertions: (a) θ, ξ, β are defined for any
adjoint triple; (b) dual θ = ξ and dual ξ = θ, β self-dual; (c) Lemmas 7.17(1),(2) and 7.21(2)
hold for any adjoint triple.
**Precision needed for (b)**: unwinding the definitions, the dual of `θ_□` (in the opposite
categories) is `ξ` of the *transposed* square (roles of `p, p'` and `q, q'` exchanged; Mathlib's
`CommSq.flip`), and likewise the dual of `β_□` is `β` of the transposed square; "swapped" and
"self-dual" hold up to this transposition.  Worth confirming the intended reading with the
maintainer (AGENTS.md principle 3).

#### 2. Existing declarations
* (a) and (c) exist in the abstract setting, in a more general form (only `PullPushData` plus
  right adjoints as arguments, no pseudofunctor structure on `^×` needed):
  `RelativeFM.BaseChangeMates.PullPushData.theta`, `xi`, `beta`, `thetaLeftMate_eq_theta`,
  `betaLeftMate_eq_beta`, `theta_vert_comp` (7.17(1)), `xi_vert_comp` (7.17(2)) in
  `FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean` (tagged "abstract setting"), and
  `PullPushData.beta_vert_comp` (7.21(2)) in `FourierMukai/Mates/BetaPasting.lean`.  These imply
  (c) for any adjoint triple (apply to its `(^*,_*)` part and the adjunctions `f_* ⊣ f^×`).
* (b): nothing.

#### 3. What is missing
* the duality lemmas: `theta` of the dual triple at the transposed square equals `(xi)ᵒᵖ`-style
  transport of `ξ_□`, and vice versa; `beta` of the dual triple at the transposed square equals
  the `op` of `β_□`.  Needs item (4)'s `dual` and a `mateEquiv`/`conjugateEquiv`-vs-`op` lemma;
  ~80–150 lines;
* tag(s) for (c): could be the existing abstract theorems with a part string (they carry the 7.17
  / 7.21 "abstract setting" tags already), or thin corollaries stated for adjoint triples (~30
  lines).

#### 4. Tier
Mathlib alone.

#### 5. Size
~100–180 lines (after items (3),(4)).

#### 6. Category
**substantial** (the pasting claims (c) are essentially "tag an existing declaration"; the
duality swap (b) is new and depends on items (3)–(4)).

---

### 8.2 — Remark 8.2

#### 1. Printed statement
Definition 8.1 is an analogue of Avramov–Iyengar–Lipman, Definition 1.3.1 (bibliographic), and
the canonical morphism `E → R𝓗om(R𝓗om(E, A), A)` is the image of `id_{R𝓗om(E,A)}` under
`Hom(R𝓗om(E,A), R𝓗om(E,A)) ≅ Hom(R𝓗om(E,A) ⊗^L E, A) ≅ Hom(E ⊗^L R𝓗om(E,A), A) ≅
Hom(E, R𝓗om(R𝓗om(E,A), A))`.  Content: the description (definition) of the canonical morphism.

#### 2. Existing declarations
* `RelativeFM.Spaces.Reflexive.reflexMap` (`FourierMukai/Reflexivity/Basic.lean`): defined as
  `(tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A ((braid E (sheafHomObj E A)).hom ≫
  evalMap E A)` with `evalMap E A := (tensorSheafHomAdj E).counit.app A`; its docstring and the
  module docstring quote exactly the paper's chain of adjunctions.  The first bijection applied
  to `𝟙` is the counit (`Adjunction.homEquiv_counit`), so `reflexMap` **is** the printed
  morphism, up to that one-line identification.  `homEquiv_symm_reflexMap` gives the transpose.
  `IsDerivedReflexive` (tagged `def:homologically_reflexive`) uses it.

#### 3. What is missing
The tag `@[paper GL26 "8.2"]` on `reflexMap` with a docstring (`Source statement: …`); optionally
a lemma `reflexMap_eq` stating `reflexMap E A = homEquiv₃ (braid ≫ (homEquiv₁).symm (𝟙 _))`
literally (the composite of the three bijections applied to the identity), ~10–15 lines.  The
AIL comparison is bibliographic (the module docstring already says "nothing of it is used").

#### 4. Tier
Third tier (`Reflexivity/Basic.lean` and its import `AlgebraicSpace/InternalHom/TensorHom.lean`
are imported only by `FourierMukaiFull.lean`; the module docstring says "FourierMukaiSpaces import
closure" for the AxiomMath content, but the module itself is rooted in the full tier).

#### 5. Size
Tag only, ~0–15 lines.

#### 6. Category
**tag an existing declaration** (third tier).

---

### ex:relative_dualizing_is_bounded — Example 8.4

#### 1. Printed statement
For `f : Y → X` proper and flat between Noetherian algebraic spaces, `f^! 𝒪_X ∈ D^b_coh(Y)`.
(The paper's argument: `𝒪_Y` is `f`-perfect, so `Rf_* Perf(Y) ⊆ Perf(X)` (Prop. 6.2);
`f^!𝒪_X ∈ D^+_coh` (Lemma 5.15); boundedness above by adjunction against a compact generator
and Stacks 0GFH.)  A genuine assertion; true as stated.

#### 2. Existing declarations
* `RelativeFM.Spaces.BaseChangeAdjoints.dbCoh_qcHom_upperTimes_structure`
  (`FourierMukai/BaseChange/Adjoints/RightAdjointBoundedCoherent.lean`, third tier): for `p` proper
  between Noetherian spaces and `E` pseudo-coherent and `p`-relatively perfect,
  `R𝓗om(E, p^× 𝒪_X) ∈ D^b_coh(W)`; it takes Lemma 5.15 and Lemma 5.3(3) as premises `h515`,
  `h53` (discharged elsewhere).  With `E = 𝒪_Y` this is the key step.
* Unconditional ingredients (all third tier):
  `RelativeFM.SpacesVerified.Duality.upperShriekPreservesDplusCohStatement_holds`
  (`FourierMukai/Duality/ShriekCoherent.lean`, Lemma 5.15, `f^!` preserves `D^+_coh`);
  `RelativeFM.SpacesVerified.dbCoh_sheafHomObj_upperTimes_structureSheafQc`
  (`FourierMukai/RelativelyQuasiPerfect/Discharge.lean`, Lemma 5.3 last claim: `R𝓗om(E, f^×𝒪_X) ∈
  D^b_coh` for `E` `f`-quasi-perfect pseudo-coherent when `f^×𝒪_X` has coherent cohomology);
  `nonempty_upperTimes_iso_upperShriek_of_isProperHom` / `..._unconditional`
  (`FourierMukai/Duality/ProperShriek.lean`, `FourierMukai/Duality/Discharge.lean`, Lemma 2.22:
  `f^× ≅ f^!` for proper `f`); `Compactification.ofIsProper` (`FourierMukai/Duality/NonVacuity.lean`);
  `dbqc_pull_of_isFlat` (`FourierMukai/RelativelyPerfect/Bounded.lean`, flat pullback preserves
  `D^b_qc`, which gives "`𝒪_Y` is `f`-perfect for flat `f`");
  `isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional` (Prop. 6.2 direction).
* AxiomMath 0GFH: `AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator`
  (`StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BoundedAboveCriterion.lean`; this module is
  not in `results/axiommath-used.tsv`, i.e. not built by the project; the library's own 0GFH input
  `tag0GFH` is used in Lemma 5.3 instead).
* No declaration states `f^!𝒪_X ∈ D^b_coh(Y)` itself.

#### 3. What is missing
A theorem: for `f` proper, flat, between Noetherian spaces and any compactification `c` of `f`,
`DbCoh Y ((upperShriek c …).obj 𝒪_X).obj`.  Proof: `𝒪_Y` is `f`-relatively perfect for flat `f`
(`𝒪_Y ⊗^L Lf^*A ≅ Lf^*A ∈ D^b_qc` by `dbqc_pull_of_isFlat`; no such lemma exists yet, ~20–30
lines) and pseudo-coherent; `dbCoh_qcHom_upperTimes_structure` (or Lemma 5.3 with Lemma 5.15)
gives `R𝓗om(𝒪_Y, f^×𝒪_X) ∈ D^b_coh`; `R𝓗om(𝒪_Y, -) ≅ id` (a short lemma from the tensor–Hom
adjunction with the unit, if absent; `sheafHomUnitIsoDual` in
`FourierMukai/BaseChange/BoundedCoherent/Converse.lean` is the other slot); `f^× ≅ f^!` (Lemma
2.22, and independence of the compactification `nonempty_upperShriek_iso`).  The library route
via Lemma 5.3 is shorter than the paper's route via 0GFH.

#### 4. Tier
Third tier (every ingredient is in modules imported only by `FourierMukaiFull.lean`).

#### 5. Size
~60–100 lines.

#### 6. Category
**needs the third tier** (short there).

## Survey, §10–§12 and Appendix C

Read-only survey of `/home/user/Formalization-Project-Orchestration` (nothing edited, nothing built).
Tiers: modules found with `grep -l "^import <M>$" FourierMukai.lean FourierMukaiSpaces.lean
FourierMukaiFull.lean`; AxiomMath modules in `results/axiommath-used.tsv`.  All of §10's geometric
code (`FourierMukai/BaseChange/Cube.lean`, `BaseChange/MorphismOfAdjoints.lean`,
`Equivalence/*.lean`) is imported only by `FourierMukaiFull.lean`, because
`FourierMukai.AlgebraicSpace.DqcFunctors` (the functors on `D_qc`) is third tier (it imports
`StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerived*`).  So anything stated with `D_qc`
functors of algebraic spaces is "third tier" in the current layout.

Recurring point for unlabelled results (10.3, 10.4, 10.6, 10.8, 10.10, 12.6, C.2): no declaration
of the library is tagged by number yet (`grep '@\[paper GL26 "[0-9A-C]'` finds nothing), so these
would be the first `@[paper GL26 "10.4"]`-style tags.

---

### 10.3 — Remark 10.3 (no label)

#### 1. Printed statement
"The compatibility of Lemma 10.2 (`lem:integral_transform_is_morphism_of_adjoints`) also appears in
[Hall–Priver 2024, Lemma 5.6(3)].  We provide a detailed proof here."  The only mathematical
assertion is Lemma 10.2 itself: in Setup 2.20, for `K ∈ D_qc(Y₁ ×_S Y₂)`, the isomorphisms `α^K`
(Lemma 6.11) and `β^K` (Lemma 10.1) are left and right mates under `Lt_i^* ⊣ R(t_i)_*`.  The rest
is a citation (HP24 is about Deligne–Mumford stacks, per its title in `manuscripts/GL26/mainbib.bib`)
and commentary.

#### 2. Existing declarations
- `RelativeFM.Spaces.DescentAscent.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_setup`
  (`FourierMukai/Equivalence/Cube.lean:167`), tagged `lem:integral_transform_is_morphism_of_adjoints`
  as printed (Setup 2.20; it still takes the `…Input` premises `hF hA h08IR hTF hTS hIN hN h073B
  h073B2` of the older layer).
- `RelativeFM.SpacesVerified.isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat_unconditional`
  (`FourierMukai/BaseChange/MorphismOfAdjointsDischarge.lean:152`), unconditional, for a cube with
  `PushQcqs`, flat `f'_i`, qcqs `t'`.
- `RelativeFM.Spaces.BaseChange.mateEquiv_alphaQc_eq_betaQc`
  (`FourierMukai/BaseChange/MorphismOfAdjoints.lean:208`), the bare mate equation (no flatness).
These prove the statement as stated.

#### 3. What is missing
Only the tag `@[paper GL26 "10.3"]` on the declaration that carries Lemma 10.2 (the as-printed one
once wave A removes its premises), with a docstring sentence citing [HP24, Lemma 5.6(3)].  If the
maintainer wants HP24's own lemma (DM stacks) formalized, that is out of reach of the present
libraries (derived categories of DM stacks); this should be asked (principle 3), since the remark
only points to it.

#### 4. Tier
Third tier (`Equivalence/Cube.lean`, `MorphismOfAdjointsDischarge.lean`: `FourierMukaiFull.lean` only).

#### 5. Size
Tag only, ~0 new lines (+ a docstring line).

#### 6. Category
**Tag an existing declaration.**  Flag: purely bibliographic beyond Lemma 10.2.

---

### 10.4 — Remark 10.4 (no label)

#### 1. Printed statement
Under the hypotheses of Lemma 10.2, with `ζ^i` the unit of `t_i^* ⊣ (t_i)_*`, the square
`(t₂)_*(α^K) ∘ ζ²_{Φ_K} = β^K_{t₁^*} ∘ Φ_K(ζ¹) : Φ_K ⟶ (t₂)_* Φ_{(t')^*K} t₁^*` commutes
(a consequence of Lemmas 7.4 and 10.2).  A genuine assertion (condition (3) of Lemma 7.4 for the
mate pair of Lemma 10.2).

#### 2. Existing declarations
- `RelativeFM.Spaces.BaseChange.unitSquare_alphaQc_betaQc`
  (`FourierMukai/BaseChange/MorphismOfAdjoints.lean:273`):
  `UnitSquare (adjQc C.t₁ …) (adjQc C.t₂ …) (alphaQc hC hK) (betaQc hC hK)`, for any cube `C`
  with `PushQcqs C` and `K ∈ D_qc`.  Unfolding `RelativeFM.UnitSquare`
  (`FourierMukai/CategoricalPreliminaries/Defs.lean:100`) with `H = Φ_K`, `F = Lt₁^*`,
  `G = R(t₁)_*`, `F' = Lt₂^*`, `G' = R(t₂)_*`, `K = Φ_{L(t')^*K}`:
  `whiskerLeft H adj'.unit ≫ whiskerRight α G' = whiskerRight adj.unit H ≫ whiskerLeft F β`, i.e.
  exactly `(t₂)_*(α^K) ∘ ζ²Φ_K = β^K t₁^* ∘ Φ_K ζ¹`.  Untagged.
- Companion `counitSquare_alphaQc_betaQc` (same file, line 266) is condition (2).
It proves the statement as stated (for every cube with `PushQcqs`, which Setup 2.20 gives:
`RelativeFM.Spaces.DescentAscent.pushQcqs_setupCube`, `FourierMukai/Equivalence/Cube.lean:81`).

#### 3. What is missing
The tag `@[paper GL26 "10.4"]` and a docstring in the house format (number, "Source statement:",
relation: cube hypotheses in place of Setup 2.20).  No premise: the lemma needs only `PushQcqs C`
and `Dqc K`.

#### 4. Tier
Third tier (`FourierMukai.BaseChange.MorphismOfAdjoints` is imported only by `FourierMukaiFull.lean`).

#### 5. Size
Tag only, ~0–5 lines.

#### 6. Category
**Tag an existing declaration.**

---

### 10.6 — Remark 10.6 (no label)

#### 1. Printed statement
(a) Proposition 10.5 does not follow formally from `α^{K^r}` being an isomorphism: the mate of an
isomorphism need not be an isomorphism (Remark 7.5(2), `rem:mate_of_iso_needs_not_be_iso`).
(b) A similar result is [Bergh–Schnürer 2020, Proposition 4.9], for `t` flat and `K` perfect.
(c) "The argument in loc. cit. breaks down if either hypothesis is removed" — commentary on BS20's
proof, not a mathematical statement.
Genuine assertions: (a) (an existence of a counterexample) and the cited theorem (b).

#### 2. Existing declarations
- (a): `RelativeFM.unit_isMate` / `RelativeFM.counit_isMate`
  (`FourierMukai/CategoricalPreliminaries/Mates/Calculus.lean:233,242`, tagged
  `rem:unit_counit_is_mate`): the unit is the mate of `𝟙 F`.  Key ingredient only; no counterexample
  declaration exists.  `rem:mate_of_iso_needs_not_be_iso` (Remark 7.5(2)) is itself `open` in
  `Preprints/GL26.todo:129`; the same declaration would serve both.
- (b): `RelativeFM.SpacesVerified.isIso_mateEquiv_symm_alphaQc_unconditional`
  (`FourierMukai/Equivalence/AdjointBaseChangeDischarge.lean:67`): for any cube (flat `f'_i`, qcqs
  `t'`), any `K, K' ∈ D_qc` and *any* adjunctions `Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}`,
  the left mate `λ^K` of `α^{K'}` is invertible.  No quasi-affineness is used; quasi-affineness of
  `t` enters only through the existence of the base-changed adjunction (Lemma 9.2 /
  Proposition 9.3; `RelativeFM.Spaces.BaseChangeAdjoints.RelativeDualBaseChangeStatement`,
  `FourierMukai/BaseChange/Adjoints/RelativeDual.lean:122`, assumes `IsQuasiAffineHom g`).
  So BS20's flat/perfect case reduces to existence of the adjunction after flat base change.
  BS20 is not in `sources.toml` nor `results/LITERATURE.md`; nothing of it is formalized.

#### 3. What is missing
- (a) a Mathlib-only declaration: there exist adjunctions and an isomorphism whose mate is not an
  isomorphism (e.g. any adjunction whose unit is not invertible, via `unit_isMate`; the TeX suggests
  free ⊣ forgetful for groups; a terminal-category adjunction is cheaper).  Tag it for both
  `rem:mate_of_iso_needs_not_be_iso` and `10.6`.
- (b) the exact statement of [BS20, Prop. 4.9] must be read (not available in the repository): it
  should be asked of the orchestrator/maintainer before stating it.  If it is "for `t` flat and `K`
  perfect, `λ^K` is an isomorphism", the missing piece is the adjunction
  `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}` for flat (not quasi-affine) `t`, i.e. the compatibility of the
  right-adjoint kernel (`K^∨ ⊗ p^!𝒪` for perfect `K`) with flat base change, then
  `isIso_mateEquiv_symm_alphaQc_unconditional`.

#### 4. Tier
(a) Mathlib alone.  (b) third tier.

#### 5. Size
(a) ~25–40 lines.  (b) ~150–400 lines (depends on BS20's exact statement), plus a `sources.toml` /
`LITERATURE.md` entry.

#### 6. Category
(a) **short**; (b) **substantial** (third tier).  Flag: (c) is commentary; (b) is a cited theorem
whose statement has to be fetched.

---

### rem:ff_descent — Remark 10.7

#### 1. Printed statement
In the situation of Proposition 10.5, with `η, ε` (resp. `η', ε'`) the unit/counit of
`Φ_K ⊣ Φ_{K^r}` (resp. `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K^r}`) and `λ^K` the left mate of `α^{K^r}`:
`Φ_{L(t')^*K^r}(λ^K) ∘ η' Lt₁^* = α^{K^r} Φ_K ∘ Lt₁^*(η)` (eq:ff_descent1) and
`Lt₂^*(ε) ∘ λ^K Φ_{K^r} = ε' Lt₂^* ∘ Φ_{L(t')^*K}(α^{K^r})` (eq:ff_descent2), i.e. the two displayed
squares commute componentwise.  Genuine assertion; formally it is the general unit/counit identity
of a mate pair (Lemma 7.4), true for any adjunctions and any `α`.

#### 2. Existing declarations
- Mathlib `CategoryTheory.unit_mateEquiv_symm` and `CategoryTheory.mateEquiv_counit_symm`
  (`.lake/packages/mathlib/Mathlib/CategoryTheory/Adjunction/Mates.lean:149,126`): with
  `adj₁ = Φ_K ⊣ Φ_{K^r}`, `adj₂ = Φ' ⊣ Φ'^r`, `G = Lt₁^*`, `H = Lt₂^*`, `α = α^{K^r}`, they read
  `G.map (η_c) ≫ α_{L₁c} = η'_{Gc} ≫ R₂.map (λ_c)` and
  `L₂.map (α_d) ≫ ε'_{Hd} = λ_{R₁d} ≫ H.map (ε_d)`: exactly the two printed squares.
- They are used, but not stated for the geometric data, in
  `RelativeFM.Spaces.DescentAscent.isIso_map_unit_iff_of_mates` /
  `isIso_map_counit_iff_of_mates` (`FourierMukai/Equivalence/DescentFaithfullyFlat.lean:130,144`) and
  `RelativeFM.Spaces.DescentAscent.eq_ff_descent` (same file, line 391; it gives the
  "invertible iff invertible" consequences, with premises `h92`, …).
- `RelativeFM.SpacesVerified.isIso_mateEquiv_symm_alphaQc_unconditional` (Prop. 10.5 for any
  adjunctions) fixes the data `λ^K = (mateEquiv adj adj').symm (alphaQc hC' hK')`.
Key ingredient present; no declaration carries the statement.

#### 3. What is missing
A declaration next to `isIso_mateEquiv_symm_alphaQc` (`FourierMukai/Equivalence/AdjointBaseChange.lean`):
for a cube `C` with `PushQcqs C`, `PushQcqs (swapCube C)`, `K, K' ∈ D_qc`, and any adjunctions
`adj : PhiQc hC hK ⊣ PhiQc hC' hK'`, `adj' : PhiTQc hC hK ⊣ PhiTQc hC' hK'`, the two identities for
`λ := (mateEquiv adj adj').symm (alphaQc hC' hK')` (componentwise, or as equalities of natural
transformations), each proved by one application of the Mathlib lemma.  Stated for any adjunctions
it implies the printed one (adjunctions of Prop. 9.3).  Tag `rem:ff_descent`.

#### 4. Tier
Third tier (`alphaQc`, `PhiQc` live in Full-only modules).  (The bare categorical identity is
Mathlib's.)

#### 5. Size
~30–40 lines.

#### 6. Category
**Short.**

---

### 10.8 — Remark 10.8 (no label)

#### 1. Printed statement
"On a Noetherian algebraic space, any closed point can be represented by a morphism of finite
type" (Stacks 0H1U, 06QX).  A genuine assertion (an application of two Stacks tags).  Noetherian
is quasi-compact, quasi-separated and locally Noetherian (Stacks' convention, which [GL26]
follows); without quasi-separatedness the statement fails (`Spec ℂ / ℤ` for an automorphism of
infinite order).

#### 2. Existing declarations
- `RelativeFM.SpacesVerified.closedPointFiniteType`
  (`FourierMukai/BaseChange/Properness/CoherentTestObjectsDischarge.lean:129`): proves
  `RelativeFM.Spaces.Points.ClosedPointFiniteTypeStatement`
  (`FourierMukai/AlgebraicSpace/Points/ClosedPoints.lean:67`): for `X` **Noetherian**
  (qc, qs, locally Noetherian), every closed point has a representative of finite type.
- `RelativeFM.SpacesVerified.exists_representative_isClosedImmersion` (same file, line 104): a
  closed-immersion representative; its proof uses only quasi-separatedness (`hN.2.1`, decency via
  `isDecentSpace_of_isAbsolutelyQuasiSeparated`, Stacks 03I8) and local Noetherianity (`hN.2.2`).
- AxiomMath: `AlgebraicGeometry.Space.isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion`
  (0H1U, locally Noetherian, no qs) and
  `AlgebraicGeometry.Space.isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover`
  (06QX), both in `StacksFrontier/AlgebraicGeometry/Spaces/Decent/ReducedSingleton.lean` (tier
  `full`).
Proves the printed statement.

#### 3. What is missing
The tag `10.8` and the docstring on the statement of `closedPointFiniteType` without the
`…Statement` wrapper (wave A removes it).

#### 4. Tier
Third tier (`CoherentTestObjectsDischarge.lean` is Full-only).

#### 5. Size
0–10 lines.

#### 6. Category
**Tag.**

---

### 10.10 — Remark 10.10 (no label)

#### 1. Printed statement
"The equivalence case of Lemma 10.9 follows from Remark 2.6 (`rmk:equivalences_induced`), even
without relative perfection assumptions on `K`."  So: for `f_i : Y_i → S` proper flat morphisms of
Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_S Y₂)` (no relative perfectness), `Φ_K` is an
equivalence on `D_qc` iff it restricts to one on `D^b_coh` iff on `Perf`.  The other two sentences
(Remark 2.6 needs weak approximability; the following proof uses only generation) are commentary.

#### 2. Existing declarations
- `RelativeFM.SpacesVerified.isEquivalenceOn_tfae_unconditional`
  (`FourierMukai/Invariance/InducedEquivalenceDischarge.lean:80`, tagged `rmk:equivalences_induced`):
  `IsEquivalenceOnTFAEStatement` (`FourierMukai/Statements/Main.lean:214`), for any exact,
  coproduct-preserving `Φ : D_qc(Y₁) ⥤ D_qc(Y₂)`.
- `RelativeFM.Spaces.Equivalences.isRelPerfOver_of_isEquivalenceOn`
  (`FourierMukai/Invariance/RelativelyPerfectFree.lean:70`): its proof already builds `Φ_K` on
  `D_qc` as a left adjoint (`transformAdj`), gets coproduct preservation, and transfers
  `IsEquivalenceOn … (transformOver f₁ f₂ K)` along `transformDqcIso` for `D_qc`, `D^b_coh`, `Perf`
  (`isEquivalenceOn_iff_of_iso`) — exactly the steps needed, for `K ∈ D^-_coh`.
- `RelativeFM.SpacesVerified.DescentAscent.tfae_fFOrEquivOn_dqc_dbCoh_perf_unconditional`
  (`FourierMukai/Equivalence/Discharge.lean:69`, Lemma 10.9): needs relative perfectness over each
  `Y_i`.
Key ingredients present; no declaration carries the statement.

#### 3. What is missing
A theorem: for `f_i` proper (flatness not needed) between Noetherian spaces and `K ∈ D_qc`
(or `D^b_coh`), `List.TFAE [IsEquivalenceOn (Dqc) (Dqc) Φ_K, IsEquivalenceOn (DbCoh) (DbCoh) Φ_K,
IsEquivalenceOn (Perf) (Perf) Φ_K]` (i.e. `FFOrEquivOn true …` of Lemma 10.9 without the
relative-perfectness hypotheses), proved by applying Remark 2.6 to `Φ_K` on `D_qc`.  Best done by
factoring the first half of `isRelPerfOver_of_isEquivalenceOn` into this lemma (which that proof
then uses: refactoring a duplication).  Tag `10.10`.

#### 4. Tier
Third tier (`RelativelyPerfectFree.lean`, `InducedEquivalenceDischarge.lean` are Full-only).

#### 5. Size
~40–60 lines (and a shorter `isRelPerfOver_of_isEquivalenceOn`).

#### 6. Category
**Short.**

---

### rem:elliptic_fibration — Reminder 11.2

#### 1. Printed statement
A definition: an elliptic `X`-fibration is a proper Gorenstein morphism `Y → X` of Noetherian
algebraic spaces such that every `p ∈ |X|` has a representative `Spec k → X` with
`Y ×_X Spec k` a geometrically integral 1-dimensional `k`-scheme of genus one (genus as in Stacks
0BY7).  No assertion.

#### 2. Existing declarations
- `RelativeFM.Spaces.Elliptic.IsEllipticFibration`
  (`FourierMukai/Examples/EllipticFibration/Fibration.lean`, structure, untagged), with
  `IsGenusOneCurve`, `FibreIsScheme`, `IsGorensteinHom` (AxiomMath's `Space.IsGorenstein`),
  module docstring discussing the 0BY7 side conditions.
- Non-vacuity: `RelativeFM.SpacesVerified.isEllipticFibration_nonVacuity` and
  `isEllipticFibration_ellipticFibrationXCubedMinusX`
  (`FourierMukai/Examples/EllipticFibration/FibrationNonVacuity.lean:147,191`, third tier).
The definition exists as printed.

#### 3. What is missing
Only bookkeeping: tag the structure `@[paper GL26 "rem:elliptic_fibration"]`.  But
`scripts/check_preprints.py` counts the kind "reminder" (its `NOT_COUNTED` is
`{'definition','setup','notation','equation','question'}`), so a definition labelled as a Reminder
is listed as a result to state; the orchestrator should either add "reminder" (or this label) to
the not-counted kinds, or move the definition to a `Defs.lean` (for Theorem 1.7's statement, which
uses it).  No mathematics missing.

#### 4. Tier
Second tier (`FourierMukai.Examples.EllipticFibration.Fibration` is imported by
`FourierMukaiSpaces.lean`).

#### 5. Size
Tag only, ~0 lines.

#### 6. Category
**Tag an existing declaration** (it is a definition; flag the bookkeeping question).

---

### ex:elliptic_fibrations — Example 11.3

#### 1. Printed statement
(i) For a field `k` and a geometrically integral 1-dimensional `k`-scheme `Y` of genus one with
trivial dualizing sheaf, the projection `Y ×_k Y → Y` is an elliptic fibration; the argument also
asserts that each fibre `Y_L` (over `Spec L → Y`) has `H⁰(𝒪) = L` (0FD2), is proper Gorenstein
over `L`, projective (0A26), of genus one (0BY9), with trivial dualizing sheaf (0FW1).
(ii) If `Y → S` is an elliptic fibration, so is `Y ×_S Y → Y`.  (iii) If `X → S`, `Y → S` are
elliptic fibrations, both projections of `X ×_S Y` are elliptic fibrations ("argued analogously",
no proof).  (ii) is a special case of (iii); (i) is (iii) for `S = Spec k` once `Y → Spec k` is an
elliptic fibration.  Implicit hypothesis: properness of `Y` over `k` (needed for the projection to
be proper and built into Stacks 0BY7's definition of genus; AxiomMath's `genus` is defined for any
`π`, so a Lean statement must assume `IsProper π`).  Projectivity and triviality of the fibres'
dualizing sheaf are not part of the definition of elliptic fibration; they are side claims.

#### 2. Existing declarations
Ingredients (all `RelativeFM.Spaces.Elliptic`, `FourierMukai/Examples/EllipticFibration/`):
- `IsGenusOneCurve.of_isPullback` (`FibreField.lean:87`): genus-one curves stay so under field
  extension (0BY9); `isProper_of_isPullback`, `isGorensteinLocalRing_stalk_baseChange`
  (`FibreField.lean`), `isGorenstein_of_fibre` (`FibreGorenstein.lean:59`),
  `isProper_of_fibre`, `IsEllipticFibration.exists_fibre` (`FibreScheme.lean`),
  `Representative.extend`, `Representative.algClosure` (`RepresentativeExtension.lean`).
- `RelativeFM.Spaces.Points.exists_common_representative`
  (`FourierMukai/AlgebraicSpace/Points/CommonRepresentative.lean:50`, third tier).
- AxiomMath: `isGorensteinAt_pullback_snd` (Stacks 0E18(1), base change of Gorenstein along lft,
  `StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/BaseChange.lean:227`, tier spaces);
  `AlgebraicGeometry.genus_baseChange`, `topologicalKrullDim_baseChange` (0BY9, spaces);
  `isIso_globalSections_iff_geometricallyConnected` (0FD2, full);
  `Stacks.HQuasiProjectiveDimensionOne.isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one`
  (0A26, full); `Stacks.Duality.nonempty_iso_relativeDualizing_baseChange` (0FW1, module
  `Duality/ProperOverField/ChangeOfField` not built by the project); 0BFQ (Gorenstein iff invertible
  dualizing complex, `Duality/GorensteinSchemes/DualizingInvertible.lean`, not built).
- Model construction: `isEllipticFibration_ellipticFibrationXCubedMinusX`
  (`FibrationNonVacuity.lean`) shows how a scheme curve is turned into an `IsEllipticFibration`.
No declaration carries any of (i)–(iii).

#### 3. What is missing
(iii) as the main theorem (tag `ex:elliptic_fibrations`), with (ii) and (i) as corollaries:
Noetherianity of `X ×_S Y` (proper over Noetherian), properness and Gorensteinness by base change
(0E18), and the fibre condition: for `p ∈ |X|` with image `s ∈ |S|`, a representative of `s` with
good fibre `Y_k`, a common field extension `Ω` of it and of a representative of `p`
(`exists_common_representative`), identification of `(X ×_S Y) ×_X Spec Ω` with `Y_k ×_k Spec Ω`
as a scheme of the site (`FibreIsScheme`, size cutoff), then `IsGenusOneCurve.of_isPullback`.
For (i): `Y → Spec k` Gorenstein from the trivial dualizing sheaf (0BFQ, unbuilt AxiomMath
modules) and the fibre over the single point; the side claims (projective, trivial `ω` of fibres:
0A26, 0FW1) if they are to be stated too.

#### 4. Tier
Third tier (`CommonRepresentative`, 0FD2/0A26 modules are full; 0BFQ/0FW1 modules are not built by
the project at all and would have to be added to the third tier's imports).

#### 5. Size
~400–700 lines (iii)+(ii); (i) ~100–200 more, side claims ~100.

#### 6. Category
**Needs the third tier** (substantial).  Flag: properness of `Y/k` is implicit in (i).

---

### 12.6 — Remark 12.6 (no label)

#### 1. Printed statement
"In forthcoming work, the authors will prove variations of Theorem 12.3 and Corollary 12.4 for
singularity categories."  An announcement of future work: no mathematical assertion, nothing that
can be proved or refuted.

#### 2. Existing declarations
None relevant (the library's `SingularityCategory/` is unrelated to this announcement).

#### 3. What is missing
Nothing to formalize.  The `.todo` line should get a reason other than "open" (or the orchestrator
adds this case to the kinds not counted); a maintainer/orchestrator decision.

#### 4. Tier
n/a.

#### 5. Size
0.

#### 6. Category
None of the four: **flag — purely an announcement (no statement)**.

---

### ex:fm_locus_counterexample — Example 12.10

#### 1. Printed statement
`S = Spec ℤ`, `Y₁ = Y₂ = S`, `f_i = id`, primes `p₁ < p₂ < …`, `t_n : Spec 𝔽_{p_n} → S`,
`K = 𝒪_S ⊕ ⨁_{n≥1} (t_n)_*𝒪[n] ∈ D^-_coh(S)`.  Claims: (a) `Φ_K(𝒪_S) ≅ K` is not bounded below, so
`Φ_K` does not preserve `D^b_coh`; (b) for a representative `t : Spec k → S` of `p ∉ {p_n}`,
`Lt^*K ≅ 𝒪`, so the fibre is the identity; (c) for `p = p_n`,
`Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]` and the fibre `E ↦ E ⊕ E[n] ⊕ E[n+1]` is not fully faithful;
(d) `FM(K) = fm(K) = |S| ∖ {p₁, p₂, …}`, which is not open.  Checked: all claims are correct
(`𝔽_p ⊗^L 𝔽_p = 𝔽_p ⊕ 𝔽_p[1]`, `𝔽_q ⊗^L 𝔽_p = 0 = ℚ ⊗^L 𝔽_p`; `End(k ⊕ k[n] ⊕ k[n+1]) = k³` for
`n ≥ 1`; open sets of `Spec ℤ` are cofinite).  It shows the hypotheses of Theorem 12.9 cannot be
dropped.

#### 2. Existing declarations
- `RelativeFM.Spaces.Statements.fmLocus`, `FMLocus` (`FourierMukai/Statements/Notions.lean:286,295`,
  tagged `def:fm_locus`, second tier), `fibreTransform`, `baseChangeKernel` (same file).
- Theorem 12.9 (`thm:fm_locus_weak_approx`, `FourierMukai/Openness/LociFromRelativeDualizingDischarge.lean`)
  — the positive result this example bounds.
Nothing about `Spec ℤ`, infinite sums of skyscrapers, or a non-open locus (no `Spec (.of ℤ)` in
`FourierMukai/` outside `WeakApproximability/`).

#### 3. What is missing
Everything specific: `Spec ℤ` and `Spec 𝔽_p` as objects of the site; the infinite coproduct in
`D_qc(Spec ℤ)` (AxiomMath model) and that it lies in `D^-_coh` and not in `D^b`; `Lt^*` commuting
with coproducts; `L t^*((t_n)_*𝒪)` for field points (Tor over `ℤ`); identification of the fibre
transform over `Spec k` (`Y_i = Spec k`) with `− ⊗^L Lt^*K` and with `E ↦ E ⊕ E[n] ⊕ E[n+1]`;
non-fullness of that functor on `D_qc(Spec k)`; `|Spec ℤ|` (AxiomMath points) ↔ primes with the
cofinite topology; then `FMLocus = fmLocus = {primes} ∖ {p_n}` and `¬ IsOpen`.

#### 4. Tier
Third tier (fibre transforms and pullbacks on `D_qc`).

#### 5. Size
~800–1500 lines.

#### 6. Category
**Needs the third tier** (substantial).

---

### C.2 — Remark C.2 (no label; the remark after Lemma C.1 `cmp:lem:units`)

#### 1. Printed statement
For opposing 1-morphisms `F : 𝒞 ⇄ 𝒟 : G` in a 2-category `𝒯`: (a) the set of pairs `(η, ε)` making
`(F, G, η, ε)` an adjunction is a torsor under `Aut_𝒯(G)`, action
`β·(η,ε) = (βF ∘ η, ε ∘ Fβ⁻¹)`; (b) it is also a torsor under `Aut_𝒯(F)`, action
`α·(η,ε) = (Gα⁻¹ ∘ η, ε ∘ αG)`; (c) the two actions commute; (d) taking conjugates gives an
anti-isomorphism `Aut_𝒯(F) ≅ Aut_𝒯(G)^op` (Lemma 7.11(1)).  All genuine assertions, in an
arbitrary 2-category.

#### 2. Existing declarations
All tagged as variants of `cmp:lem:units` ("remark after it …"), not as `C.2`:
- (a), (b) **for functors only** (the 2-category `Cat`):
  `RelativeFM.Adjunction.existsUnique_twist_eq`, `RelativeFM.Adjunction.existsUnique_twistLeft_eq`
  (`FourierMukai/CategoricalPreliminaries/Mates/AdjunctionUnits.lean:237,279`), with
  `twist_refl`, `twist_trans`, `twistLeft_trans` (action laws), `Adjunction.twist_twistLeft`.
- In a bicategory: `RelativeFM.Bicategorical.twist`, `Bicategorical.twistLeft` (the actions,
  same file lines 319, 366), `RelativeFM.Bicategorical.exists_iso_hom_eq_unitsComparison` and
  `unitsComparisonIso_spec` (`…/AdjunctionUnitsBicategory.lean:191,170`: uniqueness/existence of
  `β` for the `Aut(G)` action, i.e. the content of (a)).
- (c) `RelativeFM.Bicategorical.twist_twistLeft` (`AdjunctionUnits.lean:398`, bicategory).
- (d) `RelativeFM.Bicategorical.conjugateAutMulEquiv`
  (`…/Mates/AdjointEquivalenceBicategory.lean`, bicategory, `Aut f ≃* (Aut g)ᵐᵒᵖ`).
(c), (d) as stated; (a), (b) as stated only for functors.

#### 3. What is missing
In an arbitrary bicategory: `∃! γ : g ≅ g, twist adj γ = adj'` (from
`exists_iso_hom_eq_unitsComparison` + `Bicategory.Adjunction.ext`), the action laws
(`twist_refl`, `twist_trans`, and for `twistLeft`), and `∃! α : f ≅ f, twistLeft adj α = adj'`
(by duality or via conjugates).  Then tag the four parts `@[paper GL26 "C.2" "(…)"]` (and drop the
"remark after it" variants of `cmp:lem:units`, which misattribute the remark).

#### 4. Tier
Mathlib alone (`FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnits` and
`…AdjointEquivalenceBicategory` are imported by `FourierMukai.lean`).

#### 5. Size
~50–80 lines (plus retagging).

#### 6. Category
**Short** (for `𝒯 = Cat`, (c), (d): tag existing declarations).

---

### cmp:ex:unit — Example-Claim C.4

#### 1. Printed statement
For `k` algebraically closed and `X` a smooth projective curve over `k` (`Y₁ = Y₂ = X`,
`S = Spec k`), with `K = RΔ_*𝒪 ⊕ RΔ_*𝒪[1]`, `K^r = RΔ_*𝒪 ⊕ RΔ_*𝒪[-1]`: (a) `K` is perfect (0FDC)
hence `p_i`-perfect; (b) `K^r ≅ RHom(K, p₂^!𝒪_X)` (the right-adjoint kernel of Prop. 9.3), so
`Φ_K ⊣ Φ_{K^r}` on `D^b_coh(X)` (Cor. 9.5); (c) there exists an adjunction `Φ_K ⊣ Φ_{K^r}` on
`D^b_coh(X)` in `Triang` whose unit is not induced by a morphism of kernels (Def. C.3).  The proof
uses Canonaco–Stellari's transformations `ζ_p : id ⇒ [1]` on `D^b_coh(X)` (indexed by closed points,
`(ζ_p)_{𝒪_p} ≠ 0`, zero on other indecomposables), finite-dimensionality of
`Hom(RΔ_*𝒪, RΔ_*𝒪[1])` (Lank–Venkatesh Lemma 2.7), infinitely many closed points (0478), and
twists the standard adjunction by `τ = [[1, ζ_p], [0, 1]]` (Lemma C.1(1)).  Also: "having a unit
induced by kernels is not invariant under isomorphism of adjunctions".  Genuine assertions.
Point to check when formalizing: `τ` must be a 2-morphism of `Triang` (compatible with the
shift isomorphisms), which needs `ζ_p` to commute with `[1]` with the right signs.

#### 2. Existing declarations
- Def. C.3: `RelativeFM.Spaces.Kernels.transformOverMapQc` (`FourierMukai/IntegralTransform/Kernels/InducedQc.lean`, tagged
  `cmp:def:induced`, third tier) and `transformOverMap` (`…/Kernels/Induced.lean`).
- Lemma C.1(1) in `Triang`: `RelativeFM.Triang.twist_and_unitsComparisonIso_spec`
  (`…/Mates/AdjunctionUnitsBicategory.lean:218`), `Bicategorical.twist`.
- Prop. 9.3 / Cor. 9.5: tagged declarations in `FourierMukai/BaseChange/Adjoints/AdjointKernelDischarge.lean`
  and `RightAdjointBoundedCoherentDischarge.lean` (third tier).
- AxiomMath 0FDC: `Stacks.AlgebraicGeometry.PerfectCohomology.isPerfect_of_isBoundedCoherent_of_isRegular`
  (module `Perfect/RegularBoundedCoherentPerfect`, not built by the project).
Ingredients for (a), (b) partly present; nothing for (c).

#### 3. What is missing
Smooth projective curves as algebraic spaces over `Spec k`; `RΔ_*` and the kernel computation
(b); `Φ_{RΔ_*𝒪[n]} ≅ [n]` (projection formula); the Canonaco–Stellari construction (every object of
`D^b_coh(X)` a finite sum of shifts of indecomposable coherent sheaves — hereditary category,
Krull–Schmidt —, skyscrapers `𝒪_p`, `Ext¹(𝒪_p, 𝒪_p) ≠ 0`, naturality and shift compatibility of
`ζ_p`); finite-dimensionality of `Hom(RΔ_*𝒪, RΔ_*𝒪[1])`; infinitely many closed points; the
linear-independence argument; the twisted adjunction and the contradiction.  New sources
(Canonaco–Stellari 2012, Lank–Venkatesh 2026) for `sources.toml` / `LITERATURE.md`.

#### 4. Tier
Third tier (and AxiomMath modules not yet built: 0FDC, curve theory).

#### 5. Size
~2000–4000 lines.

#### 6. Category
**Needs the third tier** (very substantial).

---

### cmp:rem:enhanced — Remark C.5

#### 1. Printed statement
(a) The adjunction `(Φ_K, Φ_{K^r}, η', ε')` of C.4 does not lift to an adjunction of enhanced
integral transforms (by [Ben-Zvi–Francis–Nadler 2010, Thm 1.2(2)]: perfect kernels ≃ `k`-linear
exact endofunctors of `Perf X`, compatibly with composition).  (b) The counit `ε'`
(components `(1_A, −(ζ_p)_{A[-1]}, 0, 1_A)`) is not induced by a morphism of kernels.  (c) This does
not contradict [Anno–Logvinenko 2012, Thms 3.1, 3.2] (kernel morphisms inducing counits exist for
suitable adjunction data).  (d) In `Triang` the adjunctions `(η, ε)` and `(η', ε')` are isomorphic
via `τ`, which is not induced by a morphism of kernels.  (e) By Lemma C.1(2), changing the adjunction
data preserves the cones of unit and counit up to isomorphism, so the full-faithfulness/equivalence
criteria and Theorem 12.3 do not depend on the choice.  (f) Kernels alone do not determine units,
counits or mates in `Triang`; the compatibilities of Prop. 10.5 and Remark 10.7 cannot be obtained
from enhancements alone.  (g) "We do not know if `ζ_p` extends to `D_qc(X)`" — an open question, no
assertion; final sentence is commentary.

#### 2. Existing declarations
- (e): `RelativeFM.Bicategorical.unitsComparisonIso_spec`, `exists_iso_hom_eq_unitsComparison`,
  `RelativeFM.Triang.twist_and_unitsComparisonIso_spec` (`…/AdjunctionUnitsBicategory.lean`), the
  functor-level `RelativeFM.unitsComparisonIso_spec` (`AdjunctionUnits.lean:413`): units
  differ by an invertible 2-cell.  Key ingredient only (no "isomorphic cones" statement).
- (b), (d): depend on C.4's infrastructure (none exists).
- (a), (c): nothing (no `∞`-categorical enhancements in Mathlib/AxiomMath; BFN10 and AL12 not in
  `sources.toml`).

#### 3. What is missing
(e): a Mathlib-tier lemma: for two adjunction structures on `F ⊣ G` between pretriangulated
categories (in `Triang`), `η'` invertible at `X` iff `η` is (and isomorphic cones), likewise for
counits; then the independence statements for the criteria used (Lemma 10.9, Theorem 12.3).
(b), (d): once C.4 exists, short.  (c): AL12's theorems are cited results (kernel-level counits of
FM adjunctions on smooth projective varieties): substantial.  (a): needs stable `∞`-categories of
perfect complexes and BFN's theorem — far beyond the present libraries; should be put to the
maintainer (principle 3) whether it is to be formalized.

#### 4. Tier
(e) Mathlib alone (categorical) plus third tier for the geometric criteria; (b), (d), (c) third
tier; (a) beyond any tier.

#### 5. Size
(e) ~40–80; (b)+(d) ~100–150 on top of C.4; (c) ~1000+; (a) not estimable (requires an
`∞`-categorical library).

#### 6. Category
**Needs the third tier** (substantial), with (a) flagged as **not formalizable with Mathlib and
AxiomMath as they stand** (relies on [BFN10, Thm 1.2(2)] in stable `∞`-categories) and (g) an open
question with no statement.

## Appendix: the printed statements

The TeX of each result, comment-free, as `scripts/source_table.py` delimits it.

### ex:generic_elliptic_fibration — Example 1.8  (label ex:generic_elliptic_fibration)

```tex
\label{ex:generic_elliptic_fibration}
	Let $S$ be a quasi-compact regular scheme of Krull dimension one with generic point $\eta$.
	For any geometrically connected elliptic curve $C$ over $\kappa(\eta)$, there exists a proper flat morphism $f\colon Y \to S$ from a scheme of Krull dimension two satisfying $Y\times_S \operatorname{Spec}(\kappa(\eta))\cong C$ \cite[\S 10.1.1]{Liu:2002}; see e.g.\ Proposition 1.8 and Remark 1.11 of loc.\ cit.
	Denote by $\mathcal{I}_{\Delta_f}$ the ideal sheaf of the diagonal $\Delta_f\colon Y \to Y\times_S Y$.
	By \Cref{thm:elliptic_fibration_autoequivalence,prop:derived_pullback_ideal_sheaf},
	the fiber of $\Phi_{\mathcal{I}_{\Delta_f}}$ at $\eta$ induces an autoequivalence.
	Hence, by \Cref{thm:fm_locus}, $\operatorname{FM}(\mathcal{I}_{\Delta_f})$ is an open subset of $|S|$ containing $\eta$, and so it contains all but finitely many closed points of $S$.
	For instance, if $S=\operatorname{Spec}(\mathbb{Z})$, then the fiber of $\Phi_{\mathcal{I}_{\Delta_f}}$ is an autoequivalence for all but finitely many reductions modulo primes.
```

### ex:regular_ring — Example 2.1  (label ex:regular_ring)

```tex
\label{ex:regular_ring}
	Let $X=\operatorname{Spec}(R)$ where $R$ is a regular ring.
	Then $\langle \mathcal{O}_X \rangle = D^b_{\operatorname{coh}}(X)$.
	More generally, let $X$ be an affine Noetherian scheme and $Z\subseteq X$ be closed.
	If $P\in \operatorname{Perf}(X)$ satisfies $\operatorname{Supp}(P)=Z$, then $\langle P \rangle = \operatorname{Perf}(X)\cap D^b_{\operatorname{coh},Z}(X)$. See \cite[Lemma 1.2]{Neeman:1992}.
```

### 2.2 — Example 2.2  (label None)

```tex
Let $X$ be a quasi-compact quasi-separated scheme.
	Then $D_{\operatorname{qc}}(X)^c=\operatorname{Perf}(X)$, and moreover, $\operatorname{Perf}(X)$ admits a classical generator.
	See \cite[Theorem 3.1.1]{Bondal/VandenBergh:2003}.
	More generally, let $Z\subseteq X$ be closed with quasi-compact complement.
	By \cite[Theorem 6.8]{Rouquier:2008}, $D_{\operatorname{qc},Z}(X)$ is compactly generated by a single object.
	Hence, $\operatorname{Perf}(X)\cap D_{\operatorname{qc},Z}(X)$ admits a classical generator.
	See also \Cref{sec:prelim_stacks_perfects}.
```

### 2.12 — Remark 2.12  (label None)

```tex
It is no surprise that the two internal homs, $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}$ and $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}$, will have very different behaviour.
	Here's a practical example:
	Given a morphism of quasi-compact quasi-separated algebraic spaces, for $L\in D_{\operatorname{qc}}(X)$ and $K\in D_{\operatorname{qc}}(Y)$, we have canonical maps
	\begin{displaymath}
		\begin{aligned}
			\mathbf{R}f_\ast \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
			&\to\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K),
			\\ \mathbf{R}f_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
			&\to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K).
		\end{aligned}
	\end{displaymath}
	The latter is obtained by mapping the former under the coherator, see \cite[\href{https://stacks.math.columbia.edu/tag/0GG4}{Tag 0GG4}]{StacksProject} and use \Cref{lem:internal_hom}.
	The latter is an isomorphism \cite[\href{https://stacks.math.columbia.edu/tag/0E58}{Tag 0E58}]{StacksProject},
	but the former is not an isomorphism in general \cite[\href{https://stacks.math.columbia.edu/tag/0GEU}{Tag 0GEU}]{StacksProject}.
```

### 2.17 — Example 2.17  (label None)

```tex
Let $k$ be a field.
	Set $A:=k[\varepsilon]/(\varepsilon^2)$, $f:=1_{\operatorname{Spec}(A)}\colon \operatorname{Spec}(A)\to\operatorname{Spec}(A)$, $E:=k=A/(\varepsilon)$, and $F:=A$.
	Then $f$ is flat and finitely presented, $E$ is pseudocoherent,
	and $F$ is perfect relative to $\operatorname{Spec}(A)$.
	Consider the closed immersion $i\colon \operatorname{Spec}(k)\to\operatorname{Spec}(A)$.
	There exists a periodic free resolution
	\begin{displaymath}
		\cdots
		\xrightarrow{\varepsilon}
		A
		\xrightarrow{\varepsilon}
		A
		\xrightarrow{\varepsilon}
		A
		\to k
		\to 0.
	\end{displaymath}
	Applying $\operatorname{Hom}_A(-,A)$ gives the complex
	\begin{displaymath}
		0
		\to A
		\xrightarrow{\varepsilon} A
		\xrightarrow{\varepsilon} A
		\xrightarrow{\varepsilon}
		\cdots.
	\end{displaymath}
	Its degree zero cohomology is $k$, whereas all its positive cohomology vanishes.
	Consequently, $\mathbf{R}\operatorname{Hom}_A(k,A) \cong k$.
	It follows that $\mathbf{L}i^\ast \mathbf{R}\operatorname{Hom}_A(k,A) \cong k\otimes_A^{\mathbf{L}}k$.
	Tensoring the periodic resolution of $k$ with $k$ shows that $k\otimes_A^{\mathbf{L}}k$ is represented by
	\begin{displaymath}
		\cdots
		\xrightarrow{0}
		k
		\xrightarrow{0}
		k
		\xrightarrow{0}
		k
		\to 0
	\end{displaymath}
	with copies of $k$ in nonpositive degrees.
	Hence, for every $j\geq 0$,
	\begin{displaymath}
		\mathcal{H}^{-j} ( \mathbf{L}i^\ast  \mathbf{R}\operatorname{Hom}_A(k,A)) \cong k.
	\end{displaymath}
	On the other hand, $\mathbf{L}i^\ast k \cong k\otimes_A^{\mathbf{L}}k$
	and $\mathbf{L}i^\ast A\cong k$.
	Since $k$ is a field, $\mathbf{R}\operatorname{Hom}_k ( k\otimes_A^{\mathbf{L}}k,  k)$ is represented by
	\begin{displaymath}
		0
		\to k
		\xrightarrow{0} k
		\xrightarrow{0} k
		\xrightarrow{0} \cdots
	\end{displaymath}
	with copies of $k$ in nonnegative degrees.
	In particular,
	\begin{displaymath}
		\mathcal{H}^{-1}(\mathbf{R}\operatorname{Hom}_k ( \mathbf{L}i^\ast k, \mathbf{L}i^\ast A))
		\cong 0,
	\end{displaymath}
	whereas
	\begin{displaymath}
		\mathcal{H}^{-1} (\mathbf{L}i^\ast \mathbf{R}\operatorname{Hom}_A(k,A)
		) \cong k.
	\end{displaymath}
	Thus, the canonical base change morphism
	\begin{displaymath}
		\mathbf{L}i^\ast
		\mathbf{R}\operatorname{Hom}_A(k,A)
		\to
		\mathbf{R}\operatorname{Hom}_k
		(\mathbf{L}i^\ast k, \mathbf{L}i^\ast A)
	\end{displaymath}
	is not an isomorphism.
```

### rem:FMP_is_equivalence_relation — Remark 2.27  (label rem:FMP_is_equivalence_relation)

```tex
\label{rem:FMP_is_equivalence_relation}
	Let $S$ be a Noetherian algebraic space.
	Fourier--Mukai partnership is an equivalence relation on the class of proper flat morphisms of Noetherian algebraic spaces over $S$ for it is:
	\begin{itemize}
		\item Reflexive: by \Cref{lem:funct_on_kernel}, for $\mathbf{R}\Delta_\ast \mathcal{O}_Y$ is bounded pseudocoherent by \cite[\href{https://stacks.math.columbia.edu/tag/08GK}{Tag 08GK}]{StacksProject}.
		\item Transitive: Suppose $D_{\operatorname{qc}}(Y_1)\xrightarrow{\Phi_{K_1}}D_{\operatorname{qc}}(Y_2)\xrightarrow{\Phi_{K_2}}D_{\operatorname{qc}}(Y_3)$ are Fourier--Mukai equivalences over $S$, where $K_1,K_2$ are bounded pseudocoherent.
		On the one hand, the convolution of pseudocoherent kernels is pseudocoherent by \cite[\href{https://stacks.math.columbia.edu/tag/08H4}{Tags 08H4}, \href{https://stacks.math.columbia.edu/tag/09J9}{09J9}, and \href{https://stacks.math.columbia.edu/tag/0D0R}{0D0R}]{StacksProject}.
		On the other hand, $\Phi_{K_2 \star K_1}$ is also an equivalence (\Cref{lem:convolution}) and thus $K_2\star K_1\in D^b_{\operatorname{coh}}(Y_1\times_S Y_3)$ by \Cref{rem:pseudocoherent_kernel_inducing_equiv_is_bounded}.
		\item Symmetric: If $\Phi_{K}\colon D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ is an equivalence, it suffices to see it has an adjoint that is also a Fourier--Mukai functor, \Cref{def:adj_equiv}.
		To see $\Phi_K$ has a right (resp.\ left) adjoint, by \Cref{prop:right_adjoint_pullback} (resp.\ by \Cref{lem:left_adjoint}) it suffices to see that $K$ is relatively perfect over $Y_2$ (resp.\ over $Y_1$). This follows from \Cref{prop:preservation_of_perfect,prop:stacky_all_coincide}, for an equivalence preserves compact objects and these coincide with perfect complexes \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}
		(resp.\ by \Cref{rem:rel_perfect_is_free}, which requires weak approximability, plus \Cref{prop:preservation_of_dbcoh}).
	\end{itemize}
```

### rmk:topological_fact_for_stacks — Remark 3.11  (label rmk:topological_fact_for_stacks)

```tex
\label{rmk:topological_fact_for_stacks}
	By \cite[\href{https://stacks.math.columbia.edu/tag/03I7}{Tag 03I7}]{StacksProject}, a quasi-separated algebraic space is decent.
	Moreover, \cite[\href{https://stacks.math.columbia.edu/tag/03K3}{Tag 03K3}]{StacksProject} shows that a decent algebraic space has a Kolmogorov underlying topological space.
	Also, from \cite[\href{https://stacks.math.columbia.edu/tag/005E}{Tag 005E}]{StacksProject}, any nonempty quasi-compact Kolmogorov topological space contains a closed point.
	Hence, any $p\in |X|$ is the generalization of a closed point $p^\prime \in |X|$.
```

### rmk:relative_perfects1 — Remark 4.2 (1) (label rmk:relative_perfects)

```tex
\label{rmk:relative_perfects}
	\hfill
	\begin{enumerate}[label=(\arabic*),ref=\theremark(\arabic*)]
		\item \label[remark]{rmk:relative_perfects1} Any object $E\in D_{\operatorname{qc}}(Y)$ which is $f$-perfect belongs to $D^b_{\operatorname{qc}}(Y)$.
		\item \label[remark]{rmk:relative_perfects2} Whereas \cite[3.1]{AlonsoTarrio/JeremiasLopez/SanchodeSalas:2023} requires $E$ to be pseudocoherent, we don't do this in \Cref{def:relative_perf_stacks}.
		Indeed, the results of this section hold without this extra hypothesis.
		Later on we will only consider relatively perfect complexes that are also pseudocoherent.
		\item \label[remark]{rmk:relative_perfects3} Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic spaces.
		We claim that for any $E$ is $f$-perfect if, and only if, there exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in \operatorname{Qcoh}(X)$.
		This is akin to \cite[Lemma 3.1]{GuisadoVillalgordo/Lank/ManaliRahul/Pavic:2025}. 
		First, suppose that $E\otimes^{\mathbf{L}} \mathbf{L}f^\ast  D^b_{\operatorname{qc}}(X) \subseteq D^b_{\operatorname{qc}}(Y)$.
		Assume the contrary.
		Then for each $n \geq 1$ there exists an $M_n\in \operatorname{Qcoh}(X)$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M_n)\not\cong 0$ for some $j\not\in [-n,n]$.
		Set $M:= \oplus_{n\geq 1} M_n$.
		By hypothesis, $E\otimes^{\mathbf{L}} \mathbf{L}f^\ast  M \in D^b_{\operatorname{qc}}(Y)$, and hence there exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$.
		Since $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M_n)$ is a direct summand of $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)$ for each $n\geq 1$, $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M_n)\cong 0$ for all $j\not\in [a,b]$ and $n\geq 1$.
		This leads to a contradiction.
		Indeed, for $n> \max\{|a|,|b|\}$ there exists $j\not\in [-n,n]$ with
		$\mathcal{H}^j(E\otimes^{\mathbf{L}} \mathbf{L}f^\ast M_n)\not\cong 0$.
		Next, suppose there exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in \operatorname{Qcoh}(X)$.
		It is straightforward to check that $B$ is finitely built by its cohomology sheaves $\mathcal{H}^i (B)$ for $B\in D^b_{\operatorname{qc}}(X)$ (see e.g.\ \cite[Lemma 2.5]{GuisadoVillalgordo/Lank/ManaliRahul/Pavic:2025}).
		Moreover, the hypothesis implies $E\otimes^{\mathbf{L}} \mathbf{L}f^\ast \mathcal{H}^i (B) \in D^b_{\operatorname{qc}}(Y)$ for all $i\in \mathbb{Z}$ and for $B\in D^b_{\operatorname{qc}}(X)$.
		
		Since $B\in \langle \{ \mathcal{H}^i (B) \}_{i\in\mathbb{Z}} \rangle$ for $B\in D^b_{\operatorname{qc}}(X)$ and $D^b_{\operatorname{qc}}(Y)$ is a thick subcategory of $D_{\operatorname{qc}}(Y)$, it follows that for $B\in D^b_{\operatorname{qc}}(X)$,
		\begin{displaymath}
			E\otimes^{\mathbf{L}} \mathbf{L} f^\ast B\in \langle \{ E\otimes^{\mathbf{L}} \mathbf{L} f^\ast \mathcal{H}^i (B) \}_{i\in \mathbb{Z}} \rangle\subseteq D^b_{\operatorname{qc}}(Y).
		\end{displaymath}
		This completes the proof.
		\item \label[remark]{rmk:relative_perfects4} Recall that a morphism $f\colon Y\to X$ of quasi-compact quasi-separated algebraic spaces has \textbf{finite tor-dimension} if there exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in \operatorname{Qcoh}(X)$.
		Hence, by \eqref{rmk:relative_perfects3}, $\mathcal{O}_Y$ is $f$-perfect if, and only if, $f$ has finite tor-dimension. 
		In such a case, it follows from \Cref{prop:perfectness} that every perfect complex on $Y$ is $f$-perfect.
		Conversely, if every perfect complex on $Y$ is $f$-perfect, then so is $\mathcal{O}_Y$, and hence $f$ is of finite tor-dimension.
	\end{enumerate}
```

### rmk:relative_perfects2 — Remark 4.2 (2) (label rmk:relative_perfects)

The same TeX as `rmk:relative_perfects1`.

### rmk:relative_perfects3 — Remark 4.2 (3) (label rmk:relative_perfects)

The same TeX as `rmk:relative_perfects1`.

### rmk:relative_perfects4 — Remark 4.2 (4) (label rmk:relative_perfects)

The same TeX as `rmk:relative_perfects1`.

### rmk:quasi-perfect_morphisms — Remark 5.2  (label rmk:quasi-perfect_morphisms)

```tex
\label{rmk:quasi-perfect_morphisms}
	Recall that $f$ is \textbf{quasi-perfect} if $\mathbf{R}f_\ast$ sends perfect complexes to perfect complexes \cite{Lipman/Neeman:2007}.
	Hence, $f$ is quasi-perfect if, and only if, $\mathcal{O}_Y$ is $f$-quasi-perfect.
	In other words, \Cref{def:quasi_perf} is a relative version of this notion for objects of $D_{\operatorname{qc}}(Y)$.
	For proper morphisms of Noetherian algebraic spaces, quasi-perfectness can be checked on the \'{e}tale local rings of the target, their completions, and their (strict) Henselizations, and the locus over which a proper morphism is quasi-perfect is open \cite{DeDeyn/Lank/ManaliRahul:2025b}.
```

### 5.5 — Remark 5.5  (label None)

```tex
\Cref{lem:neeman2023cor5_10} is a version of \cite[Corollary 5.10]{Neeman:2023} for the small \'{e}tale site.
```

### ex:relative_perfect_and_quasi_do_not_coincide — Example 5.8  (label ex:relative_perfect_and_quasi_do_not_coincide)

```tex
\label{ex:relative_perfect_and_quasi_do_not_coincide}
	The two notions of $f$-perfect and $f$-quasi-perfectness do not coincide in general.
	For example, any morphism to a field has structure sheaves being $f$-perfect.
	However, if the morphism is not proper, structure sheaves need not be $f$-quasi-perfect.
```

### prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor — Proposition 5.12  (label prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor)

```tex
\label{prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor}
	Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic spaces.
	If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then for all $G,B\in D_{\operatorname{qc}}(X)$ the canonical morphism
	\begin{displaymath}
		\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times G) \otimes^{\mathbf{L}} \mathbf{L}f^\ast B \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E, f^\times (G\otimes^{\mathbf{L}} B)),
	\end{displaymath}
	which is natural in $G$ and $B$, is an isomorphism.
```

### 5.17 — Remark 5.17  (label None)

```tex
A variation of \Cref{prop:ballard_quasi_perfect_involution} for $f^!$ is proved in \Cref{lem:involution_for_f_perfect}.
```

### rem:pseudocoherent_kernel_inducing_equiv_is_bounded — Remark 6.3  (label rem:pseudocoherent_kernel_inducing_equiv_is_bounded)

```tex
\label{rem:pseudocoherent_kernel_inducing_equiv_is_bounded}
	Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces for $i=1,2$.
	Let $K\in D_{\operatorname{coh}}^-(Y_1\times_SY_2)$.
	If the Fourier--Mukai transform $\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ is an equivalence,
	then $K\in D_{\operatorname{coh}}^b(Y_1\times_SY_2)$.
	By \Cref{rmk:relative_perfects1}, it suffices to see $K$ is relatively perfect over $Y_2$.
	Indeed, an equivalence preserves compact objects, which on $Y_i$ coincide with the perfect complexes \cite[\href{https://stacks.math.columbia.edu/tag/09M8}{Tag 09M8}]{StacksProject}.
	Now combine \Cref{prop:preservation_of_perfect,prop:stacky_all_coincide}.
	Alternatively, using weak approximability, one can also show that $K$ is relatively perfect over $Y_1$, see \Cref{rem:rel_perfect_is_free,prop:preservation_of_dbcoh}.
```

### 6.6 — Remark 6.6  (label None)

```tex
\Cref{lem:perfectness_via_coherence} implicitly appears in the proof of \cite[Lemma 3.4]{Dutta/Lank/ManaliRahul:2025} when loc.\ cit.\ references \cite[Theorem 2.3(3)]{AlonsoTarrio/JeremiasLopez/SanchodeSalas:2023}.
```

### rmk:fm_cube_pullback — Remark 6.9  (label rmk:fm_cube_pullback)

```tex
\label{rmk:fm_cube_pullback}
	Consider \Cref{setup:fm_cube_pullback} with $t$ a quasi-affine morphism. By base change, $t^\prime$ and each $t_i$ are quasi-affine.
	Moreover, base change implies each algebraic space in the cube is Noetherian.
	Note that $D_{\operatorname{qc}}(Y_1)$ and $D_{\operatorname{qc}}(Y_2)$ are respectively compactly generated by some $G_1$ and $G_2$.
	Hence, \Cref{lem:neeman2023cor5_10} shows that $D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is compactly generated by $\mathbf{L}(p_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast G_2$.
	Furthermore, from \Cref{lem:pullback_compact_generator}, we have that $D_{\operatorname{qc}}(Y_1\times_{S} T)$, $D_{\operatorname{qc}}(Y_2\times_{S} T)$, and $D_{\operatorname{qc}}(Y_1\times_{S} T\times_{S} Y_2)$ are respectively compactly generated by $\mathbf{L}t_1^\ast G_1$, $\mathbf{L}t_2^\ast G_2$, and $\mathbf{L}(t^\prime)^\ast (\mathbf{L}(p_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast G_2)$.
```

### ex:relative_perf_counterexample — Example 6.17  (label ex:relative_perf_counterexample)

```tex
\label{ex:relative_perf_counterexample}
	Set $S=\operatorname{Spec}(\mathbb{Z})$.
	Let $Y_1=Y_2=S$ with $f_1$ and $f_2$ the identity.
	Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$.
	For each $n\geq 1$, denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed immersion.
	Consider
	\begin{displaymath}
		K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast \mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S).
	\end{displaymath}
	Let $t\colon \operatorname{Spec}(k)\to S$ be a representative of a point $p\in |S|$.
	If $p\not\in \{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)}$.
	If $p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$.
	In either case, $\mathbf{L}t^\ast K \in D^b_{\operatorname{coh}}(\operatorname{Spec}(k))$, and so $\mathbf{L}t^\ast K$ is relatively perfect over each factor $\operatorname{Spec}(k)$.
	However, $K$ is not bounded below, and so it is not relatively perfect over either factor $S$ (take $A = \mathcal{O}_S$ in \Cref{def:relative_perf_stacks}).
	Thus, the boundedness hypothesis in \Cref{prop:reflecting_bounded_pseudocoherence_perfectness}\eqref{prop:reflecting_bounded_pseudocoherence_perfectness2}, \eqref{prop:reflecting_bounded_pseudocoherence_perfectness3} and \Cref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine} cannot be dropped.
```

### rem:comparison_stacks_project — Remark 6.19  (label rem:comparison_stacks_project)

```tex
\label{rem:comparison_stacks_project}
	Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic spaces which is flat and locally of finite presentation.
	In \cite[\href{https://stacks.math.columbia.edu/tag/0DKN}{Tag 0DKN}]{StacksProject} (see also \cite{Lieblich:2006}), a pseudocoherent $E\in D(\mathcal{O}_Y)$ is called \textbf{$X$-perfect} if it locally has finite tor-dimension as an object of $D(f^{-1}\mathcal{O}_X)$.
	This agrees with $f$-perfectness.
	Indeed, both notions are \'{e}tale local (\Cref{thm:relative_perf_iff_smooth_locally} and \cite[\href{https://stacks.math.columbia.edu/tag/0DKQ}{Tag 0DKQ}]{StacksProject}), and so one can apply \cite[Proposition 3.1]{GuisadoVillalgordo/Lank/ManaliRahul/Pavic:2025}.
	Unlike the Stacks Project, \Cref{def:relative_perf_stacks} requires neither flatness nor pseudocoherence.
	In the flat case, \cite[\href{https://stacks.math.columbia.edu/tag/0DKT}{Tags 0DKT}, \href{https://stacks.math.columbia.edu/tag/0DKX}{0DKX}, \href{https://stacks.math.columbia.edu/tag/0GFK}{0GFK}, and \href{https://stacks.math.columbia.edu/tag/0GFL}{0GFL}]{StacksProject} yield alternative proofs of parts of \Cref{thm:stacky_all_coincide,introthm:base_change}.
	Our proofs are independent and work with $t$-structures.
```

### rem:mate_of_iso_needs_not_be_iso — Remark 7.5 (2) (label None)

```tex
\hfill
	\begin{enumerate}[label=(\arabic*),ref=\theremark(\arabic*)]
		\item \label{rem:unit_counit_is_mate} The unit of an adjunction is the right mate of the identity transformation of the left adjoint
		(dually, the analogous is true for the counit by swapping `left' and `right').
		More precisely: Let $(F,G,\eta,\epsilon)$ be an adjunction.
		Then the two pairs $(\operatorname{id}_F,\eta)$ and $(\epsilon,\operatorname{id}_G)$ are mates respectively under the diagrams
		\begin{displaymath}
			
			\begin{tikzcd}
				{\mathcal{C}} & {\mathcal{C}} &&& {\mathcal{D}} & {\mathcal{C}} \\
				{\mathcal{C}} & {\mathcal{D}} &&& {\mathcal{D}} & {\mathcal{D}\mathrlap{.}}
				\arrow["{1_{\mathcal{C}}}", from=1-1, to=1-2]
				\arrow[""{name=0, anchor=center, inner sep=0}, "{1_{\mathcal{C}}}"', curve={height=6pt}, from=1-1, to=2-1]
				\arrow[""{name=1, anchor=center, inner sep=0}, "F"', curve={height=6pt}, from=1-2, to=2-2]
				\arrow["G", from=1-5, to=1-6]
				\arrow[""{name=2, anchor=center, inner sep=0}, "{1_\mathcal{D}}"', curve={height=6pt}, from=1-5, to=2-5]
				\arrow[""{name=3, anchor=center, inner sep=0}, "F"', curve={height=6pt}, from=1-6, to=2-6]
				\arrow[""{name=4, anchor=center, inner sep=0}, "{1_{\mathcal{C}}}"', curve={height=6pt}, from=2-1, to=1-1]
				\arrow["F"', from=2-1, to=2-2]
				\arrow[""{name=5, anchor=center, inner sep=0}, "G"', curve={height=6pt}, from=2-2, to=1-2]
				\arrow[""{name=6, anchor=center, inner sep=0}, "{1_\mathcal{D}}"', curve={height=6pt}, from=2-5, to=1-5]
				\arrow["{1_\mathcal{D}}"', from=2-5, to=2-6]
				\arrow[""{name=7, anchor=center, inner sep=0}, "G"', curve={height=6pt}, from=2-6, to=1-6]
				\arrow["\dashv"{description}, draw=none, from=0, to=4]
				\arrow["\dashv"{description}, draw=none, from=1, to=5]
				\arrow["\dashv"{description}, draw=none, from=2, to=6]
				\arrow["\dashv"{description}, draw=none, from=3, to=7]
				\arrow["{\textrm{\normalsize and}}"{description}, draw=none, from=5, to=2]
			\end{tikzcd}
		\end{displaymath}

		\item \label{rem:mate_of_iso_needs_not_be_iso} It is not true in general that the mate of an isomorphism is an isomorphism.
		By \ref{rem:unit_counit_is_mate}, any adjunction whose unit or counit is not an isomorphism is an example of such behaviour (consider e.g.\ the free-forgetful adjunction of sets and groups).
		Nonetheless, see \Cref{lem:when_mate_correspondence_preserves_isos}.
		In the geometric setting, to show that a certain mate is an isomorphism, one requires extra geometric conditions, see e.g.\ \Cref{lem:base_change_relative_formula,lem:characterize_tor-independence}.
	\end{enumerate}
```

### 7.16 — Remark 7.16  (label None)

```tex
In \cite[Example 4.4]{Bergh/Schnurer:2020} and \cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject} we find two different definitions for \eqref{eq:upper_star_upper_cross}.
	\Cref{def:upper_star_upper_cross_bc} shows these two are the same.
	Indeed, \ref{def:upper_star_upper_cross_bc1} is exactly the definition of the $^\ast$-$^\times$ base change morphism given in \cite[Example 4.4]{Bergh/Schnurer:2020}.
	On the other hand,
	\ref{def:upper_star_upper_cross_bc2} made out explicit is the composite
	\begin{equation}
		\label{eq:base_change_mate_formula}
		\begin{aligned}
			\mathbf{L}(q^\prime)^\ast p^\times
			&\xrightarrow{ \mathbf{L}(q^\prime)^\ast p^\times(\eta_q)}
			\mathbf{L}(q^\prime)^\ast p^\times\mathbf{R}q_\ast\mathbf{L}q^\ast
			\\&\xrightarrow{\mathbf{L}(q^\prime)^\ast(\xi_\square^{-1}) \mathbf{L}q^\ast} \mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast (p^\prime)^\times \mathbf{L}q^\ast
			\\&\xrightarrow{ \epsilon_{q^\prime} (p^\prime)^\times \mathbf{L}q^\ast}
			(p^\prime)^\times\mathbf{L}q^\ast,
		\end{aligned}
	\end{equation}
	where $\eta_q\colon 1\to\mathbf{R}q_\ast\mathbf{L}q^\ast$ is the unit of
	$\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$, and $\epsilon_{q^\prime}\colon \mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast \to 1$ is the counit of
	$\mathbf{L}(q^\prime)^\ast \dashv\mathbf{R}q^\prime_\ast$.
	The composite \eqref{eq:base_change_mate_formula} is exactly \cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject};
	this coincides with the description given in \cite[Exercise (3.10.4) (b)$^\prime$]{Lipman:2009}.
```

### rem:hor_pasting_bc1 — Remark 7.18 (1) (label None)

```tex
\hfill
	\begin{enumerate}[label=(\arabic*), ref=\theremark(\arabic*)]
		\item \label[remark]{rem:hor_pasting_bc1}
		\ref{lem:upper_star_lower_star_pastes_horizontally} is
		\cite[(3.7.2) (iii)]{Lipman:2009}
		and \cite[\href{https://stacks.math.columbia.edu/tag/0E47}{Tag 0E47}]{StacksProject},
		whereas \ref{lem:lower_star_upper_cross_pastes_horizontally} is claimed without proof at the end of the proof of \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}.
		Our proofs for each claim make an explicit use of theory of mates, materialized in the form of \Cref{lem:mates_double_cat_iso}.
		\item \label[remark]{rem:hor_pasting_bc2}
		The analogous statement to \Cref{lem:upper_star_lower_star_pastes_horizontally} for vertical pasting of fibered squares holds, see
		\cite[\href{https://stacks.math.columbia.edu/tag/0E46}{Tag 0E46}]{StacksProject}
		or \cite[(3.7.2) (ii)]{Lipman:2009}.\footref{fn:lipman_is_formal}
	\end{enumerate}
```

### rem:hor_pasting_bc2 — Remark 7.18 (2) (label None)

The same TeX as `rem:hor_pasting_bc1`.

### rem:hor_pasting_beta1 — Remark 7.22 (1) (label None)

```tex
\hfill
	\begin{enumerate}[label=(\arabic*), ref=\theremark(\arabic*)]
		\item \label[remark]{rem:hor_pasting_beta1}
		\Cref{lem:upper_star_upper_cross_pastes_horizontally} is the compatibility proven in \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}, whose proof strategy is our second proof.
		The proof above makes explicit the mate operations
		entering the construction,
		building each subsequent pair of mates upon the previous one.
		\item \label[remark]{rem:hor_pasting_beta2}
		The analogous statement to \Cref{lem:upper_star_upper_cross_pastes_horizontally} for vertical pasting of fibered squares holds
		\cite[\href{https://stacks.math.columbia.edu/tag/0E5E}{Tag 0E5E}]{StacksProject}.
	\end{enumerate}
```

### rem:hor_pasting_beta2 — Remark 7.22 (2) (label None)

The same TeX as `rem:hor_pasting_beta1`.

### rem:abstract_nonsense_for_base_change1 — Remark 7.23 (1) (label rem:abstract_nonsense_for_base_change)

```tex
\label{rem:abstract_nonsense_for_base_change}
	\Cref{def:upper_star_lower_star_bc,def:lower_star_upper_cross_bc,lem:pseudofunctoriality_isos_are_conjugate,lem:base_change_mates_pasting,lem:tor-independence_and_beta_pasting,def:upper_star_upper_cross_bc} are formal,
	and therefore replicable in higher generality.
	Let $\mathbf{S}$ be a category.
	\begin{enumerate}
		\item \label{rem:abstract_nonsense_for_base_change1}
		A pair $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}})$ with $^{\boldsymbol{\ast}}$ and $_{\boldsymbol{\ast}}$ respectively a contravariant and covariant pseudofunctor on $\mathbf{S}$
		is said to be adjoint if \cite[(3.6.7) (d)]{Lipman:2009} holds.
		Note that \cite[(3.6.7) (d) (iii)]{Lipman:2009} just means that the isomorphisms $f^\ast g^\ast \to (gf)^\ast$ and $(gf)_\ast\to g_\ast f_\ast$ are conjugate to each other,
		for \cite[(3.6.2) and (3.6.2)\textsuperscript{\textsf{op}}]{Lipman:2009}) corresponds to \ref{lem:morph_adj3} and \ref{lem:morph_adj2}, respectively.
		\item \label{rem:abstract_nonsense_for_base_change2}
		A pair $(_{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$ with $_{\boldsymbol{\ast}}$ and $^{\boldsymbol{\times}}$ respectively a covariant and contravariant pseudofunctor on $\mathbf{S}$ is said to be adjoint if:
		\begin{enumerate}[label=(\roman*)]
			\item $\mathbf{X}_{\boldsymbol{\ast}}=\mathbf{X}^{\boldsymbol{\times}}$ for all objects $X$ in $\mathbf{S}$.
			\item For every $f\colon X\to Y$ in $\mathbf{S}$ there are bifunctorial isomorphisms
			\begin{displaymath}
				\operatorname{Hom}_{\mathbf{Y}_{\boldsymbol{\ast}}}(f_\ast C,D)
				\cong
				\operatorname{Hom}_{\mathbf{X}^{\boldsymbol{\times}}}(C, f^\times D)
				\qquad
				(C\in \mathbf{X}_{\boldsymbol{\ast}},
				D\in \mathbf{Y}^{\boldsymbol{\times}}),
			\end{displaymath}
			i.e.\ the functor
			$f_\ast\colon \mathbf{X}_{\boldsymbol{\ast}}\to \mathbf{Y}_{\boldsymbol{\ast}}$
			is left adjoint to
			$f^\times\colon \mathbf{Y}^{\boldsymbol{\times}}\to \mathbf{X}^{\boldsymbol{\times}}$.
			\item The isomorphisms $(gf)_\ast\to g_\ast f_\ast$ and $f^\times g^\times\to (gf)^\times$ are conjugate to each other.
		\end{enumerate}
		\item \label{rem:abstract_nonsense_for_base_change3}
		Define an \textbf{adjoint triple of pseudofunctors} on a category $\mathbf{S}$ is a triple $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$ such that:
		\begin{enumerate}
			\item $^{\boldsymbol{\ast}}$ and $^{\boldsymbol{\times}}$ are contravariant pseudofunctors on $\mathbf{S}$.
			\item $_{\boldsymbol{\ast}}$ is a covariant pseudofunctor on $\mathbf{S}$.
			\item $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}})$ and $(_{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$ are adjoint pairs of pseudofunctors on $\mathbf{S}$ in the senses \eqref{rem:abstract_nonsense_for_base_change1} and \eqref{rem:abstract_nonsense_for_base_change2}, respectively.
		\end{enumerate}
		There is the following existence and uniqueness result:
		Suppose we have a contravariant $^{\boldsymbol{\ast}}$ or a covariant $_{\boldsymbol{\ast}}$ pseudofunctor on $\mathbf{S}$.
		Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$, there is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$.
		Then the data of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$.
		Indeed, this is a straight application of the argument in \cite[(3.6.8.1) and its dual]{Lipman:2009}.
		Two instances where this result applies to are $D_{\operatorname{qc}}$ for quasi-compact separated schemes \cite[(3.10), first paragraph]{Lipman:2009} or for quasi-compact quasi-separated algebraic spaces, \Cref{lem:spacey_Lipman_Hashimoto}.

		\item \label{rem:abstract_nonsense_for_base_change4}
		(\textsc{Duality principle for adjoint triples of pseudofunctors}):\footnote{Although similar in spirit to \cite[(3.6.9)]{Lipman:2009}, this is not the same as `applying twice' the duality principle for adjoint pairs in loc.\ cit.,
		one for $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}})$ and another time for $(_{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$.
		The latter procedure spits out a triple of signature covariant-contravariant-covariant,
		but we defined \eqref{rem:abstract_nonsense_for_base_change3} to be of signature contravariant-covariant-contravariant.
		Also, \cite[(3.6.9)]{Lipman:2009} for a pair spits out pseudofunctors on $\mathbf{S}^{\operatorname{op}}$, whereas our duality principle for triples spits out pseudofunctors on $\mathbf{S}$.}
		Given an adjoint triple of pseudofunctors $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$ on $\mathbf{S}$,
		we define another adjoint triple of pseudofunctors
		$(^{\boldsymbol{\star}},\, _{\boldsymbol{\star}},\, ^{\boldsymbol{+}})$ on $\mathbf{S}$
		in the following way:
		\begin{displaymath}
			\mathbf{X}^{\boldsymbol{\star}}:=(\mathbf{X}^{\boldsymbol{\times}})^{\operatorname{op}},
			\qquad
			\mathbf{X}_{\boldsymbol{\star}}:=(\mathbf{X}_{\boldsymbol{\ast}})^{\operatorname{op}},
			\qquad
			\mathbf{X}^{\boldsymbol{+}}:=(\mathbf{X}^{\boldsymbol{\ast}})^{\operatorname{op}},
		\end{displaymath}
		for objects $X\in\mathbf{S}$, and
		\begin{displaymath}
			\begin{gathered}
				f^\star:=(f^\times)^{\operatorname{op}}\colon
				(\mathbf{Y}^{\boldsymbol{\times}})^{\operatorname{op}}\to
				(\mathbf{X}^{\boldsymbol{\times}})^{\operatorname{op}},\\
				f_\star:=(f_\ast)^{\operatorname{op}}\colon
				(\mathbf{X}_{\boldsymbol{\ast}})^{\operatorname{op}}\to
				(\mathbf{Y}_{\boldsymbol{\ast}})^{\operatorname{op}},\\
				f^+:=(f^\ast)^{\operatorname{op}}\colon
				(\mathbf{Y}^{\boldsymbol{\ast}})^{\operatorname{op}}\to
				(\mathbf{X}^{\boldsymbol{\ast}})^{\operatorname{op}},
			\end{gathered}
		\end{displaymath}
		for each map $f\colon X\to Y$ in $\mathbf{S}$.
		It follows that:

		\emph{Each diagram built up from the basic data defining adjoint
		triples can be interpreted in the dual context, giving rise to a `dual' diagram,
		obtained by swapping $^{\boldsymbol{\ast}}$ with $^{\boldsymbol{\times}}$ (while keeping $_{\boldsymbol{\ast}}$ fixed) and reversing arrows accordingly, etc., etc.}

		\item The notion \eqref{rem:abstract_nonsense_for_base_change1} has monoidal and triangulated refinements \cite[(3.6.7) (d), (iv, v)]{Lipman:2009}.
		Similarly, so do \eqref{rem:abstract_nonsense_for_base_change2}, \eqref{rem:abstract_nonsense_for_base_change3} and \eqref{rem:abstract_nonsense_for_base_change4}.

		\item \label{rem:abstract_nonsense_for_base_change6}
		Let $(^{\boldsymbol{\ast}},\, _{\boldsymbol{\ast}},\, ^{\boldsymbol{\times}})$ be an adjoint triple of pseudofunctors.
		Then \Cref{def:upper_star_lower_star_bc,def:lower_star_upper_cross_bc,def:upper_star_upper_cross_bc} can be defined in this case.
		Under duality, \eqref{rem:abstract_nonsense_for_base_change4}, it happens that $\vartheta_\square$ and $\xi_\square$ get swapped, while $\beta_\square$ is self-dual.
		The proof of \Cref{lem:upper_star_lower_star_pastes_horizontally} works verbatim in this generality.
		Therefore, by duality, the proof of \Cref{lem:lower_star_upper_cross_pastes_horizontally} follows on the nose in this more general setting.\footnote{This is probably what it is meant towards the end of proof \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject} when it is said that the pasting result for $\xi_\square$ is dual to that of $\vartheta_\square$.}
		Similarly, the proof of \Cref{lem:upper_star_upper_cross_pastes_horizontally} also works verbatim in this general case.
	\end{enumerate}
```

### rem:abstract_nonsense_for_base_change2 — Remark 7.23 (2) (label rem:abstract_nonsense_for_base_change)

The same TeX as `rem:abstract_nonsense_for_base_change1`.

### rem:abstract_nonsense_for_base_change3 — Remark 7.23 (3) (label rem:abstract_nonsense_for_base_change)

The same TeX as `rem:abstract_nonsense_for_base_change1`.

### rem:abstract_nonsense_for_base_change4 — Remark 7.23 (4) (label rem:abstract_nonsense_for_base_change)

The same TeX as `rem:abstract_nonsense_for_base_change1`.

### rem:abstract_nonsense_for_base_change6 — Remark 7.23 (6) (label rem:abstract_nonsense_for_base_change)

The same TeX as `rem:abstract_nonsense_for_base_change1`.

### 8.2 — Remark 8.2  (label None)

```tex
\Cref{def:homologically_reflexive} is an analog of \cite[Definition 1.3.1]{Avramov/Iyengar/Lipman:2011}.
	For convenience, we recall that the canonical morphism is obtained via the following sequence of adjunctions:
	\begin{displaymath}
		\begin{aligned}
			\operatorname{Hom} ( \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) , \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) )
			&\cong \operatorname{Hom} ( \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) \otimes^{\mathbf{L}} E , A )
			\\&\cong \operatorname{Hom} ( E \otimes^{\mathbf{L}} \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) , A)
			\\&\cong \operatorname{Hom}(E, \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, A ) , A )).
		\end{aligned}
	\end{displaymath}
	Take the morphism obtained from the identity of $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A)$.
```

### ex:relative_dualizing_is_bounded — Example 8.4  (label ex:relative_dualizing_is_bounded)

```tex
\label{ex:relative_dualizing_is_bounded}
	Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
	Then $f^! \mathcal{O}_X \in D^b_{\operatorname{coh}}(Y)$.
	Indeed, flatness of $f$ implies $\mathcal{O}_Y$ is $f$-perfect.
	Hence, by \Cref{prop:stacky_all_coincide}, $\mathbf{R}f_\ast \operatorname{Perf}(Y)\subseteq \operatorname{Perf}(X)$.
	By \Cref{lem:upper_shriek_coherent_cohomology}, $f^! \mathcal{O}_X \in D^+_{\operatorname{coh}}(Y)$.
	It suffices to check that $f^! \mathcal{O}_X \in D^-_{\operatorname{coh}}(Y)$.
	Choose a compact generator $G\in\operatorname{Perf}(Y)$.
	By adjunction, for any $n\in \mathbb{Z}$,
	\begin{displaymath}
		\operatorname{Hom}(G[n],f^! \mathcal{O}_X)
		\cong \operatorname{Hom}(\mathbf{R}f_\ast G[n] , \mathcal{O}_X).
	\end{displaymath}
	Applying \cite[\href{https://stacks.math.columbia.edu/tag/0GFH}{Tag 0GFH}]{StacksProject}, it follows that $\operatorname{Hom}(G[n],f^! \mathcal{O}_X) \cong 0$ for $n \ll 0$, and hence, $f^! \mathcal{O}_X \in D^-_{\operatorname{coh}}(Y)$.
```

### 10.3 — Remark 10.3  (label None)

```tex
The compatibility of \Cref{lem:integral_transform_is_morphism_of_adjoints} also appears in \cite[Lemma 5.6(3)]{Hall/Priver:2024}.
	We provide a detailed proof here.
```

### 10.4 — Remark 10.4  (label None)

```tex
Assume the hypothesis of \Cref{lem:integral_transform_is_morphism_of_adjoints}.
	Denote by $\zeta^i$ the unit of $t_i^\ast \dashv (t_i)_\ast$ if $i\in\{1,2\}$.
	From \Cref{lem:morph_adj,lem:integral_transform_is_morphism_of_adjoints}, we have that the following diagram is commutative:
	\begin{equation}
		\label{eq:integral_transform_is_compatible_with_units_of_upper_and_lower_stars}
		
		\begin{tikzcd}
			{\Phi_K} & {(t_2)_\ast t_2^\ast \Phi_K} \\
			{\Phi_K (t_1)_\ast t_1^\ast} & {(t_2)_\ast \Phi_{(t^\prime)^\ast K}t_1^\ast .}
			\arrow["{\zeta^2_{\Phi_K}}", from=1-1, to=1-2]
			\arrow["{\Phi_K(\zeta^1)}"', from=1-1, to=2-1]
			\arrow["{(t_2)_\ast (\alpha^K)}", from=1-2, to=2-2]
			\arrow["{\beta^K_{t_1^\ast}}", from=2-1, to=2-2]
		\end{tikzcd}
	\end{equation}
```

### 10.6 — Remark 10.6  (label None)

```tex
\Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms} does not follow formally merely because $\alpha^{K^r}$ is an isomorphism.
	Indeed, a mate correspondence need not preserve invertibility, see \Cref{rem:mate_of_iso_needs_not_be_iso}.
	A similar result is \cite[Proposition 4.9]{Bergh/Schnurer:2020},
	stated for $t$ flat and $K$ perfect.
	The argument in loc.\ cit.\ breaks down if any of these two hypotheses is removed.
```

### rem:ff_descent — Remark 10.7  (label rem:ff_descent)

```tex
\label{rem:ff_descent}
	Consider the situation as in \Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms}.
	Denote $\epsilon$ and $\epsilon^\prime $ respectively for the counits of the adjunctions $\Phi_K\dashv\Phi_{K^r }$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K}\dashv\Phi_{\mathbf{L}(t^\prime)^\ast K^r }$.
	By \Cref{lem:morph_adj}, it follows that
	\begin{equation}
		\label{eq:ff_descent1}
		\Phi_{\mathbf{L}(t^\prime)^\ast K^r} (\lambda^K) \circ \eta^\prime \mathbf{L}t^\ast_1 = \alpha^{K^r} \Phi_K \circ \mathbf{L}t^\ast_1 (\eta)
	\end{equation}
	and
	\begin{equation}
		\label{eq:ff_descent2}
		\mathbf{L}t^\ast_2 (\epsilon) \circ \lambda^K\Phi_{K^r} = \epsilon^\prime \mathbf{L}t_2^\ast \circ \Phi_{\mathbf{L}(t^\prime)^\ast K} (\alpha^{K^r}).
	\end{equation}
	In other words, for $E\in D_{\operatorname{qc}}(Y_1)$ and $A\in D_{\operatorname{qc}}(Y_2)$, the diagrams
	\begin{displaymath}
		
		\begin{tikzcd}[column sep=large,row sep=large]
			\mathbf{L}t_1^\ast E
			\arrow[r,"\eta^\prime_{\mathbf{L}t_1^\ast E}"]
			\arrow[d,"\mathbf{L}t_1^\ast (\eta_E)"']
			&
			\Phi_{\mathbf{L}(t^\prime)^\ast K^r}
			\Phi_{\mathbf{L}(t^\prime)^\ast K}
			(\mathbf{L}t_1^\ast E)
			\arrow[d,"\Phi_{\mathbf{L}(t^\prime)^\ast K^r}(\lambda^K_E)"]
			\\
			\mathbf{L}t_1^\ast \Phi_{K^r}\Phi_K(E)
			\arrow[r,"\alpha^{K^r}_{\Phi_K(E)}"']
			&
			\Phi_{\mathbf{L}(t^\prime)^\ast K^r}
			\mathbf{L}t_2^\ast \Phi_K(E)
		\end{tikzcd}
	\end{displaymath}
	and
	\begin{displaymath}
		
		\begin{tikzcd}[column sep=large,row sep=large]
			\Phi_{\mathbf{L}(t^\prime)^\ast K}
			\mathbf{L}t_1^\ast \Phi_{K^r}(A)
			\arrow[r,"\lambda^K_{\Phi_{K^r}(A)}"]
			\arrow[d,"\Phi_{\mathbf{L}(t^\prime)^\ast K}(\alpha^{K^r}_A)"']
			&
			\mathbf{L}t_2^\ast \Phi_K\Phi_{K^r}(A)
			\arrow[d,"\mathbf{L}t_2^\ast (\epsilon_A)"]
			\\
			\Phi_{\mathbf{L}(t^\prime)^\ast K}
			\Phi_{\mathbf{L}(t^\prime)^\ast K^r}
			(\mathbf{L}t_2^\ast A)
			\arrow[r,"\epsilon^\prime_{\mathbf{L}t_2^\ast A}"']
			&
			\mathbf{L}t_2^\ast A
		\end{tikzcd}
	\end{displaymath}
	commute.
```

### 10.8 — Remark 10.8  (label None)

```tex
On a Noetherian algebraic space, any closed point can be represented by a morphism of finite type.
	See \cite[\href{https://stacks.math.columbia.edu/tag/0H1U}{Tags 0H1U} and \href{https://stacks.math.columbia.edu/tag/06QX}{06QX}]{StacksProject}.
```

### 10.10 — Remark 10.10  (label None)

```tex
The equivalence case of \Cref{lem:equivalences_induced} follows from \Cref{rmk:equivalences_induced},
	even without relative perfection assumptions on $K$.
	Nonetheless, \Cref{rmk:equivalences_induced} requires weak approximability.
	The following proof only uses generation techniques (plus the relative perfection assumptions) and can be seen as an alternative to the weak approximability argument.
```

### rem:elliptic_fibration — Reminder 11.2  (label rem:elliptic_fibration)

```tex
\label{rem:elliptic_fibration}
	Recall that an \textbf{elliptic $X$-fibration} is a proper Gorenstein morphism $Y \to X$ between Noetherian algebraic spaces such that for each $p\in |X|$ there is a representative $\operatorname{Spec}(k)\to X$ of $p$ such that $Y \times_X \operatorname{Spec}(k)$ is a geometrically integral $1$-dimensional $k$-scheme of genus one\footnote{We follow \cite[\href{https://stacks.math.columbia.edu/tag/0BY7}{Tag 0BY7}]{StacksProject} for the definition of `genus'.}.
```

### ex:elliptic_fibrations — Example 11.3  (label ex:elliptic_fibrations)

```tex
\label{ex:elliptic_fibrations}
	Let $k$ be a field.
	Consider a geometrically integral $1$-dimensional $k$-scheme $Y$ of genus one with trivial dualizing sheaf.
	Then the canonical morphism $Y\times_k Y \to Y$ is an elliptic fibration.

	To see, consider a morphism $\operatorname{Spec}(L)\to Y$ from a field. Note that the base change of $Y\times_k Y$ along $\operatorname{Spec}(L)\to Y$ is the base change $Y$ along $L/k$.
	As $Y \times_k \operatorname{Spec}(L)$ is geometrically integral (and hence, connected), \cite[\href{https://stacks.math.columbia.edu/tag/0FD2}{Tag 0FD2}]{StacksProject} says that
	\begin{displaymath}
		H^0(Y \times_k \operatorname{Spec}(L), \mathcal{O}_{Y \times_k  \operatorname{Spec}(L) }) = L.
	\end{displaymath}
	From base change, we see that $Y \times_k \operatorname{Spec}(L)$ is proper and Gorenstein over $L$.
	Hence, by \cite[\href{https://stacks.math.columbia.edu/tag/0A26}{Tag 0A26}]{StacksProject}, $Y \times_k \operatorname{Spec}(L)$ is projective over $L$.
	Moreover, \cite[\href{https://stacks.math.columbia.edu/tag/0BY9}{Tag 0BY9}]{StacksProject} tells us that $Y \times_k \operatorname{Spec}(L)$ has genus one.
	Applying \cite[\href{https://stacks.math.columbia.edu/tag/0FW1}{Tag 0FW1}]{StacksProject}, it follows that $Y \times_k \operatorname{Spec}(L)$ has trivial dualizing sheaf.
	Consequently, the base change of $Y\times_k Y$ over $\operatorname{Spec}(L)\to Y$ is projective, geometrically integral, of Krull dimension one, genus one, and with trivial dualizing sheaf.

	More generally, if $Y\to S$ is an elliptic fibration, then $Y\times_S Y\to Y$ is an elliptic fibration.
	This can be argued in a similar fashion to the case $S=\operatorname{Spec}(k)$ for a field $k$ above.
	In fact, if $Y\to S$ and $X\to S$ are elliptic fibrations, then the natural projections of $X\times_S Y$ to $X$ and $Y$ are elliptic fibrations.
	Again, the argument follows analogously to that above.
```

### 12.6 — Remark 12.6  (label None)

```tex
In forthcoming work, the authors will prove variations of \Cref{thm:openness_for_equivalence_fullfaithful_dbcoh} and \Cref{cor:deform} for singularity categories.
```

### ex:fm_locus_counterexample — Example 12.10  (label ex:fm_locus_counterexample)

```tex
\label{ex:fm_locus_counterexample}
	Let $S=\operatorname{Spec}(\mathbb{Z})$.
	Set $Y_1=Y_2=S$ with $f_1$ and $f_2$ the identity.
	Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$.
	For each $n\geq 1$, denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed immersion.
	Consider
	\begin{displaymath}
		K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast \mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S).
	\end{displaymath}
	Note that $\Phi_K (\mathcal{O}_S)\cong K$ is not bounded below, and so $\Phi_K$ does not preserve $D^b_{\operatorname{coh}}$.
	Let $t\colon \operatorname{Spec}(k)\to S$ be a representative of a point $p\in |S|$.
	If $p\not\in \{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)}$, and so the fiber of $\Phi_K$ at $t$ is the identity.
	If $p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$, and so the fiber of $\Phi_K$ at $t$ is the endofunctor $E\mapsto E\oplus E[n] \oplus E[n+1]$.
	This endofunctor is not fully faithful (e.g.\ compare the dimensions of the endomorphism algebras of $\mathcal{O}_{\operatorname{Spec}(k)}$ and of its image).
	Thus, $\operatorname{FM}(K)=\operatorname{fm}(K)=|S|\setminus \{p_1,p_2,\dots\}$, which is not open.
```

### C.2 — Remark C.2  (label None)

```tex
Let $F\colon \mathcal{C}\leftrightarrows \mathcal{D}\colon G$ be opposing $1$-morphisms in a $2$-category $\mathcal{T}$.
	\Cref{cmp:lem:units} says that the collection of pairs of $2$-morphisms
	\begin{equation}
		\label{eq:torsor_adj}
		\left\{
			(\eta\colon \operatorname{id}_\mathcal{C}\Rightarrow GF,\epsilon\colon FG\Rightarrow \operatorname{id}_\mathcal{D}) :
			(F,G,\eta,\epsilon)\textrm{ is an adjunction in } \mathcal{T}
		\right\},
	\end{equation}
	is a torsor over $\operatorname{Aut}_\mathcal{T}(G)$, the family of $2$-automorphisms of $G$,
	with action given by
	\begin{displaymath}
		\beta\cdot(\eta,\epsilon)=(\beta F\circ\eta,\epsilon\circ(F\beta^{-1})),
		\qquad\beta\in\operatorname{Aut}_\mathcal{T}(G).
	\end{displaymath}
	By duality, \eqref{eq:torsor_adj} is also a torsor over $\operatorname{Aut}_\mathcal{T}(F)$, with action given by
	\begin{displaymath}
		\alpha\cdot(\eta,\epsilon)=((G\alpha^{-1})\circ\eta,\epsilon\circ\alpha G),
		\qquad\alpha\in\operatorname{Aut}_\mathcal{T}(F).
	\end{displaymath}
	These two actions commute, by the interchange law.
	In particular, taking conjugates gives an anti-isomorphism $\operatorname{Aut}_\mathcal{T}(F)\cong \operatorname{Aut}_\mathcal{T}(G)^{\operatorname{op}}$ (\Cref{lem:when_mate_correspondence_preserves_isos1}).
```

### cmp:ex:unit — Example-Claim C.4  (label cmp:ex:unit)

```tex
\label{cmp:ex:unit}
	Let $k$ be an algebraically closed field.
	Suppose $Y_1=Y_2=X$ is a smooth projective curve over $S=\operatorname{Spec}(k)$.
	We claim that there exists an endoadjunction $\Phi_K\dashv\Phi_{K^r}$ on $D^b_{\operatorname{coh}}(X)$ in $\mathbf{Triang}$ whose unit is not induced by a morphism of kernels.
	Denote by $\Delta\colon X\to X\times_k X$ the diagonal.
	Consider the kernels
	\begin{displaymath}
		K=\mathbf{R}\Delta_\ast\mathcal{O}_X\oplus\mathbf{R}\Delta_\ast\mathcal{O}_X[1],
		\qquad
		K^r=\mathbf{R}\Delta_\ast\mathcal{O}_X\oplus\mathbf{R}\Delta_\ast\mathcal{O}_X[-1]
	\end{displaymath}
	in $D^b_{\operatorname{coh}}(X\times_k X)$.
	Since $X\times_k X$ is regular, $K$ is perfect \cite[\href{https://stacks.math.columbia.edu/tag/0FDC}{Tag 0FDC}]{StacksProject}.
	Hence, by \Cref{rmk:relative_perfects}\eqref{rmk:relative_perfects3}, $K$ is $p_i$-perfect for each canonical projection $p_i\colon X\times_k X \to X$.
	The kernel $K^r$ is isomorphic to the right-adjoint kernel of \Cref{prop:right_adjoint_pullback1}.
	Indeed, it follows from the computation:
	\begin{displaymath}
		\begin{aligned}
			&\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(K ,(p_2)^!\mathcal{O}_X)
			\\&\cong\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}\Delta_\ast\mathcal{O}_X\oplus\mathbf{R}\Delta_\ast\mathcal{O}_X[1] ,(p_2)^!\mathcal{O}_X)
			\\&\cong\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}\Delta_\ast (\mathcal{O}_X\oplus \mathcal{O}_X[1] ),(p_2)^!\mathcal{O}_X)
			\\&\cong \mathbf{R}\Delta_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathcal{O}_X \oplus \mathcal{O}_X[1] ,\Delta^! (p_2)^!\mathcal{O}_X) && \textrm{(\Cref{lem:neeman23lem5_3,lem:neeman187})}
			\\&\cong \mathbf{R}\Delta_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathcal{O}_X \oplus \mathcal{O}_X[1] ,(p_2 \circ \Delta)^!\mathcal{O}_X) && \textrm{(\Cref{lem:neeman186})}
			\\&\cong \mathbf{R}\Delta_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathcal{O}_X \oplus \mathcal{O}_X[1] , \mathcal{O}_X) && (p_2 \circ\Delta=1_X)
			\\&\cong \mathbf{R}\Delta_\ast (\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathcal{O}_X, \mathcal{O}_X) \oplus \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathcal{O}_X[1] ,\mathcal{O}_X))
			\\&\cong \mathbf{R}\Delta_\ast (\mathcal{O}_X \oplus \mathcal{O}_X[-1])
			\\&\cong K^r.
		\end{aligned}
	\end{displaymath}
	Therefore, by \Cref{cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh},
	$\Phi_K\dashv\Phi_{K^r}$ on $D^b_{\operatorname{coh}}(X)$.
```

### cmp:rem:enhanced — Remark C.5  (label cmp:rem:enhanced)

```tex
\label{cmp:rem:enhanced}
	Under the given identifications on homotopy categories, the adjunction $(\Phi_K,\Phi_{K^r},\eta^\prime,\epsilon^\prime)$ of \Cref{cmp:ex:unit} does not lift to an adjunction between the corresponding enhanced integral transforms.
	Indeed, $X$ is smooth and proper, and so \cite[Theorem 1.2(2)]{BenZvi/Francis/Nadler:2010} identifies the stable $\infty$-category of perfect kernels on $X\times_k X$ with $k$-linear exact endofunctors of perfect complexes on $X$.
	Since the identification respects composition, the unit of an enhanced adjunction is induced (up to homotopy) by a morphism of kernels.
	However, this is not the case for $\eta^\prime$.

	Additionally, the counit $\epsilon^\prime$ cannot be induced by a morphism of kernels.
	Under $\Phi_K\Phi_{K^r}\cong\operatorname{id}\oplus[-1]\oplus[1]\oplus\operatorname{id}$, its components are $\epsilon^\prime_A=(1_A,-(\zeta_p)_{A[-1]},0,1_A)$. 
	A morphism of kernels inducing $\epsilon^\prime$ would also induce $\zeta_p$, and hence this contradicts the choice of $p$.
	However, this does not contradict \cite[Theorems 3.1 and 3.2]{Anno/Logvinenko:2012}.
	Loc.\ cit.\ construct morphisms of kernels inducing the counits.
	In $\mathbf{Triang}$, the adjunctions defined by $(\eta,\epsilon)$ and $(\eta^\prime,\epsilon^\prime)$ are isomorphic.
	Yet, the automorphism $\tau$ relating them is not induced by a morphism of kernels.
	Thus, the obstruction concerns the choice of unit and counit, not the underlying adjoint functors.

	By \Cref{cmp:lem:units}\eqref{cmp:lem:units2}, changing the adjunction data preserves the cones of its unit and counit up to isomorphism.
	Hence, the criteria for full faithfulness and equivalence, as well as \Cref{thm:openness_for_equivalence_fullfaithful_dbcoh}, are independent of this choice.
	Moreover, kernels alone do not determine units, counits, or mates in $\mathbf{Triang}$.
	Hence, the compatibilities in \Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms,rem:ff_descent} cannot be determined strictly from enhancements.
	See \Cref{sec:mates_in_geometry,sec:fully_faithful_equivalence}.

	We do not know if $\zeta_p$ extends to a $2$-morphism on $D_{\operatorname{qc}}(X)$.
	\Cref{cmp:ex:unit} is formulated on $D^b_{\operatorname{coh}}(X)$, and the adjunctions of \Cref{cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh} exist.
```
