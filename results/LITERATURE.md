# Formalizations of the literature

The results of the literature formalized in this repository, with where to find them.  Every
result carries a tag (`AGENTS.md`, "Sources and Tags"); the result-by-result map is
[`results/COVERAGE.md`](COVERAGE.md), and the sources are registered in
[`sources.toml`](../sources.toml).

## Manuscripts

### GL26

Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
arXiv:2609.01298; the reference is the authors' current version, newer than the arXiv posting,
[`manuscripts/GL26/main.tex`](../manuscripts/GL26/main.tex).

Every numbered lemma, proposition, theorem and corollary of GL26 is formalized, and every remark
and example with a claim except the claim of Remark C.5 listed in [`results/TODO.md`](TODO.md).  A
Lean statement implies the one printed in the manuscript, and its docstring says how the two relate
when they differ.

| Section | Contents formalized |
|---|---|
| §1 Introduction | Theorems 1.2, 1.3, 1.5, 1.6, 1.7, Corollary 1.4 |
| §2 Preliminaries | all lemmas, including the finite tor-dimension clauses of Lemmas 2.21, 2.23, 2.24 and the closed Δ-category structure of Lemma 2.13 |
| §3 Characterization of perfectness | Lemmas 3.1–3.9, Proposition 3.12 |
| §4 Relatively perfect complexes | Lemmas 4.3, 4.4, Propositions 4.5, 4.6, Corollary 4.7, Theorem 4.8 |
| §5 Relatively quasi-perfect complexes | Lemmas 5.3, 5.4, 5.7, 5.9–5.11, 5.13–5.15, Propositions 5.6, 5.12, 5.16, Theorem 5.18 |
| §6 Properness and base change | Lemmas 6.1, 6.5 (Noetherian schemes, as stated), 6.7, 6.10–6.14, Propositions 6.2, 6.8, 6.15, Theorem 6.16, Corollary 6.18 |
| §7 Mates in geometry | Lemmas 7.4–7.10 in any 2-category and in the 2-category of triangulated categories, and the geometric results over algebraic spaces |
| §8 Derived reflexivity | Definition 8.1, Lemmas 8.3, 8.5 |
| §9 Base change for adjoints | Lemmas 9.1, 9.2, 9.5, Corollary 9.4, Propositions 9.3, 9.6 |
| §10 Full faithfulness and equivalences | Lemmas 10.1, 10.2, 10.9, Propositions 10.5, 10.11, 10.12, Theorem 10.13 |
| §11 Elliptic fibrations | Lemma 11.1, Proposition 11.4, Theorem 1.7, with the example `y² = x³ − x` over `Spec ℚ` |
| §12 Openness of loci | Lemma 12.2, Theorem 12.3, Corollaries 12.4, 12.5, Proposition 12.8, Theorem 12.9 |
| Appendix A | all numbered results |
| Appendices B, C | all lemmas, in any 2-category and in the 2-category of triangulated categories |

### LP26

Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, arXiv:2610.22161;
the reference is the authors' current version, newer than the arXiv posting,
[`manuscripts/LP26/main.tex`](../manuscripts/LP26/main.tex).  Every numbered result is
formalized: §2–§4 and Theorem 1.1 for triangulated categories, §5 and Corollary 1.2 over algebraic
spaces.

### GL26b, Lan26g, Lan26k, Lan26l

Every numbered result with a claim of the following preprints is formalized; the reference is the
authors' current version in `manuscripts/<KEY>/main.tex`.

* **GL26b**: Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*,
  arXiv:2611.21703.
* **Lan26g**: Pat Lank, *Germwise singular Fourier–Mukai partnerships*, arXiv:2610.29944.
* **Lan26k**: Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, arXiv:2611.41136.
* **Lan26l**: Pat Lank, *Local complete intersections are derived invariant*, arXiv:2612.01393.

### GVLMRP25

Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for
Fourier–Mukai equivalences*, arXiv:2512.16503: only Lemma 2.5
(`FourierMukai/ForMathlib/CategoryTheory/Triangulated/TStructure/FinitelyBuilt.lean`) and
Proposition 3.1 (`FourierMukai/RelativelyPerfect/SchemeTorDimension.lean`), which the others use.

## Parts of other works

What the proofs of the formalized manuscripts need from other works, formalized here because
neither Mathlib nor AxiomMath has it.

* **Ballard**, *Equivalences of derived categories of sheaves on quasi-projective schemes*
  (arXiv:0905.3148), Lemmas 6.3–6.5 and Section 7, up to Theorem 7.13 for projective schemes: a
  `k`-linear exact equivalence of the bounded coherent derived categories of two projective schemes
  over a field makes them Fourier–Mukai partners
  (`FourierMukai/IntegralTransform/ProjectiveEquivalence.lean`, from
  `FourierMukai/ForStacks/AlgebraicGeometry/DerivedVarieties/`); cited in [Lan26k, Corollary 1.3].
* **Neeman**, *The chromatic tower for `D(R)`* (1992): Lemma 1.2, on an affine Noetherian space the
  objects finitely built from a perfect `P` are the perfect objects supported in `Supp(P)`
  (`FourierMukai/Perfectness/AffineThickSubcategory.lean`), and Theorem 2.8 with Lemmas 2.9–2.14, the
  localizing subcategories of `D(R)`
  (`FourierMukai/ForStacks/Homology/DerivedCategory/ResidueFieldLocalizing.lean`).
* **Neeman**, *Bounded t-structures on the category of perfect complexes* (2024), Theorem 3.2 (iii) and
  Lemma 6.9 for affine schemes: the standard t-structure with supports is in the preferred
  equivalence class (`FourierMukai/PreferredEquivalence/Affine.lean`).
* **Iyengar–Lipman–Neeman**, *Relation between two twisted inverse image pseudofunctors in duality
  theory*, Propositions A.2 and A.3 (i), over a Noetherian ring
  (`FourierMukai/ForStacks/Homology/DerivedCategory/SupportHomVanishing.lean`).
* **Canonaco–Stellari**, *Non-uniqueness of Fourier–Mukai kernels*, the transformations of the proof of
  Proposition 2.3 and the first statement of Lemma 3.3
  (`FourierMukai/ForStacks/AlgebraicGeometry/Curves/ClosedPointTransformations.lean`,
  `FourierMukai/ForMathlib/RingTheory/DiscreteValuationRing/HomQuotientPow.lean`); cited in
  [GL26, Example C.4].
* **Lipman**, *Notes on derived functors and Grothendieck duality*, Proposition 3.9.2, for morphisms of
  algebraic spaces represented by schemes
  (`FourierMukai/WeakApproximability/AlgebraicSpace/RepresentedPushforward.lean`).
* **Neeman**: Theorem 5.1 of *The Grothendieck duality theorem via Bousfield's techniques and
  Brown representability* (1996; arXiv:alg-geom/9412022), for any class of compact objects that is
  stable under shifts and detects zero; from *An improvement on the base-change
  theorem and the functor `f^!`* (arXiv:1406.7599), for algebraic spaces and only what GL26
  needs: the maps `χ`, `σ`; base change for `f^×` along open and étale maps (Stacks 0A9C, 0A9P
  for spaces; Lemmas 5.19 and 5.20, with Lemma 5.20 (i) on all of `D_qc` for flat base change); the
  open perfect locus of a pseudo-coherent complex (Lemma 5.14; Stacks 0BYP); independence of `f^!` from the compactification
  (Construction 9.4); `ρ(f,g)` on `D^+`; and, for Noetherian algebraic spaces, Lemmas 6.2, 6.5 (ii)
  (for `v = id`), 6.9 (for quasi-compact and quasi-separated spaces), Proposition 6.8, Theorem 6.10,
  and Propositions 9.12 (i), 11.13 (i) and 13.11, which give the finite tor-dimension clauses of GL26
  Lemmas 2.21, 2.23 and 2.24 (`FourierMukai/Duality/TorLocus/`).
* **Kollár**, *Simultaneous normalization and algebra husks* (Asian J. Math. 15 (2011), no. 3,
  437–450), Remark 16, in the form [GL26b, Example 1.2] uses it: the plane cubic
  `y²z + x³ - tz³ = 0` over `𝔽₃(t)` is regular and not smooth
  (`FourierMukai/ForStacks/AlgebraicGeometry/Curves/InseparablePlaneCubic.lean`; the regularity is
  AxiomMath's, Stacks 0CD1).
* **Iyengar–Takahashi**, *Openness of the regular locus and generators for module categories*
  (arXiv:1808.03678), Lemma 2.9: if `G` generates the singularity category of a Noetherian ring
  `R`, then `R_p` is regular exactly at the primes `p` where `G` is perfect, and the regular locus
  of `R` is open (`FourierMukai/Perfectness/RegularLocusRing.lean`); cited in [Lan26g, Lemma 3.6].
* **Lank**, *Dualizing complexes and t-structures for algebraic spaces* (arXiv:2602.20742),
  Lemma A.3: on a Noetherian algebraic space, a bounded object with quasi-coherent, countably
  generated cohomology is the homotopy colimit of bounded coherent objects whose cohomology injects
  into its own: `FourierMukai.AlgebraicSpace.exists_isHomotopyColimitWith_of_isCountablyGenerated`.
  Lemma A.4: for an open immersion `j : U ⟶ X` into a Noetherian algebraic space, `Lj^*` is the
  Verdier localization of the bounded coherent complexes on `X` at those supported on the complement
  of `U`: `FourierMukai.AlgebraicSpace.isLocalization_lift_ι_comp_pull`.
  Lemma A.5: the same with supports in a closed subset of `|U|` and in its closure in `|X|`:
  `FourierMukai.AlgebraicSpace.isLocalization_lift_ι_comp_pull_of_isClosed`.
  Proposition 1.4: for `s` separated étale, `Ls^*` is essentially dense, on `D_qc`
  (`FourierMukai/Mates/EssentiallyDense.lean`) and, between Noetherian algebraic spaces, on bounded
  coherent complexes: `FourierMukai.AlgebraicSpace.exists_dbCoh_nonempty_retract_pull`.
* **Balmer–Dell'Ambrogio–Sanders**, *Grothendieck–Neeman duality and the Wirthmüller isomorphism*,
  Lemma 2.6 (a): if the restriction of `F` to compact objects has a right adjoint, the right adjoint
  of `F` preserves compact objects and restricts to it (`FourierMukai/CategoricalPreliminaries/CompactObjects.lean`,
  Mathlib only); cited in [GL26, Lemma 2.5].
* **Alonso Tarrío–Jeremías López–Sancho de Salas**, *Relative perfect complexes*, Theorem 2.3,
  (vi) ⇒ (i): on an affine scheme, a pseudo-coherent `E ∈ D^b_qc` is perfect if
  `R𝓗om(E, Ri_*𝒪) ∈ D^b_qc` at every point `i` (`FourierMukai/Perfectness/PointHomVanishing.lean`,
  over a ring `FourierMukai/ForStacks/Homology/Perfect/ResidueFieldHom.lean`); Lemma 2.2, (iii) ⇒
  (i): a finitely presented module `M` over a local ring with `Ext¹(M, k) = 0` is free
  (`FourierMukai/ForMathlib/RingTheory/LocalRing/FreeOfExt.lean`); cited in [GL26, Lemma 3.6].
* **Stacks Project results not in AxiomMath for algebraic spaces**: Tag 068W (perfectness from
  the fibres), Tag 08J9 (tensor–hom), 0A9C and 0A9P (base change for `f^×` across open immersions), 0FWI (`t^! ≅ Lt^*` for `t` étale), 07UB for
  complexes (`D^+_coh` and `D^b_coh` are preserved by flat pullback and descend along étale charts),
  0686, 0687 and 069C (finite tor-dimension of a morphism is perfectness), 068D (cancelling a smooth
  morphism), 042S with 069D (perfectness on the open image of a flat morphism of finite
  presentation), 0E9U (flat base change for `f^!` on `D^+`), 0EMV (the residue field of a point of
  a quasi-separated space).
* **Canonaco–Haesemeyer–Neeman–Stellari**, Theorem B, in the form GL26 Remark 2.6 uses it: for
  Noetherian algebraic spaces, an equivalence of `D_qc` restricts to equivalences of `D^-_coh`,
  `D^b_coh` and `Perf` (`FourierMukai/Invariance/`): `D^-_coh` is Neeman's `𝒯^-_c`
  for the preferred class (LP26 Lemma 5.9, GL26 Lemma A.9), `D^b_coh` is cut out in `D^-_coh` by
  Hom-vanishing (GL26 Lemma 6.1), and `Perf` in `D^b_coh` as the homologically finite objects
  (Stacks 09MB, GL26 Proposition 3.12).
* **Doctrinal adjunction** (Kelly), the 2-cell half: the mate of a monoidal natural
  transformation between strong monoidal composites is monoidal for the lax structures of the
  right adjoints (`FourierMukai/BaseChange/Adjoints/MonoidalMate.lean`).
* **Avramov–Iyengar–Lipman**, *Reflexivity and rigidity for complexes, II*, Proposition 1.3.3,
  in the form GL26 Lemma 8.3 uses it, on a Noetherian algebraic space: an isomorphism
  `E ≅ R𝓗om(R𝓗om(E, A), A)` makes `E` derived `A`-reflexive
  (`FourierMukai/Reflexivity/EtaleLocalCriterion.lean`).
* **Seidel–Thomas**, *Braid group actions on derived categories of coherent sheaves*,
  Definition 2.9 and Proposition 2.10: the twist along a spherical object is an equivalence
  (`FourierMukai/Examples/SphericalTwist/`, Mathlib only), for a pretriangulated category without a ground
  field, the twist given with its triangles and a right adjoint, their condition (K4) replaced
  by its consequence `E^⊥ ⊆ ^⊥E`, and of (K2) only the part on `Hom^*(E, F)`; proved through the
  spanning class `{E[n]} ∪ E^⊥` (Bridgeland); their `k`-linear form is a corollary.
* The splitting of a bounded complex over a semisimple heart: in `D(𝒜)`, a bounded object whose
  cohomology objects are finite sums of `O` is a finite sum of shifts of `O` when
  `Hom(O, O[k]) = 0` for `k ≥ 2` (`FourierMukai/Examples/EllipticFibration/DerivedSplitting.lean`, Mathlib only).
* A derived Nakayama lemma for complexes with finitely generated, possibly unbounded
  cohomology (the lemma GL26 cites from Iyengar–Lipman–Neeman).
* Kelly–Street: the double categories of adjunctions and their isomorphism by mates.
* **Gao–Psaroudakis**, *Ladders of compactly generated triangulated categories and preprojective
  algebras*, Lemma 2.2: for an exact functor with a fully faithful right adjoint, the inclusion
  of its kernel has a right adjoint, which has a right adjoint when the first one does
  (`FourierMukai/ForStacks/CategoryTheory/Triangulated/KernelAdjoint.lean`, from AxiomMath's
  0CQQ and 0CQS); cited in [GL26, Lemma A.4].
* **Görtz–Wedhorn**, *Algebraic geometry I*, Proposition 11.27, for integral schemes: the
  invertible module `𝒪_X(D)` of a Cartier divisor `D` as a submodule of `𝒦_X`
  (`FourierMukai/ForStacks/AlgebraicGeometry/CartierDivisorSheaf.lean`), and an isomorphism
  `L ≅ 𝒪_X(D)` for every invertible module `L`
  (`FourierMukai/ForStacks/AlgebraicGeometry/CartierDivisorTensor.lean`).
* **Debarre**, *Higher-dimensional algebraic geometry*, Proposition 1.31 (a), for proper schemes
  over a field and twists by one invertible module: the bound `dim H^p(X, F ⊗ L^m) = O(m^d)` for a
  coherent module `F` with support of dimension at most `d`
  (`FourierMukai/ForStacks/AlgebraicGeometry/CohomologyGrowth.lean`).
* **Avramov**, *Infinite free resolutions*, for [Lan26l, Lemma 2.1]: 1.2.7, 1.3.1, 1.3.2, 3.1.1, 3.1.2,
  Section 6 (Tate resolutions, acyclic closures, minimality) and 7.1.1–7.1.6
  (`FourierMukai/ForStacks/RingTheory/`).
* **Gulliksen**, for the same lemma: *A proof of the existence of minimal `R`-algebra resolutions*
  (1968), the theorem with its two corollaries; the theorem of *A homological characterization of local
  complete intersections* (1971) on the Betti numbers of the residue
  field; and of *On the deviations of a local ring* (1980), 1.5 and Theorem 2.3 (`FourierMukai/ForStacks/RingTheory/`).
* **Görtz–Wedhorn**, *Algebraic geometry II*, Lemma 22.51
  (`FourierMukai/ForStacks/AlgebraicGeometry/Perfect/RelativeTorAmplitudeQuasicoherentTests.lean`).
