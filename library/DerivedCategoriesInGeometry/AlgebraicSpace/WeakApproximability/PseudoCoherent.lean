/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.ElementaryDistinguishedSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardTStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# LP26 Lemma 5.9: `𝒯^-_c` of `D_{qc,S}(X)` is the pseudo-coherent part, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5
(`sec:proof_of_results`), **Lemma 5.9** (`lem:characterize_T-_c`): for `X` a quasi-compact
quasi-separated algebraic space (satisfying standard W.A.), `S ⊆ |X|` closed with quasi-compact
complement and `𝒯 := D_{qc,S}(X)`, the category `𝒯^-_c` consists of the objects of `𝒯` that are
pseudo-coherent in `D(X)`; if `X` is Noetherian, `𝒯^-_c = D^-_{coh,S}(X)` and
`𝒯^b_c = D^b_{coh,S}(X)`.

## Main results

* `minusC t P` and `boundedC t P`: for a pretriangulated category with a `t`-structure `t` and a
  class `P` of objects (the compact ones), LP26's `𝒯^-_c` (`sec:prelim_t-structures_t_structures`:
  for every `n > 0` a distinguished triangle `D → E → F → D[1]` with `D` compact and
  `F ∈ 𝒯^{≤ -n}`) and `𝒯^b_c = 𝒯^b ∩ 𝒯^-_c` (`𝒯^b` is Mathlib's `TStructure.bounded`).
* `isPseudoCoherent_of_standardMinusC`, `standardMinusC_of_isPseudoCoherent`: the two directions of
  the next result; `standardTStructure_le_neg_of_distinguished` says when the third vertex of a
  distinguished triangle lies in `𝒯^{≤ -n}`.
* `standardMinusC_iff_isPseudoCoherent`: for `E ∈ D_{qc,T}(X)` (LP26's `S` is `T` here, `S` being
  the base scheme), `E ∈ 𝒯^-_c` for the standard `t`-structure iff `E` is pseudo-coherent in
  `D(𝒪_X)`.
* `standardMinusC_iff_of_isNoetherian`, `standardBoundedC_iff_of_isNoetherian`: for `X` Noetherian,
  `E ∈ 𝒯^-_c` iff `E` is bounded above with coherent cohomology sheaves, and `E ∈ 𝒯^b_c` iff `E`
  is bounded with coherent cohomology sheaves;
  `exists_standardMinusC_iff_derivedCategoryBMinus_coh`,
  `exists_standardBoundedC_iff_derivedCategoryBBounded_coh` state the equalities
  `𝒯^-_c = D^-_{coh,T}(X)`, `𝒯^b_c = D^b_{coh,T}(X)` as properties of objects of `D(𝒪_X)`.

## Implementation notes

The proof uses AxiomMath's `DerivedCategory.triangle_obj₃_isLE_of_approximation`.

### Formal statements

* **The `t`-structure.**  `𝒯^-_c` is computed here for the standard `t`-structure
  `standardTStructure X T`
  (`AlgebraicSpace/WeakApproximability/StandardTStructure.lean`); standard W.A.
  (Definition 5.3, `def:wa_spaces`) is not a hypothesis.  LP26's statement (under standard W.A., for
  any `t`-structure of the preferred class) is proved in
  `library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/Coherence.lean`:
  `minusC_iff_isPseudoCoherent_of_inPreferredClass` and
  `minusC_boundedC_iff_coherent_of_inPreferredClass`, from `inPreferredClass_standardTStructure`
  (the standard `t`-structure is in the preferred class) and `minusC_boundedC_eq_standard` (`𝒯^-_c`
  and `𝒯^b_c` are the same for every `t`-structure in it).
* **Compact** is `IsCompactObject.{u}` in `𝒯 = D_{qc,T}(X)` (direct sums indexed by `Type u`,
  Stacks 07LS), as in
  `library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/HomVanishing.lean`; `𝒯^{≤
  -n}` is `(standardTStructure X T).le (-n)`.  `𝒯^- = ⋃_{n ≥ 0} 𝒯^{≤ n}` is Mathlib's `t.minus`
  (`∃ n : ℤ`; the same, since `𝒯^{≤ n} ⊆ 𝒯^{≤ max n 0}`), and likewise `𝒯^+`, `𝒯^b`.
* **Pseudo-coherent** is AxiomMath's `RingedSite.IsPseudoCoherent` on the small étale ringed site
  (the repository's `AlgebraicSpace.IsPseudoCoherent`, Stacks 08FT).  "Supported on `S`" is
  automatic: the objects of `𝒯` are supported on `T`.
* **Noetherian** is AxiomMath's `IsNoetherian` (Stacks 03EA).  `D^-_{coh,T}(X)` is
  `derivedCategoryBMinus (AlgebraicSpace.coh X)` (bounded above, coherent and quasi-coherent
  cohomology, the body of `AlgebraicSpace.DminusCoh`) supported on `T`, and `D^b_{coh,T}(X)` the
  same with `derivedCategoryBBounded`; they are written out because `AlgebraicSpace.DminusCoh` is
  elaborated in the instance context of
  `library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean`,
  not
  AxiomMath's
  (`AlgebraicSpace/DerivedCategoriesOfSpaces/Supported/Basic.lean`).
* `X` quasi-separated is `IsQuasiSeparatedSpace X`, as in
  `AlgebraicSpace/DerivedCategoriesOfSpaces/Supported/CompactGeneration.lean`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`
(Stacks 0AED), `AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs` (08HP),
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace` (073B (1)),
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range` (06RV, 03IR, 03E4), for the
Noetherian clauses `AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian` (08IK), and, for
the facts that perfect objects are pseudo-coherent, that `t`-pseudo-coherence passes to the third
vertex of a triangle, that pseudo-coherent means `t`-pseudo-coherent for all `t`, and that the
objects of `D^{≤ t - 1}` are `t`-pseudo-coherent ([Stacks, Tags 08G8, 08FV, 08FT]),
`AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general`,
`AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_two`,
`AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom` and
`AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isLE`.

## References

* [LP26] Lemma 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E4, 03EA, 03IR, 06RV, 073B, 07LS,
  08FT, 08FV, 08G8, 08HP, 08IK, 0AED.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space
open scoped ZeroObject

namespace DCAG.WeakApproximability

universe u

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pseudo-coherence: monotonicity -/

/-- `a`-pseudo-coherence of a complex implies `b`-pseudo-coherence for `b ≥ a` (the same local
approximations; proved from the definition, Stacks 08FT). -/
theorem isPseudoCoherentComplexFrom_of_le {X : AlgebraicSpaces B S hS}
    (K : CochainComplex (Space.Modules.{u, u} B S hS X.1 X.2) ℤ) {a b : ℤ}
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentComplexFrom K a) (hab : a ≤ b) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentComplexFrom K b := by
  intro U
  obtain ⟨T, hT, hmem⟩ := h U
  refine ⟨T, hT, fun {V} g hg ↦ ?_⟩
  obtain ⟨P, hP, α, hiso, hepi⟩ := hmem g hg
  refine ⟨P, hP, α, fun j hj ↦ hiso j (lt_of_le_of_lt hab hj), ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hepi
  · have := hiso b hlt
    infer_instance

/-- `a`-pseudo-coherence of an object of `D(𝒪_X)` implies `b`-pseudo-coherence for `b ≥ a`. -/
theorem isPseudoCoherentFrom_of_le {X : AlgebraicSpaces B S hS}
    {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)} {a b : ℤ}
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E a) (hab : a ≤ b) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E b := by
  obtain ⟨K, hK, he⟩ := h
  exact ⟨K, isPseudoCoherentComplexFrom_of_le K hK hab, he⟩

/-! ### The quasi-compact complement -/

/-- **The open immersion with image `|X| ∖ T` is quasi-compact** when `X` is quasi-separated and
`|X| ∖ T` is compact (Stacks 073B; used for Lemma 5.9): the open subspace
is quasi-compact (Stacks 06RV, 03IR, 03E4), and a morphism from a quasi-compact space into a
quasi-separated one is quasi-compact (073B (1)). -/
theorem isQuasiCompact_ι_compl
    (X : AlgebraicSpaces B S hS) (hqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι := by
  set G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩
  have hrange : Set.range (pointsMap B S hS G.1.toFunctor G.1.ι) = Tᶜ := by
    rw [← openSubspacesOrderIso_apply B S hS X.1 X.2, OrderIso.apply_symm_apply]
  exact (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS)
    X.2 hqs
    ((AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X.2 G.2 (hrange ▸ hTc))
    G.1.ι

/-! ### `𝒯^-_c` and `𝒯^b_c` of `D_{qc,T}(X)` -/

variable (X : AlgebraicSpaces B S hS)

/-- The cohomology of a zero object of `D_{qc,T}(X)` vanishes. -/
theorem isZero_homology_of_isZero
    (T : Set (points B S hS X.1))
    {E : DqcZ X T} (hE : IsZero E) (j : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
      E.obj.obj) :=
  (DerivedCategory.homologyFunctor _ j).map_isZero ((ιZ X T).map_isZero hE)

/-- `𝒯^-_c` for the standard `t`-structure of `D_{qc,T}(X)` and the compact objects. -/
abbrev standardMinusC (T : Set (points B S hS X.1)) :
    ObjectProperty (DqcZ X T) :=
  minusC (standardTStructure X T) (fun D ↦ IsCompactObject.{u} D)

/-- `𝒯^b_c` for the standard `t`-structure of `D_{qc,T}(X)` and the compact objects. -/
abbrev standardBoundedC (T : Set (points B S hS X.1)) :
    ObjectProperty (DqcZ X T) :=
  boundedC (standardTStructure X T) (fun D ↦ IsCompactObject.{u} D)

/-- A compact object of `D_{qc,T}(X)` lies in `𝒯^-_c` (the triangle `D → D → 0 → D[1]`). -/
theorem standardMinusC_of_isCompactObject
    (T : Set (points B S hS X.1))
    (D : DqcZ X T) (hD : IsCompactObject.{u} D) : standardMinusC X T D := minusC_iff.2 fun n _ ↦
  ⟨D, 0, 𝟙 D, 0, 0, contractible_distinguished D, hD,
    (standardTStructure_le_iff X T 0 (-n)).2 fun j _ ↦ isZero_homology_of_isZero X T
      (isZero_zero _) j⟩

/-- An object of `𝒯^-_c`, for the standard `t`-structure of `𝒯 = D_{qc,T}(X)`, is pseudo-coherent in
`D(𝒪_X)`: in a distinguished triangle `D → E → F → D[1]` with `D` compact and `F ∈ 𝒯^{≤ -n}`, `D` is
perfect (Stacks 0AED), hence pseudo-coherent (08G8), and `F` is `(1 - n)`-pseudo-coherent, so `E` is
`(1 - n)`-pseudo-coherent (08FV). -/
theorem isPseudoCoherent_of_standardMinusC
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) {E : DqcZ X T}
    (hE : standardMinusC X T E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj := by
  refine (AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
    (smallEtaleRingedSite B S hS X.1 X.2) _).2 fun m ↦ ?_
  obtain ⟨D, F, f, g, k, hdist, hD, hF⟩ :=
    minusC_iff.1 hE (max 1 (1 - m)) (lt_max_of_lt_left one_pos)
  have hdist' := (ιZ X T).map_distinguished _ hdist
  have hDpc := (AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
    (smallEtaleRingedSite B S hS X.1 X.2) _).1
    (AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general (smallEtaleRingedSite B S
      hS X.1 X.2) ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported
      X hqc hqs T hT hTc D).1 hD)) (1 - max 1 (1 - m))
  have hFle : F.obj.obj.IsLE (1 - max 1 (1 - m) - 1) := by
    rw [TStructure.le_iff_isLE, standardTStructure_isLE_iff] at hF
    convert hF using 2
    abel
  have hEpc := AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_two
    (smallEtaleRingedSite B S hS X.1 X.2) (1 - max 1 (1 - m)) _ hdist' hDpc
    (isPseudoCoherentFrom_of_le (AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isLE
      (smallEtaleRingedSite B S hS X.1 X.2) F.obj.obj (1 - max 1 (1 - m) - 1))
      (sub_add_cancel _ _).le)
  exact isPseudoCoherentFrom_of_le hEpc (sub_le_comm.1 (le_max_right _ _))

/-- **The cone lies in `𝒯^{≤ -n}`**: in a distinguished triangle `P → E → F → P[1]` of
`𝒯 = D_{qc,T}(X)` such that `Hⁱ(P) → Hⁱ(E)` is an isomorphism for `i > 1 - n` and onto for
`i = 1 - n`, `F` lies in `𝒯^{≤ -n}` for the standard `t`-structure. -/
theorem standardTStructure_le_neg_of_distinguished {T : Set (points B S hS X.1)} {P E F : DqcZ X T}
    {f : P ⟶ E} {g : E ⟶ F} {k : F ⟶ P⟦(1 : ℤ)⟧} (h : Triangle.mk f g k ∈ distTriang _) (n : ℤ)
    (hiso : ∀ i : ℤ, 1 - n < i → IsIso ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) i).map
        ((quasicoherentDerivedSupportedOnι X T).map f)))
    (hepi : Epi ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) (1 - n)).map
      ((quasicoherentDerivedSupportedOnι X T).map f))) :
    (standardTStructure X T).le (-n) F := by
  rw [standardTStructure_le_iff]
  exact fun j hj ↦ (DerivedCategory.isLE_iff _ _).1
    (DerivedCategory.triangle_obj₃_isLE_of_approximation _
      ((quasicoherentDerivedSupportedOnι X T).map_distinguished _ h) (1 - n) hiso hepi) j (by lia)

/-- An object of `𝒯 = D_{qc,T}(X)` that is pseudo-coherent in `D(𝒪_X)` lies in `𝒯^-_c` for the
standard `t`-structure: for `n > 0`, Stacks 08HP gives a perfect complex `P` supported on `T` and a
morphism `P → E` whose cone lies in `𝒯^{≤ -n}`. -/
theorem standardMinusC_of_isPseudoCoherent
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) {E : DqcZ X T}
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj) :
    standardMinusC X T E := by
  refine minusC_iff.2 fun n hn ↦ ?_
  obtain ⟨r, hr⟩ := (AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs B S hS)
    X.1 X.2 hqc hqs T hT (isQuasiCompact_ι_compl X hqs T hT hTc)
  obtain ⟨P, hPperf, hPsupp, α, hiso, hepi⟩ :=
    hr E.obj (1 - n)
      ((AlgebraicGeometry.RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom
      (smallEtaleRingedSite B S hS X.1 X.2) _).1 hE _) fun i _ ↦ E.property i
  let P' : DqcZ X T := ⟨⟨P, AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X P
    hPperf⟩, hPsupp⟩
  obtain ⟨α', rfl⟩ : ∃ α' : P' ⟶ E, (quasicoherentDerivedSupportedOnι X T).map α' = α :=
    (quasicoherentDerivedSupportedOnι X T).map_surjective (X := P') (Y := E) α
  obtain ⟨F, g, k, hdist⟩ := distinguished_cocone_triangle α'
  exact ⟨P', F, α', g, k, hdist,
    (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported X hqc hqs T hT hTc P').2
      hPperf, standardTStructure_le_neg_of_distinguished X hdist n hiso hepi⟩

/-- **Lemma 5.9** (`lem:characterize_T-_c`), first claim, over algebraic spaces: for `X` a
quasi-compact quasi-separated algebraic space, `T ⊆ |X|` closed with quasi-compact complement and
`𝒯 = D_{qc,T}(X)` with its standard `t`-structure, an object `E` of `𝒯` lies in `𝒯^-_c` iff it is
pseudo-coherent in `D(𝒪_X)`.

This is the general form, without standard W.A.; the statement as printed, for a `t`-structure of
the preferred class, is `minusC_iff_isPseudoCoherent_of_inPreferredClass`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/Coherence.lean`). -/
@[paper LP26 "lem:characterize_T-_c" "general form: standard t-structure, first claim"]
theorem standardMinusC_iff_isPseudoCoherent
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsQuasiSeparatedSpace X)
    (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) (E : DqcZ X T) :
    standardMinusC X T E ↔ (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj :=
  ⟨isPseudoCoherent_of_standardMinusC X hqc hqs T hT hTc,
    standardMinusC_of_isPseudoCoherent X hqc hqs T hT hTc⟩

/-! ### The Noetherian clauses -/

/-- `E ∈ 𝒯^+` for the standard `t`-structure of `D_{qc,T}(X)` iff `E` is bounded below in
`D(𝒪_X)`. -/
theorem standardTStructure_plus_iff
    (T : Set (points B S hS X.1))
    (E : DqcZ X T) :
    (standardTStructure X T).plus E ↔ DerivedCategoryB.IsBoundedBelow E.obj.obj :=
  exists_congr fun n ↦ by rw [standardTStructure_isGE_iff, DerivedCategory.isGE_iff]

/-- `E ∈ 𝒯^-` for the standard `t`-structure of `D_{qc,T}(X)` iff `E` is bounded above in
`D(𝒪_X)`. -/
theorem standardTStructure_minus_iff
    (T : Set (points B S hS X.1))
    (E : DqcZ X T) :
    (standardTStructure X T).minus E ↔ DerivedCategoryB.IsBoundedAbove E.obj.obj :=
  exists_congr fun n ↦ by rw [standardTStructure_isLE_iff, DerivedCategory.isLE_iff]

/-- **Lemma 5.9** (`lem:characterize_T-_c`), second claim, `? = -`: for `X` a Noetherian algebraic
space and `T ⊆ |X|` closed with quasi-compact complement, an object `E` of `𝒯 = D_{qc,T}(X)` lies in
`𝒯^-_c` iff it is bounded above with coherent cohomology sheaves, i.e. `E ∈ D^-_{coh,T}(X)` (from
`standardMinusC_iff_isPseudoCoherent`, because on a Noetherian `X` the pseudo-coherent objects are
those bounded above with coherent cohomology, [Stacks, Tag 08IK]).  For the standard `t`-structure,
without standard W.A., as `standardMinusC_iff_isPseudoCoherent`; LP26's form is
`minusC_boundedC_iff_coherent_of_inPreferredClass`. -/
@[paper LP26 "lem:characterize_T-_c" "general form: standard t-structure, ? = -"]
theorem standardMinusC_iff_of_isNoetherian
    (hN : IsNoetherian B S hS X.1) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) (E : DqcZ X T) :
    standardMinusC X T E ↔
      DerivedCategoryB.IsBoundedAbove E.obj.obj ∧
        ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
            E.obj.obj) :=
  (standardMinusC_iff_isPseudoCoherent X hN.1 hN.2.1 T hT hTc
    E).trans
    ((AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian B S hS) X.1 X.2 hN E.obj.obj
      E.obj.property)

/-- **Lemma 5.9** (`lem:characterize_T-_c`), second claim, `? = b`: for `X` Noetherian, an object
`E` of `𝒯 = D_{qc,T}(X)` lies in `𝒯^b_c = 𝒯^b ∩ 𝒯^-_c` iff it is bounded with coherent cohomology
sheaves, i.e. `E ∈ D^b_{coh,T}(X)`. -/
@[paper LP26 "lem:characterize_T-_c" "general form: standard t-structure, ? = b"]
theorem standardBoundedC_iff_of_isNoetherian
    (hN : IsNoetherian B S hS X.1) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) (E : DqcZ X T) :
    standardBoundedC X T E ↔
      DerivedCategoryB.IsBounded E.obj.obj ∧
        ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
            E.obj.obj) := by
  have h := standardMinusC_iff_of_isNoetherian X
    hN T hT hTc E
  have hp := standardTStructure_plus_iff X T E
  have hm := standardTStructure_minus_iff X T E
  refine boundedC_iff.trans ?_
  rw [TStructure.bounded, ObjectProperty.prop_inf_iff, hp, hm]
  refine (and_congr_right' h).trans ?_
  exact ⟨fun ⟨⟨h₁, _⟩, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₂, h₃⟩⟩

/-- **Lemma 5.9** (`lem:characterize_T-_c`), `𝒯^-_c = D^-_{coh,T}(X)` as properties of objects of
`D(𝒪_X)`: for `X` Noetherian, `E ∈ D(𝒪_X)` is (the image of) an object of `𝒯^-_c` iff it is
bounded above with coherent (and quasi-coherent) cohomology sheaves (`derivedCategoryBMinus` of
`AlgebraicSpace.coh X`, the body of `AlgebraicSpace.DminusCoh X`) supported on `T`. -/
theorem exists_standardMinusC_iff_derivedCategoryBMinus_coh
    (hN : IsNoetherian B S hS X.1) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :
    (∃ E' : DqcZ X T, (ιZ X T).obj E' = E ∧ standardMinusC X T E') ↔
      DerivedCategoryB.derivedCategoryBMinus (coh X) E ∧
        CohomologySupportedOn B S hS X.1 X.2 T E := by
  have h := standardMinusC_iff_of_isNoetherian X
    hN T hT hTc
  constructor
  · rintro ⟨E', rfl, hE'⟩
    obtain ⟨hb, hc⟩ := (h E').1 hE'
    exact ⟨⟨hb, fun i ↦ coh_iff.2 ⟨E'.obj.property i, hc i⟩⟩, E'.property⟩
  · rintro ⟨⟨hb, hc⟩, hs⟩
    exact ⟨⟨⟨E, fun i ↦ (coh_iff.1 (hc i)).1⟩, hs⟩, rfl,
      (h _).2 ⟨hb, fun i ↦ (coh_iff.1 (hc i)).2⟩⟩

/-- **Lemma 5.9** (`lem:characterize_T-_c`), `𝒯^b_c = D^b_{coh,T}(X)` as properties of objects of
`D(𝒪_X)`: for `X` Noetherian, `E ∈ D(𝒪_X)` is (the image of) an object of `𝒯^b_c` iff it is
bounded with coherent (and quasi-coherent) cohomology sheaves (`derivedCategoryBBounded` of
`AlgebraicSpace.coh X`) supported on `T`. -/
theorem exists_standardBoundedC_iff_derivedCategoryBBounded_coh
    (hN : IsNoetherian B S hS X.1) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :
    (∃ E' : DqcZ X T, (ιZ X T).obj E' = E ∧ standardBoundedC X T E') ↔
      DerivedCategoryB.derivedCategoryBBounded (coh X) E ∧
        CohomologySupportedOn B S hS X.1 X.2 T E := by
  have h := standardBoundedC_iff_of_isNoetherian X
    hN T hT hTc
  constructor
  · rintro ⟨E', rfl, hE'⟩
    obtain ⟨hb, hc⟩ := (h E').1 hE'
    exact ⟨⟨hb, fun i ↦ coh_iff.2 ⟨E'.obj.property i, hc i⟩⟩, E'.property⟩
  · rintro ⟨⟨hb, hc⟩, hs⟩
    exact ⟨⟨⟨E, fun i ↦ (coh_iff.1 (hc i)).1⟩, hs⟩, rfl,
      (h _).2 ⟨hb, fun i ↦ (coh_iff.1 (hc i)).2⟩⟩

end DCAG.WeakApproximability
