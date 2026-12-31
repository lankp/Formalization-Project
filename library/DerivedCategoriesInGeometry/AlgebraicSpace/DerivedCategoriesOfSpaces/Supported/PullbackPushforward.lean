/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Recollement
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.ZeroDetectingGenerator
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace

/-!
# Supports along `Lf^*` and `Rf_*`; pulling back compact generators

Supported derived categories `D_{qc,Z}` of algebraic spaces under pullback and pushforward:
Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Appendix A,
Lemmas A.2, A.3 and A.7.

## Main results

* `pull_mem_dqc_supportedOn_preimage`: **Lemma A.2** (`lem:support_for_pullback`): for a morphism
  `f : Y ⟶ X` of algebraic spaces and a closed `Z ⊆ |X|`, `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)`.
* `push_mem_dqc_supportedOn`: **Lemma A.3** (`lem:support_for_pushforward`): for a quasi-compact
  quasi-separated morphism `f : Y ⟶ X` and a closed `Z ⊆ |X|`,
  `Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)`.
* `isCompactObject_and_isZeroDetecting_pullZ_obj_of_conservative`: for `f` such that `Rf_*` is
  conservative on `D_qc(Y)` and `W ⊆ |X|` closed with quasi-compact complement, `Lf^*G` compactly
  generates `D_{qc,f⁻¹(W)}(Y)` whenever `G` compactly generates `D_{qc,W}(X)`;
  `isCompactObject_and_isZeroDetecting_pullZ_obj_of_factorization`: the case
  `f = j ≫ p` with `j` a quasi-compact open immersion and `p` affine.
* `isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom`: **Lemma A.7**
  (`lem:pullback_compact_generator`), the case of a quasi-affine `f`.

## Implementation notes

* For the open immersion `j` with image the complement of `Z`, an object is supported on `Z` iff
  `Lj^*` kills it (`cohomologySupportedOn_iff_isZero_pull`), and the base change of `j` along `f`
  has image the complement of `f⁻¹(Z)` (`range_pointsMap_fst_eq_compl_preimage`).
* A.2: `Lf^*` preserves `D_qc` ([Stacks, Tag 08F4]), and `L(j')^*Lf^*E ≅ L(f')^*Lj^*E ≅ 0` for the
  projections `j'`, `f'` of `Y ×_X U`.
* A.3: `Rf_*` preserves `D_qc` ([Stacks, Tag 08FA] (1)), and `Lj^*Rf_*E ≅ Rf'_*L(j')^*E ≅ 0` by base
  change ([Stacks, Tag 08IR]).
* A.7, as in GL26 (Lank 2026a, Corollary 3.6): `Lf^*G` is perfect (Stacks 08H6) and supported on
  `|f|⁻¹ W`, hence compact in `D_{qc,|f|⁻¹ W}(Y)` (Stacks 0AED; `|f|⁻¹ W` has quasi-compact
  complement, Stacks 0EMK); if `Hom((Lf^*G)[n], E) = 0` for all `n`, then by the restricted
  adjunction `Lf^* ⊣ Rf_*` (`WeakApproximability.pullPushZAdj`) `Hom(G[n], Rf_*E) = 0`, so
  `Rf_*E ≅ 0` and `E ≅ 0` by conservativity: GL26 Lemma 3.2 for a quasi-affine `f`
  (`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`, Stacks 081X and 086S) with Lemma A.3.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemmas 3.2, A.2, A.3, A.7.
* Stacks Project, Tags 02YW, 03BZ, 03H4, 06UQ, 08F4, 08FA, 08GF, 08H6, 08IR,
  0AED, 0EMK, 081X, 086S.

## Tags

supported derived category, compact generator, pullback, pushforward, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DCAG.WeakApproximability

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Support and the open complement -/

section OpenComplement

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- For an open immersion `j : U ⟶ X` whose image is the complement of `Z ⊆ |X|`, an object `E` of
`D(𝒪_X)` is supported on `Z` iff `Lj^*E ≅ 0` (AxiomMath's
`isZero_etaleModulePullback_mapDerivedCategory_of_disjoint` and
`cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`). -/
theorem cohomologySupportedOn_iff_isZero_pull {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) {Z : Set (points B S hS X.1)}
    (hr : Set.range (pointsMap B S hS U.1 j.hom) = Zᶜ) (E : D B S hS X) :
    CohomologySupportedOn B S hS X.1 X.2 Z E ↔ IsZero ((pull j).obj E) := by
  have hét := isEtale_of_isOpenImmersion B S hS hj
  let e := (smallEtaleDerivedModulePullbackIsoEtale B S hS j hét).app E
  constructor
  · intro hE
    exact (isZero_etaleModulePullback_mapDerivedCategory_of_disjoint B S hS j hét Z E hE
      (hr ▸ disjoint_compl_left)).of_iso e
  · intro h
    have h' := cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS j hét E
      (h.of_iso e.symm)
    rwa [hr, compl_compl] at h'

/-- For `f : Y ⟶ X` and an open immersion `j : U ⟶ X` with image the complement of `Z`, the
projection `Y ×_X U ⟶ Y` is an open immersion with image the complement of `f⁻¹(Z)`
(Stacks 02YW, 03H4). -/
theorem range_pointsMap_fst_eq_compl_preimage {Y U X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (j : U ⟶ X) {Z : Set (points B S hS X.1)}
    (hr : Set.range (pointsMap B S hS U.1 j.hom) = Zᶜ) :
    Set.range (pointsMap B S hS _ (pullback.fst f j).hom) =
      (pointsMap B S hS Y.1 f.hom ⁻¹' Z)ᶜ := by
  have h := preimage_image_pointsMap_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f j)).flip Set.univ
  rw [Set.image_univ, Set.preimage_univ, Set.image_univ, hr, Set.preimage_compl] at h
  exact h.symm

end OpenComplement

/-! ### Pullback of supported complexes -/

/-- **Lemma A.2** (`lem:support_for_pullback`).  Let `f : Y ⟶ X` be a morphism of algebraic
spaces and `Z ⊆ |X|` a closed subset.  Then `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f⁻¹(Z)}(Y)`: `Lf^*E` is in
`D_qc(Y)` (Stacks 08F4), and for the open immersion `j : U ⟶ X` with image `|X| ∖ Z`, the
restriction of `Lf^*E` to `Y ×_X U` is the pullback of `Lj^*E ≅ 0`.

Source statement: "Let `f : Y → X` be a morphism of algebraic spaces.  Let `Z ⊆ |X|` be a closed
subset.  Then `Lf^*(D_{qc,Z}(X)) ⊆ D_{qc,f^{-1}(Z)}(Y)`." -/
@[paper GL26 "lem:support_for_pullback"]
theorem pull_mem_dqc_supportedOn_preimage
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (Z : Set (points B S hS X.1)) (hZ : IsClosed Z)
    (E : D B S hS X) (hE : Dqc X E) (hEZ : CohomologySupportedOn B S hS X.1 X.2 Z E) :
    Dqc Y ((pull f).obj E) ∧
      CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z)
        ((pull f).obj E) := by
  refine ⟨derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E hE, ?_⟩
  let j := openPointsSubspaceHom B S hS _ Zᶜ hZ.isOpen_compl
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom Zᶜ hZ.isOpen_compl
  have hr : Set.range (pointsMap B S hS _ j.hom) = Zᶜ :=
    Openness.range_ptsMap_openPointsSubspaceHom Zᶜ hZ.isOpen_compl
  -- `Lj^*E ≅ 0`, so `L(j ∘ f')^*E ≅ 0`, and `j ∘ f' = f ∘ j'`
  have h₀ : IsZero ((pull (pullback.snd f j ≫ j)).obj E) :=
    ((pull _).map_isZero ((cohomologySupportedOn_iff_isZero_pull j hj hr E).1 hEZ)).of_iso
      ((BaseChange.pullComp B S hS _ _).app E)
  rw [← pullback.condition] at h₀
  exact (cohomologySupportedOn_iff_isZero_pull (pullback.fst f j)
    (isOpenImmersion_of_isPullback B S hS (IsPullback.of_hasPullback f j).flip hj)
    (range_pointsMap_fst_eq_compl_preimage f j hr) _).2
    (h₀.of_iso ((BaseChange.pullComp B S hS _ _).app E).symm)

/-! ### Direct image of supported complexes -/

/-- **Lemma A.3** (`lem:support_for_pushforward`).  Let `f : Y ⟶ X` be a quasi-compact
quasi-separated morphism of algebraic spaces and `Z ⊆ |X|` a closed subset.  Then
`Rf_*(D_{qc,f⁻¹(Z)}(Y)) ⊆ D_{qc,Z}(X)`: `Rf_*E` is in `D_qc(X)` (Stacks 08FA (1)), and for the open
immersion `j : U ⟶ X` with image `|X| ∖ Z`, `Lj^*Rf_*E ≅ Rf'_*L(j')^*E ≅ 0` by Tor independent base
change (Stacks 08IR).

Source statement: "Let `f : Y → X` be a quasi-compact quasi-separated morphism of algebraic spaces.
Let `Z ⊆ |X|` be a closed subset.  Then `Rf_*(D_{qc,f^{-1}(Z)}(Y)) ⊆ D_{qc,Z}(X)`." -/
@[paper GL26 "lem:support_for_pushforward"]
theorem push_mem_dqc_supportedOn
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (Z : Set (points B S hS X.1)) (hZ : IsClosed Z)
    (E : D B S hS Y) (hE : Dqc Y E)
    (hEZ : CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' Z) E) :
    Dqc X ((push f).obj E) ∧ CohomologySupportedOn B S hS X.1 X.2 Z ((push f).obj E) := by
  refine ⟨qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E hE, ?_⟩
  let j := openPointsSubspaceHom B S hS _ Zᶜ hZ.isOpen_compl
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom Zᶜ hZ.isOpen_compl
  have hr : Set.range (pointsMap B S hS _ j.hom) = Zᶜ :=
    Openness.range_ptsMap_openPointsSubspaceHom Zᶜ hZ.isOpen_compl
  have sq := IsPullback.of_hasPullback f j
  -- `L(j')^*E ≅ 0`
  have h₀ : IsZero ((pull (pullback.fst f j)).obj E) :=
    (cohomologySupportedOn_iff_isZero_pull _ (isOpenImmersion_of_isPullback B S hS sq.flip hj)
      (range_pointsMap_fst_eq_compl_preimage f j hr) E).1 hEZ
  -- the square is Tor independent, `j` being flat; Stacks 08IR
  have hTor := TorIndependent.symm B S hS
    (torIndependent_of_isFlat_left j f
      (Openness.isFlatHom_openPointsSubspaceHom Zᶜ hZ.isOpen_compl))
  have := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hfqc hfqs hTor
    E hE
  exact (cohomologySupportedOn_iff_isZero_pull j hj hr _).2
    (((push (pullback.snd f j)).map_isZero h₀).of_iso (@asIso _ _ _ _ _ this))

/-! ### Pullback of a compact generator -/

section LemmaA7

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism whose `Rf_*` is
conservative on `D_qc(Y)`**.  Let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated
algebraic spaces such that `Rf_* E ≅ 0` implies `E ≅ 0` for `E ∈ D_qc(Y)` (GL26 Lemma 3.2 for `f`
quasi-affine), and `W ⊆ |X|` closed with quasi-compact complement.  If `G` is a compact generator
of `D_{qc,W}(X)`, then `Lf^* G` is a compact generator of `D_{qc,f⁻¹(W)}(Y)`.  Lemma A.7 is the case
of a quasi-affine `f` (`isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom`). -/
theorem isCompactObject_and_isZeroDetecting_pullZ_obj_of_conservative
    {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (f : Y ⟶ X) (hcons : ∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) → IsZero E)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) :
    IsCompactObject.{u} ((pullZ f W).obj G) ∧
      IsZeroDetecting ((pullZ f W).obj G) := by
  have hfqc : IsQuasiCompact B S hS f.hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) X.2
      hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom :=
    (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS) Y.2
    hYqs f.hom
  have hWY : IsClosed (pointsMap B S hS Y.1 f.hom ⁻¹' W) :=
    hW.preimage (continuous_pointsMap B S hS f.hom)
  have hWYc : _root_.IsCompact (pointsMap B S hS Y.1 f.hom ⁻¹' W)ᶜ :=
    AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact f hYqc hXqs W hW hWc
  have hGp := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported X hXqc hXqs W hW
    hWc G).1 hGc
  refine ⟨(AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported Y hYqc hYqs _ hWY hWYc
    _).2 (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback f _ hGp), ?_⟩
  let adj := pullPushZAdj f W hfqc hfqs hW
  have : (pushZ f W hfqc hfqs hW).Additive := Functor.IsTriangulated.instAdditive _
  have key : ∀ A, IsZero ((pushZ f W hfqc hfqs hW).obj A) → IsZero A := fun A hA ↦
    IsZero.of_full_of_faithful_of_isZero (ιZ Y _) A
      (hcons _ A.obj.property ((ιZ X W).map_isZero hA))
  exact @WeakApproximability.isZeroDetecting_leftAdjoint_obj _ _ _ _ _ _ _ _ _ _ adj _ _ key G hGg

/-- **Lemma A.7** (`lem:pullback_compact_generator`), **for a morphism given with a factorization**
`f = j ≫ p`, `j : Y ⟶ P` a quasi-compact open immersion and `p : P ⟶ X` affine (every quasi-affine
morphism of qcqs spaces has one, Stacks 081X and 086S; see the module docstring).  For `Y`, `X`
quasi-compact quasi-separated and `W ⊆ |X|` closed with quasi-compact complement, `L(j ≫ p)^* G`
compactly generates `D_{qc,(j ≫ p)⁻¹(W)}(Y)` whenever `G` compactly generates `D_{qc,W}(X)`.
Conservativity: `AlgebraicSpace.isZero_of_isZero_push_of_factorization`.  A special case of
`isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom`. -/
theorem isCompactObject_and_isZeroDetecting_pullZ_obj_of_factorization
    {Y P X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) :
    IsCompactObject.{u} ((pullZ (j ≫ p) W).obj G) ∧
      IsZeroDetecting ((pullZ (j ≫ p) W).obj G) :=
  isCompactObject_and_isZeroDetecting_pullZ_obj_of_conservative
      hYqc hYqs
    hXqc hXqs (j ≫ p)
    (fun E hE h ↦ isZero_of_isZero_push_of_factorization j p hj
        hjqc hp E hE h)
    W hW hWc G hGc hGg

attribute [local instance] isTriangulated_qcohDerived

/-- **Lemma A.7** (`lem:pullback_compact_generator`).  Let `f : Y ⟶ X` be a quasi-affine morphism
of quasi-compact quasi-separated algebraic spaces and `W ⊆ |X|` closed with quasi-compact
complement.  If `G` is a compact generator of `D_{qc,W}(X)`, then `Lf^*G` is a compact generator of
`D_{qc,f⁻¹(W)}(Y)`.  `isCompactObject_and_isZeroDetecting_pullZ_obj_of_conservative`, with the
conservativity of `Rf_*` on `D_qc(Y)` from GL26 Lemma 3.2
(`AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`).

Source statement: "Let `f : Y → X` be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces.  Fix a closed subset `W ⊆ |X|` with quasi-compact complement.  Then `Lf^*G`
compactly generates `D_{qc,f^{-1}(W)}(Y)` whenever `G ∈ D_{qc,W}(X)` does such for
`D_{qc,W}(X)`." -/
@[paper GL26 "lem:pullback_compact_generator"]
theorem isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom
    {Y X : AlgebraicSpaces B S hS}
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (f : Y ⟶ X) (hf : IsQuasiAffineHom f)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (G : DqcZ X W) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) :
    IsCompactObject.{u} ((pullZ f W).obj G) ∧ IsZeroDetecting ((pullZ f W).obj G) :=
  isCompactObject_and_isZeroDetecting_pullZ_obj_of_conservative hYqc hYqs hXqc hXqs f
    (fun E hE h ↦ isZero_of_isZero_push_of_isQuasiAffineHom f hf hYqc hYqs hXqs
      E hE h) W hW hWc G hGc hGg

end LemmaA7

end DCAG.AlgebraicSpace
