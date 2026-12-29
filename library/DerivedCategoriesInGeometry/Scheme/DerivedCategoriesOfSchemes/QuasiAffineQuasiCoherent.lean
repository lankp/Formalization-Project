/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/QuasiAffineQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionRightAdjointSheafHomLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.TwistedInverseImageRestriction
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction
public import Preliminaries.Tags.StacksAttribute

/-!
# `D_QCoh(𝒪_X)` is compactly generated for a quasi-affine scheme

Compact generation of `D_QCoh` passes from a scheme to any of its quasi-compact open subschemes.
Let `j : U ⟶ X` be a quasi-compact open immersion with `X` quasi-compact. Then

* `j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)` is left adjoint to `Rj_* : D_QCoh(𝒪_U) ⥤ D_QCoh(𝒪_X)`,
  which is `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrictAdjunction`;
* `Rj_*` commutes with direct sums indexed by `Type u` ([Stacks, Tag 08DZ]);
* `Rj_*` is fully faithful, because `j` is an open immersion, so an object of `D_QCoh(𝒪_U)`
  killed by `Rj_*` is zero.

Those are exactly the hypotheses of
`CategoryTheory.Pretriangulated.isCompactlyGenerated_of_reflects_isZero`, so the image under `j^*`
of a compact generator of `D_QCoh(𝒪_X)` is a compact generator of `D_QCoh(𝒪_U)`.

Applied to the quasi-compact open immersion `X ⟶ Spec Γ(X, ⊤)` of a quasi-affine scheme, with the
affine case of [Stacks, Tag 09IS] on the right, this gives **[Stacks, Tag 09IS] for every
quasi-affine scheme** — a strictly larger class than the affine schemes: the punctured affine
plane is quasi-affine and not affine
(`DCAG.Examples.PinchedPlane.puncturedPlane_isQuasiAffine`).

## Main results

The first two items are in the namespace `DCAG.Duality.OpenImmersion`; the remaining names are
relative to the namespace `DCAG.Duality`.

* `isZero_of_isZero_quasiCoherentDerivedPushforward` — an object of `D_QCoh(𝒪_U)` whose derived
  pushforward along an open immersion vanishes is zero.
* `isCompactlyGenerated_quasiCoherentDerivedCategory_of_isOpenImmersion` and
  `exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion` — **compact generation
  of `D_QCoh` passes to a quasi-compact open subscheme**, in the family form of
  [Stacks, Tag 09SQ] and in the single-generator form.
* `QuasiAffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine` —
  **[Stacks, Tag 09IS] for a quasi-affine scheme**: `D_QCoh(𝒪_X)` has a single compact generator.
* `QuasiAffineGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory_of_isQuasiAffine` and
  `…_derivedQuasiCoherent_of_isQuasiAffine` — the same in the
  `CategoryTheory.Pretriangulated.IsCompactlyGenerated` form, at the two spellings of the category
  of `𝒪_X`-modules.

## Implementation notes

**What this does and does not reach.** [Stacks, Tag 09IS] asserts the existence of a single
perfect generator of `D_QCoh(𝒪_X)` for every quasi-compact quasi-separated `X`. The source proves
it by the induction principle [Stacks, Tag 08DR] over the quasi-compact opens of `X`, and that
induction *builds up* from an affine open to larger opens; the transfer carried out here goes the
other way, *down* from a scheme to a quasi-compact open of it, so starting from the affine case it
reaches exactly the schemes admitting a quasi-compact open immersion into an affine scheme, i.e.
the quasi-affine ones ([Stacks, Tag 01P6]). The step of the source's induction is carried out
in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/QcqsCompactGeneration.lean`;
the
caveat recorded on the affine case in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/AffineQuasiCoherent.lean`
continues to
name what is missing — [Stacks, Tag 09IQ] at a quasi-compact quasi-separated scheme and the
implication *perfect ⇒ compact* of [Stacks, Tag 09M1], the latter resting on the Hom formula of
[Stacks, Tag 08DQ], of which the library has only closure properties of a dévissage with no base
case.

Nothing here needs either of those two: the affine base case produces a generator already
exhibited as *compact*, and compactness, not perfectness, is what travels along `j^*`. So the
generator produced below is likewise compact rather than perfect.

**The transfer is cheap and the direction matters.** Both halves are formal. Compactness of
`j^* P` is the adjunction bijection together with the commutation of `Rj_*` with direct sums;
generation is the adjunction bijection together with full faithfulness of `Rj_*`. Neither uses
that `j^*` is fully faithful — it is not — and neither uses a triangulated structure. They are
`CategoryTheory.isCompactObject_map_of_adjunction` and
`CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_ofObj_map_of_reflects_isZero` of
`library/Preliminaries/DerivedCategories/CompactGenerationAdjunction.lean`.

**The model.** Everything is at the locally small derived category of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, supplied by instance
search, as in the
affine file: [Stacks, Tag 0A8G] asks for direct sums indexed by the *morphism* universe, and only
at this model is that universe `u`. No `attribute [local instance] HasDerivedCategory.standard`
appears, and none may: the three inputs —
`DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrictAdjunction`,
`DCAG.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit` and
`DerivedPushforward.LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward`
— are available here precisely because the first two are stated at a free `HasDerivedCategory`
binder and the third at the locally small model.

**What [Stacks, Tag 0AA2] still needs.** The implementation notes of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/AffineQuasiCoherent.lean`
record that
closing [Stacks, Tag 0AA2] needs two things: the transport of
`StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionTwistedInverseImage.lean` off
`CategoryTheory.HasDerivedCategory.standard`, *and* [Stacks, Tag 09IS] for the source of the
closed immersion, an arbitrary object of `FTS S`. The first of those is now available —
`DCAG.Duality.LocallySmall.exists_isDerivedSheafHomRightAdjoint_of_fts_of_isAffine_unconditional`
of
`Scheme/DualityForSchemes/ClosedImmersionRightAdjointSheafHomLocallySmall.lean` —
so the affineness of `X.left` there is the *only* thing left, and it is there only to make
[Stacks, Tag 09IS] available. The theorem at the end of this file weakens it to
quasi-affineness; removing it outright still waits on the tag at a quasi-compact quasi-separated
scheme.

**`j` is quasi-separated for free.** An open immersion is a monomorphism, hence a quasi-separated
morphism, so only `QuasiCompact j` is an instance argument; for `j` the inclusion of a
quasi-compact open of a quasi-separated scheme it is automatic, and for `X.toSpecΓ` out of a
quasi-affine scheme it is Mathlib's instance for a quasi-compact source.

## References

* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 09SQ](https://stacks.math.columbia.edu/tag/09SQ)
* [Stacks Project, Tag 01P6](https://stacks.math.columbia.edu/tag/01P6)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0AA2](https://stacks.math.columbia.edu/tag/0AA2)
* [Stacks Project, Tag 0CR0](https://stacks.math.columbia.edu/tag/0CR0)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality.OpenImmersion

/-! ### Restriction along an open immersion, on the quasi-coherent derived categories -/

section Restrict

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **Restriction along an open immersion preserves quasi-coherent cohomology**, in the form of
the hypothesis `hres` of `DCAG.Duality.OpenImmersion.quasiCoherentDerivedRestrict`. This is
`DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict` read on an object of
`D_QCoh(𝒪_X)`. -/
theorem isQuasicoherent_homology_derivedRestrict
    (K : DCAG.Duality.quasiCoherentDerivedCategory X) (i : ℤ) :
    ((DerivedCategory.homologyFunctor U.Modules i).obj
      ((derivedRestrict j).obj K.obj)).IsQuasicoherent :=
  derivedCategoryB_derivedRestrict j K.obj K.2 i

/-- **`j^* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_U)`** along an open immersion, with the preservation of
quasi-coherence discharged by
`DCAG.Duality.OpenImmersion.isQuasicoherent_homology_derivedRestrict`. -/
abbrev restrictedDerivedRestrict :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤
      DCAG.Duality.quasiCoherentDerivedCategory U :=
  quasiCoherentDerivedRestrict j (isQuasicoherent_homology_derivedRestrict j)

/-- `j^*` restricted to the quasi-coherent derived categories is compatible with the inclusions:
`(restricted j^*) ⋙ ι ≅ ι ⋙ j^*`, by definition of the restriction. -/
abbrev restrictedDerivedRestrictCompιIso :
    restrictedDerivedRestrict j ⋙ (DerivedCategoryB.derivedCategoryB (A := U.Modules)
        (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι ≅
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙ derivedRestrict j :=
  (DerivedCategoryB.derivedCategoryB (A := U.Modules)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)).liftCompιIso _
      (isQuasicoherent_homology_derivedRestrict j)

/-- The restriction of `j^*` to the quasi-coherent derived categories commutes with the shift,
because its composite with the fully faithful inclusion does. -/
instance commShift_restrictedDerivedRestrict :
    (restrictedDerivedRestrict j).CommShift ℤ :=
  Functor.CommShift.ofComp (restrictedDerivedRestrictCompιIso j) ℤ

/-- The restriction of `j^*` to the quasi-coherent derived categories is additive, because its
composite with the faithful additive inclusion is. -/
instance additive_restrictedDerivedRestrict : (restrictedDerivedRestrict j).Additive :=
  haveI : (restrictedDerivedRestrict j ⋙ (DerivedCategoryB.derivedCategoryB (A := U.Modules)
      (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι).Additive :=
    Functor.additive_of_iso (restrictedDerivedRestrictCompιIso j).symm
  Functor.additive_of_comp_faithful (restrictedDerivedRestrict j)
    (DerivedCategoryB.derivedCategoryB (A := U.Modules)
      (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι

end Restrict

/-! ### `Rj_*` reflects the zero object -/

section Reflect

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  (hpush : ∀ (K : DCAG.Duality.quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DCAG.Duality.derivedPushforward j).obj K.obj)).IsQuasicoherent)

/-- **An object of `D_QCoh(𝒪_U)` killed by `Rj_*` is zero**, for `j : U ⟶ X` an open immersion.
The inclusion of `D_QCoh` is additive, so the vanishing may be read in `D(𝒪_X)`; `j^*` is additive
too, so `j^* Rj_* E` vanishes; and the counit `j^* Rj_* E ⟶ E` is invertible because `j` is an
open immersion ([Stacks, Tag 08DF]),
`DCAG.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit`. The inclusion is
faithful, so the vanishing descends to `D_QCoh(𝒪_U)`.

This is full faithfulness of `Rj_*` in the only form the generation argument consumes. -/
theorem isZero_of_isZero_quasiCoherentDerivedPushforward
    (E : DCAG.Duality.quasiCoherentDerivedCategory U)
    (h : IsZero ((DCAG.Duality.quasiCoherentDerivedPushforward j hpush).obj E)) : IsZero E := by
  have h₁ : IsZero ((DCAG.Duality.derivedPushforward j).obj E.obj) :=
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.map_isZero h
  have h₂ : IsZero E.obj :=
    ((derivedRestrict j).map_isZero h₁).of_iso
      (asIso ((derivedRestrictPushforwardAdjunction j).counit.app E.obj)).symm
  rw [IsZero.iff_id_eq_zero]
  refine (DerivedCategoryB.derivedCategoryB (A := U.Modules)
    (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι.map_injective ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 h₂

end Reflect

/-! ### Compact generation passes to a quasi-compact open subscheme -/

section Transfer

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
  [AlgebraicGeometry.QuasiCompact j] [CompactSpace X]

/-- The adjunction `j^* ⊣ Rj_*` on the quasi-coherent derived categories of a quasi-compact open
immersion into a quasi-compact scheme, with both preservation hypotheses discharged: the one for
`Rj_*` by part (1) of [Stacks, Tag 08D5] and the one for `j^*` by exactness of restriction. -/
abbrev restrictedDerivedRestrictAdjunction :
    restrictedDerivedRestrict j ⊣ DCAG.Duality.quasiCoherentDerivedPushforward j
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j) :=
  quasiCoherentDerivedRestrictAdjunction j (isQuasicoherent_homology_derivedRestrict j)
    (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)

/-- **`Rj_*` commutes with direct sums indexed by `Type u`** on the quasi-coherent derived
categories of a quasi-compact open immersion into a quasi-compact scheme: [Stacks, Tag 08DZ] at
the locally small model. -/
theorem preservesColimitsOfShape_discrete_restrictedDerivedPushforward (α : Type u) :
    PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward j
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
  DerivedPushforward.LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward
    j _ α

/-- Local instance form of the commutation of `Rj_*` with direct sums. -/
private instance instPreservesColimitsOfShapeDiscreteRestrictedDerivedPushforward
    (α : Type u) :
    PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward j
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)) :=
  preservesColimitsOfShape_discrete_restrictedDerivedPushforward j α

include j in
/-- **A single compact generator of `D_QCoh` restricts to one on a quasi-compact open
subscheme.** The single-generator form of
`isCompactlyGenerated_quasiCoherentDerivedCategory_of_isOpenImmersion`, which is the shape
[Stacks, Tag 09IS] states. -/
theorem exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion
    (hX : ∃ P : DCAG.Duality.quasiCoherentDerivedCategory X,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator) :
    ∃ P : DCAG.Duality.quasiCoherentDerivedCategory U,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator := by
  obtain ⟨P, hc, hg⟩ := hX
  have : (DCAG.Duality.quasiCoherentDerivedPushforward j
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs j)).Additive :=
    (restrictedDerivedRestrictAdjunction j).right_adjoint_additive
  exact ⟨(restrictedDerivedRestrict j).obj P,
    isCompactObject_map_of_adjunction (restrictedDerivedRestrictAdjunction j) hc,
    ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero
      (restrictedDerivedRestrictAdjunction j)
      (isZero_of_isZero_quasiCoherentDerivedPushforward j _) hg⟩

end Transfer

end DCAG.Duality.OpenImmersion

/-! ### Tag 09IS for a quasi-affine scheme -/

namespace DCAG.Duality.QuasiAffineGeneration

/-- **[Stacks, Tag 09IS] for a quasi-affine scheme.** `D_QCoh(𝒪_X)` is generated by a single
compact object.

A quasi-affine scheme is quasi-compact and `X ⟶ Spec Γ(X, ⊤)` is an open immersion
([Stacks, Tag 01P6], Mathlib's `AlgebraicGeometry.Scheme.IsQuasiAffine`), so this is the affine
case `AffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine`
restricted along that immersion by
`OpenImmersion.exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion`.
The generator is therefore the restriction to `X` of the structure sheaf of `Spec Γ(X, ⊤)` in
degree zero, which is `𝒪_X` in degree zero — the source's own generator. -/
@[stacks 09IS "FOR A QUASI-AFFINE SCHEME, and with the generator exhibited as a COMPACT rather \
  than a perfect object. This weakens the affine hypothesis of \
  DCAG.Duality.AffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine \
  but does NOT reach the tag's quasi-compact quasi-separated statement. The route is the reverse \
  of the source's: compact generation passes DOWN from a scheme to a quasi-compact open of it, by \
  DCAG.Duality.OpenImmersion.\
  isCompactlyGenerated_quasiCoherentDerivedCategory_of_isOpenImmersion, \
  so from the affine case it reaches exactly the schemes with a quasi-compact open immersion into \
  an affine scheme, the quasi-affine ones. The source's own induction over the quasi-compact \
  opens, Tag 08DR, goes the other way and still needs Tag 09IQ at a quasi-compact \
  quasi-separated scheme and the implication perfect implies compact of Tag 09M1, neither of \
  which is in the library; see the implementation notes of \
  library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/AffineQuasiCoherent.lean. Nothing \
  here needs either: the generator is compact by construction and compactness is what the \
  consumers of the tag ask for"]
theorem exists_isCompactObject_isWeakTriangulatedGenerator_of_isQuasiAffine (X : Scheme.{u})
    [X.IsQuasiAffine] :
    ∃ P : DCAG.Duality.quasiCoherentDerivedCategory X,
      IsCompactObject.{u} P ∧ (ObjectProperty.singleton P).IsWeakTriangulatedGenerator :=
  DCAG.Duality.OpenImmersion.exists_isCompactObject_isWeakTriangulatedGenerator_of_isOpenImmersion
    X.toSpecΓ
    (DCAG.Duality.AffineGeneration.exists_isCompactObject_isWeakTriangulatedGenerator_of_isAffine
      (Spec Γ(X, ⊤)))

end DCAG.Duality.QuasiAffineGeneration

end
