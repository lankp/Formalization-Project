/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/LocalCompleteIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalCompleteIntersection
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Affine
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Composition
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeAtLocally
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Local complete intersection morphisms to a Gorenstein scheme

## Main results

* `AlgebraicGeometry.isGorenstein_of_isOpenImmersion`: an open subscheme of a Gorenstein scheme is
  Gorenstein.
* `AlgebraicGeometry.isGorenstein_of_isLocalCompleteIntersectionMorphism`: the source of a local
  complete intersection morphism to a Gorenstein scheme is Gorenstein.

## References

* [Stacks Project, Tag 0BVA](https://stacks.math.columbia.edu/tag/0BVA)
-/

@[expose] public section

open CategoryTheory DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace AlgebraicGeometry

/-- Let `x` be a point of an affine open `U`.  The local ring at `x` is Gorenstein if and only if
the localization of `Γ(X, U)` at the prime of `x` is. -/
private theorem isGorensteinLocalRing_stalk_iff_atPrime {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) [IsLocallyNoetherian X] [IsNoetherianRing Γ(X, U)] (x : U) :
    Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x.1) ↔
      Dualizing.IsGorensteinLocalRing
        (Localization.AtPrime (hU.primeIdealOf x).asIdeal) := by
  let p := (hU.primeIdealOf x).asIdeal
  let : Algebra Γ(X, U) (X.presheaf.stalk x.1) := X.presheaf.algebra_section_stalk x
  have : IsLocalization.AtPrime (X.presheaf.stalk x.1) p := hU.isLocalization_stalk x
  exact DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x.1)
      (Localization.AtPrime p)).toRingEquiv

/-- The sections of a Gorenstein scheme over an affine open form a Gorenstein ring. -/
private theorem isGorensteinRing_sections_of_isGorenstein {X : Scheme.{u}} [IsGorenstein X]
    {U : X.Opens} (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] :
    Dualizing.IsGorensteinRing Γ(X, U) := by
  intro p hp
  obtain ⟨x, hx⟩ : ∃ x : U, (hU.primeIdealOf x).asIdeal = p := by
    refine ⟨hU.isoSpec.inv.base ⟨p, hp⟩, ?_⟩
    have : (hU.isoSpec.inv ≫ hU.isoSpec.hom).base ⟨p, hp⟩ = (⟨p, hp⟩ : PrimeSpectrum Γ(X, U)) := by
      rw [hU.isoSpec.inv_hom_id]; rfl
    exact congrArg PrimeSpectrum.asIdeal this
  subst hx
  exact (isGorensteinLocalRing_stalk_iff_atPrime hU x).mp
    (IsGorenstein.isGorensteinLocalRing x.1)

/-- Let `j` be an open immersion.  The local ring at `x` is Gorenstein if and only if that at `j x`
is. -/
private theorem isGorensteinLocalRing_stalk_iff_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X) :
    Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) ↔
      Dualizing.IsGorensteinLocalRing (Y.presheaf.stalk (j.base x)) :=
  DCAG.Duality.isGorensteinLocalRing_ringEquiv_iff
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.symm

/-- A scheme with an open immersion into a Gorenstein scheme is Gorenstein. -/
public theorem isGorenstein_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] [IsGorenstein Y] : IsGorenstein X := by
  have : IsLocallyNoetherian Y := IsGorenstein.toIsLocallyNoetherian
  have : IsLocallyNoetherian X := isLocallyNoetherian_of_isOpenImmersion j
  refine { toIsLocallyNoetherian := ‹_›, isGorensteinLocalRing := fun x ↦ ?_ }
  exact (isGorensteinLocalRing_stalk_iff_of_isOpenImmersion j x).mpr
    (IsGorenstein.isGorensteinLocalRing (j.base x))

/-- The local rings of an affine scheme with a local complete intersection morphism to an affine
Gorenstein scheme are Gorenstein. -/
private theorem isGorensteinLocalRing_stalk_of_isAffine {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsGorenstein X] [IsLocallyNoetherian Y] (g : Y ⟶ X)
    (hg : IsLocalCompleteIntersectionMorphism g) (y : Y) :
    Dualizing.IsGorensteinLocalRing (Y.presheaf.stalk y) := by
  have : IsLocallyNoetherian X := IsGorenstein.toIsLocallyNoetherian
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  exact (isGorensteinLocalRing_stalk_iff_atPrime (isAffineOpen_top Y) ⟨y, trivial⟩).mpr
    (Dualizing.isGorensteinRing_of_isLocalCompleteIntersection g.appTop.hom
      ((isLocalCompleteIntersectionMorphism_iff_appTop g).mp hg)
      (isGorensteinRing_sections_of_isGorenstein (isAffineOpen_top X)) _)

/-- The source of a local complete intersection morphism to a Gorenstein scheme is Gorenstein. -/
@[stacks 0BVA]
public theorem isGorenstein_of_isLocalCompleteIntersectionMorphism {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : IsLocalCompleteIntersectionMorphism f) (hX : IsGorenstein X) : IsGorenstein Y := by
  have : IsLocallyNoetherian X := IsGorenstein.toIsLocallyNoetherian
  have : LocallyOfFiniteType f :=
    (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
      (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.finiteType_holdsForLocalizationAway).left).mpr fun y ↦ (hf y).1
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  refine { toIsLocallyNoetherian := ‹_›, isGorensteinLocalRing := fun y ↦ ?_ }
  obtain ⟨V, U, hyU, hUV, -⟩ := (hf y).1
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  have : IsGorenstein V.1.toScheme := isGorenstein_of_isOpenImmersion V.1.ι
  exact (isGorensteinLocalRing_stalk_iff_of_isOpenImmersion U.1.ι ⟨y, hyU⟩).mp
    (isGorensteinLocalRing_stalk_of_isAffine (f.resLE V.1 U.1 hUV)
      (isLocalCompleteIntersectionMorphism_resLE f hf V.1 U.1 hUV) _)

end AlgebraicGeometry
