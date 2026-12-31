/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HasFiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ToposPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineGlobalFunctionsRingHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleKFlat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.Injectives.KInjective.RightAdjointOfExact
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.AffineLocal

/-!
# Morphisms of algebraic spaces of finite Tor dimension

## Main definitions

* `AlgebraicGeometry.Space.HasFiniteTorDimension`: for every square of affine étale charts over the
  morphism, the ring map has finite Tor dimension.

## Main results

* `AlgebraicGeometry.Space.HasFiniteTorDimension.of_isFlat`: a flat morphism has finite Tor
  dimension.

## References

* [Stacks Project, Tag 0E4S](https://stacks.math.columbia.edu/tag/0E4S)
* [Stacks Project, Tag 0DKI](https://stacks.math.columbia.edu/tag/0DKI)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/- The standard model of the derived category: the derived functors this file uses (derived
pullback, pushforward, tensor product and internal Hom on ringed sites and topoi) are stated
on it, so the statements here must be too. -/
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism `g : Y' ⟶ Y` of algebraic spaces has finite Tor dimension if for every square of
affine étale charts `V' ⟶ V` over `g` the ring map `Γ(V, 𝒪) ⟶ Γ(V', 𝒪)` has finite Tor dimension. -/
structure HasFiniteTorDimension {Y Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) : Prop where
  /-- The ring maps of the affine étale chart squares over `g` have finite Tor dimension. -/
  hasFiniteTorDimensionRingHom :
    ∀ (V V' : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
      [IsAffine ((BigFppfOver.toScheme B S hS).obj V')]
      (b : (⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ : AlgebraicSpaces B S hS) ⟶ Y)
      (c : (⟨yoneda.obj V', isAlgebraicSpace_yoneda B S hS V'⟩ : AlgebraicSpaces B S hS) ⟶ Y')
      (g₀ : V' ⟶ V), IsEtale B S hS b.hom → IsEtale B S hS c.hom →
      representedSpaceMap B S hS g₀ ≫ b = c ≫ g →
      HasFiniteTorDimensionRingHom (representedAffineRingCatHom B S hS g₀).hom

/-- A flat ring map has finite Tor dimension. -/
theorem hasFiniteTorDimensionRingHom_of_flat {R R' : Type u} [CommRing R] [CommRing R']
    (φ : R →+* R') (hφ : φ.Flat) : HasFiniteTorDimensionRingHom φ := by
  let := φ.toAlgebra
  refine ⟨0, 0, (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
    R _ 0 0).2 ?_⟩
  refine DCAG.TorAmplitude.hasFlatRepresentative_of_iso.{u, u}
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app (ModuleCat.of R R'))
    ((DCAG.TorAmplitude.hasFlatRepresentative_single_zero_iff.{u, u}
      (ModuleCat.of R R')).2 hφ)

/-- A flat morphism of algebraic spaces has finite Tor dimension. -/
theorem HasFiniteTorDimension.of_isFlat {Y Y' : AlgebraicSpaces B S hS} {g : Y' ⟶ Y}
    (hg : IsFlat B S hS g.hom) : HasFiniteTorDimension g where
  hasFiniteTorDimensionRingHom V V' _ _ b c g₀ hb hc h := by
    have hfl : Flat ((BigFppfOver.toScheme B S hS).map g₀) :=
      hg V' V c.hom b.hom g₀ ((isEtale_iff_presheaf_of_yoneda B S hS c.hom).1 hc)
        ((isEtale_iff_presheaf_of_yoneda B S hS b.hom).1 hb) (congrArg (fun k => k.hom) h)
    exact hasFiniteTorDimensionRingHom_of_flat _
      (HasRingHomProperty.appTop (P := @Flat) _ hfl)

end AlgebraicGeometry.Space

end
