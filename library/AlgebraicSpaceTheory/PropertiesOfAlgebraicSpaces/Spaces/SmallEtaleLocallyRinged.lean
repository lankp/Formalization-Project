/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleLocallyRinged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import SchemeTheory.Divisors.Meromorphic.RegularIdealSheaves

/-!
# The small étale site is locally ringed

The small étale site of an algebraic space with its structure sheaf is a locally ringed site: its
stalks at geometric points are the étale local rings.

## Main results

* `AlgebraicGeometry.Space.isLocalRing_presheafFiber_structurePresheaf`: the stalk of the structure
  sheaf at a geometric point is a local ring.
* `AlgebraicGeometry.Space.smallEtaleRingedSite_isLocallyRinged`: the small étale ringed site is
  locally ringed.

## References

* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- The functor that raises the universe of a commutative ring preserves filtered colimits. -/
private theorem commRingULiftFunctor_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u, u} commRingULiftFunctor.{u, u + 1} := by
  have : HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ?_⟩⟩
  let G := forget CommRingCat.{u + 1}
  have : PreservesFilteredColimitsOfSize.{u, u} G :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _
  have : ReflectsColimit (K ⋙ commRingULiftFunctor.{u, u + 1}) G :=
    reflectsColimit_of_reflectsIsomorphisms _ G
  have : PreservesColimit K (commRingULiftFunctor.{u, u + 1} ⋙ G) := by
    change PreservesColimit K (forget CommRingCat.{u} ⋙ uliftFunctor.{u + 1, u})
    infer_instance
  exact preservesColimit_of_reflects_of_preserves commRingULiftFunctor.{u, u + 1} G

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The stalk of the structure sheaf of an algebraic space at a geometric point is a local ring. -/
theorem isLocalRing_presheafFiber_structurePresheaf (x : GeometricPoint B S hS F)
    (hF : IsAlgebraicSpace B S hS F) :
    IsLocalRing (((etaleSitePoint B S hS F x hF).presheafFiber (A := CommRingCat.{u})).obj
      (structurePresheaf B S hS F)) := by
  have : HasColimitsOfSize.{u, u} CommRingCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  have : HasColimitsOfShape (geometricFiber B S hS F x).Elementsᵒᵖ CommRingCat.{u + 1} :=
    hasColimitsOfShape_of_equivalence
      (AsSmall.equiv.{u, u + 1, u + 1}
        (C := (geometricFiber B S hS F x).Elementsᵒᵖ)).symm
  have := commRingULiftFunctor_preservesFilteredColimits.{u}
  let p := etaleSitePoint B S hS F x hF
  let R := structurePresheaf B S hS F
  let L := liftedStructurePresheaf B S hS F
  let e := neighborhoodFiberElementsEquiv B S hS F x
  let D : (geometricFiber B S hS F x).Elementsᵒᵖ ⥤ CommRingCat.{u + 1} :=
    (Functor.Elements.π (geometricFiber B S hS F x)).op ⋙ L
  have hlocal : IsLocalRing ((p.presheafFiber (A := CommRingCat.{u + 1})).obj L) := by
    have : IsLocalRing (colimit (C := CommRingCat.{u + 1}) (e.functor.op ⋙ D)) :=
      isLocalRing_etaleLocalRing B S hS F hF x
    exact (Functor.Final.colimitIso e.functor.op D).commRingCatIsoToRingEquiv.isLocalRing
  have : IsLocalRing (((Functor.whiskeringRight _ _ _).obj commRingULiftFunctor.{u, u + 1} ⋙
      p.presheafFiber).obj R) := hlocal
  have : IsLocalRing (ULift.{u + 1} ((p.presheafFiber (A := CommRingCat.{u})).obj R)) :=
    ((p.presheafFiberCompIso commRingULiftFunctor.{u, u + 1}).app R).commRingCatIsoToRingEquiv
      |>.isLocalRing
  exact (ULift.ringEquiv :
    ULift.{u + 1} ((p.presheafFiber (A := CommRingCat.{u})).obj R) ≃+* _).isLocalRing

/-- The small étale site of an algebraic space with its structure sheaf is a locally ringed site. -/
@[stacks 04KH]
theorem smallEtaleRingedSite_isLocallyRinged (hF : IsAlgebraicSpace B S hS F) :
    RingedSite.IsLocallyRinged (smallEtaleRingedSite B S hS F hF) := by
  apply RingedSite.isLocallyRinged_of_local_stalks (smallEtaleRingedSite B S hS F hF)
    (ObjectProperty.ofObj (fun x ↦ etaleSitePoint B S hS F x hF))
    (isConservativeFamilyOfPoints_etaleSitePoint B S hS F hF)
  rintro _ ⟨x⟩
  exact isLocalRing_presheafFiber_structurePresheaf B S hS F x hF

end AlgebraicGeometry.Space

end
