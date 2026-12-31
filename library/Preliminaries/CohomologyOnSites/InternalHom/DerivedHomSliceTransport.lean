/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomSliceTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.PushforwardAlongEquivalence
import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules

/-!
# The derived internal Hom along a slice followed by an equivalence of ringed sites

Let `U` be an object of a ringed site `X` and `e : Y ≌ X/U` an equivalence of ringed sites, as for
an open immersion of schemes or an étale chart of an algebraic space. The derived internal Hom
commutes with the restriction of modules to `X/U` followed by `e_*`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sliceEquivTransport`: restriction to `X/U` followed by `e_*`.
* `AlgebraicGeometry.RingedSite.sliceEquivTransportDerivedSheafHomIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.isKInjective_sliceEquivTransport`: `sliceEquivTransport` preserves
  K-injective complexes.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules.Tensor Opposite

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSite.{u, u, u}} (U : X.C) (e : Y.C ≌ (X.over U).C)
  [e.functor.IsContinuous Y.J (X.over U).J] [e.inverse.IsContinuous (X.over U).J Y.J]

instance : (e.functor ⋙ overForget X U).IsContinuous Y.J X.J :=
  Functor.isContinuous_comp e.functor (overForget X U) Y.J (X.over U).J X.J

variable (φ : ringSheaf Y.O ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{u} Y.J (X.over U).J).obj
      (ringSheaf (X.over U).O))

/-- `φ` as the morphism of sheaves of rings of the composite `Y ⥤ X/U ⥤ X`. -/
def sliceEquivRingHom : ringSheaf Y.O ⟶
    ((e.functor ⋙ overForget X U).sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj
      (ringSheaf X.O) := φ

/-- Restriction of modules to `X/U` followed by `e_*`. -/
abbrev sliceEquivTransport :
    SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf Y.O) :=
  SheafOfModules.pushforward.{u} (sliceEquivRingHom U e φ)

/-- `sliceEquivTransport` is the composite of the restriction to `X/U` and `e_*`. -/
def overFunctorCompPushforwardIso :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U :
        SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf (X.over U).O)) ⋙
      (SheafOfModules.pushforward.{u} φ :
        SheafOfModules.{u} (ringSheaf (X.over U).O) ⥤ SheafOfModules.{u} (ringSheaf Y.O)) ≅
      sliceEquivTransport U e φ :=
  Iso.refl _

variable [IsIso φ]

instance : IsIso (sliceEquivRingHom U e φ) := ‹IsIso φ›

/-- `sliceEquivTransport` is left exact. -/
theorem sliceEquivTransport_preservesFiniteLimits :
    PreservesFiniteLimits (sliceEquivTransport U e φ) :=
  let P : SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf (X.over U).O) :=
    SheafOfModules.overFunctor.{u} (ringSheaf X.O) U
  have : PreservesFiniteLimits P := inferInstanceAs <|
    PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)
  let G : SheafOfModules.{u} (ringSheaf (X.over U).O) ⥤ SheafOfModules.{u} (ringSheaf Y.O) :=
    SheafOfModules.pushforward.{u} φ
  have : PreservesFiniteLimits G :=
    preservesFiniteLimits_pushforward_of_equivalence e φ
  comp_preservesFiniteLimits P G

/-- `sliceEquivTransport` is right exact. -/
theorem sliceEquivTransport_preservesFiniteColimits :
    PreservesFiniteColimits (sliceEquivTransport U e φ) :=
  let P : SheafOfModules.{u} (ringSheaf X.O) ⥤ SheafOfModules.{u} (ringSheaf (X.over U).O) :=
    SheafOfModules.overFunctor.{u} (ringSheaf X.O) U
  have : PreservesFiniteColimits P := inferInstanceAs <|
    PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U)
  let G : SheafOfModules.{u} (ringSheaf (X.over U).O) ⥤ SheafOfModules.{u} (ringSheaf Y.O) :=
    SheafOfModules.pushforward.{u} φ
  have : PreservesFiniteColimits G :=
    preservesFiniteColimits_pushforward_of_equivalence e φ
  comp_preservesFiniteColimits P G

/-- `sliceEquivTransport` preserves K-injective complexes. -/
theorem isKInjective_sliceEquivTransport
    (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) [I.IsKInjective] :
    ((pushforwardComplex _ (sliceEquivRingHom U e φ)).obj I).IsKInjective :=
  let I' : CochainComplex (SheafOfModules.{u} (ringSheaf (X.over U).O)) ℤ := restrictComplex X I U
  have : I'.IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over X.J (ringSheaf X.O) U I
  isKInjective_pushforward_of_equivalence (X := X.over U) (Y := Y) e φ I'

/-- `e_* (RSheafHom(K, L)|_U) ≅ RSheafHom(e_* (K|_U), e_* (L|_U))`. -/
@[stacks 08JB]
def sliceEquivTransportDerivedSheafHomIso [PreservesFiniteLimits (sliceEquivTransport U e φ)]
    [PreservesFiniteColimits (sliceEquivTransport U e φ)]
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (sliceEquivTransport U e φ).mapDerivedCategory.obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj
        (op ((sliceEquivTransport U e φ).mapDerivedCategory.obj K))).obj
          ((sliceEquivTransport U e φ).mapDerivedCategory.obj L) :=
  pushforwardDerivedSheafHomIso (e.functor ⋙ overForget X U) (sliceEquivRingHom U e φ)
    (fun I _ ↦ isKInjective_sliceEquivTransport U e φ I) K L

end AlgebraicGeometry.RingedSite

end
