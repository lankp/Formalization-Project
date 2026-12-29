/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedTensorTorAmplitudeOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeOverSheaf
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CompositionCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectThickening
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectJacobsonAffineStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkCompact
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.AffineCoverOfOpen
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Tor amplitude over the base of a derived tensor product with a flat complex

Let `f : X ⟶ S` be a morphism of schemes, `E` a perfect object of `D(𝒪_X)` and `𝒢` a bounded
complex of `𝒪_X`-modules whose terms are flat over `S` and supported in a quasi-compact subset `Z`
of `X`. Then `E ⊗^L_{𝒪_X} 𝒢` has finite Tor dimension over `S`.

## Main results

* `DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIsoOfDerivedTensorProduct`: the
  stalk of `E ⊗^L F`, for any derived tensor product of [Stacks, Tag 06YU], is the canonical
  derived tensor product of the stalks.

## References

* [Stacks Project, Tag 0DJQ](https://stacks.math.columbia.edu/tag/0DJQ)
* [Stacks Project, Tag 0B66](https://stacks.math.columbia.edu/tag/0B66)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ K L : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules R) ℤ,
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- **The stalk of a derived tensor product is the derived tensor product of the stalks**, for
any derived tensor product `T` of [Stacks, Tag 06YU]: the isomorphism
`derivedTensorStalkIsoOfKFlat` on K-flat representatives of `E` and `F`. -/
def derivedTensorStalkIsoOfDerivedTensorProduct
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (E F : DerivedCategory (DCAG.DerivedTensor.RingedSite.Modules R)) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        ((T.tensor.obj E).obj F) ≅
      ((stalkDerivedTensor R x).obj
          ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj E)).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj F) :=
  (AlgebraicGeometry.SheafOfModules.stalkFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
      (((T.tensor.obj _).mapIso (kFlatModelIso R F) ≪≫
          (T.tensor.mapIso (kFlatModelIso R E)).app F).symm ≪≫
        T.comparison _ _ (kFlat_kFlatModel R E) (kFlat_kFlatModel R F) ≪≫
        ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison _ _
          (kFlat_kFlatModel R E) (kFlat_kFlatModel R F)).symm) ≪≫
    (derivedTensorStalkIsoOfKFlat R x _ _ (kFlat_kFlatModel R E) (kFlat_kFlatModel R F)).symm ≪≫
    ((stalkDerivedTensor R x).mapIso
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
            (kFlatModelIso R E))).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso
      ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
          (kFlatModelIso R F))

end DCAG.SheafOfModules.DerivedTensorStalk

namespace AlgebraicGeometry

open DCAG.TorAmplitude StrictlyPerfect

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The stalk ring of the structure sheaf of `X` is commutative, at every point. -/
local instance commRing_stalk_structure_derivedTensor (y : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u} X.toRingedSpace).obj y)) :=
  RingedSpace.commRing_stalk_structureSheafOfRings _ _

/-- Restriction of scalars along any ring homomorphism is additive. -/
local instance (priority := 10000) additive_restrictScalars_dt
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    (ModuleCat.restrictScalars.{u} φ).Additive :=
  ⟨fun {_ _} {_ _} => rfl⟩

/-- Restriction of scalars along any ring homomorphism preserves finite limits. -/
local instance (priority := 10000) preservesFiniteLimits_restrictScalars_dt
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits φ

/-- Restriction of scalars along any ring homomorphism preserves finite colimits. -/
local instance (priority := 10000) preservesFiniteColimits_restrictScalars_dt
    {A B : Type u} [Ring A] [Ring B] (φ : A →+* B) :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u} φ) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits φ

end AlgebraicGeometry

end
