/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# Relatively perfect complexes for the canonical derived tensor products

## Main definitions

* `IsPerfectRelativeToCanonical`: the objects of `D(𝒪_X)` that are perfect relative to `Y`, for the
  canonical derived tensor products.

## Main results

* `isClosedUnderIsomorphisms_isPerfectRelativeToCanonical`: the property is closed under
  isomorphisms.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03ED, 06YU, 0DKN, 0DKR
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Sheaves.ToposPushforward
open scoped ZeroObject

namespace AlgebraicGeometry.Space

universe u d e

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

variable (f : X ⟶ Y)
    [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)]
    [HasDerivedCategory.{e} (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f))]

variable
    [∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
      HasSheafify ((smallEtaleRingedSite B S hS X.1 X.2).J.over U) AddCommGrpCat.{u}]

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

variable
    [∀ U : (inverseImageRingedSite B S hS f).C,
      HasDerivedCategory.{e}
        (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U))]

attribute [local instance] RingedSite.sliceHasDerivedCategory
  DCAG.SheafOfModules.DerivedTensorProduct.sliceDerived

variable
    [∀ U : (inverseImageRingedSite B S hS f).C,
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O).Additive]
    [∀ (U : (inverseImageRingedSite B S hS f).C) M,
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O).obj M).Additive]
    [∀ (U : (inverseImageRingedSite B S hS f).C)
        (K L : CochainComplex
          (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor
          ((inverseImageRingedSite B S hS f).over U).O) (ComplexShape.up ℤ)]

attribute [local instance] DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor

/-- The objects of `D(𝒪_X)` that are perfect relative to `Y`. -/
def isPerfectRelativeTo
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U)) :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  fun E ↦ IsPerfectRelativeTo B S hS f hflat hlfp T E

/-- An object isomorphic to a pseudo-coherent one is pseudo-coherent. -/
private theorem isPseudoCoherent_of_iso
    {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (ε : E ≅ E')
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E' := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := h
  exact ⟨K, hK, ⟨eK ≪≫ ε⟩⟩

omit [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)] in
/-- An object isomorphic to one that locally has finite Tor dimension locally has finite Tor
dimension. -/
private theorem locallyHasFiniteTorDimension_of_iso
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U))
    {F F' : RingedSite.DerivedModules.{u + 1, u, u, e} (inverseImageRingedSite B S hS f)}
    (ε : F ≅ F')
    (h : DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension T F) :
    DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension T F' := by
  intro U
  obtain ⟨P, hP, hdata⟩ := h U
  refine ⟨P, hP, fun {V} g hg ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hdata g hg
  exact ⟨a, b, hab.of_iso
    ((RingedSite.derivedRestriction.{u + 1, u, u, e}
      (inverseImageRingedSite B S hS f) V).mapIso ε)⟩

/-- An object isomorphic to one that is perfect relative to `Y` is perfect relative to `Y`. -/
@[stacks 0DKR "isomorphism closure"]
theorem isClosedUnderIsomorphisms_isPerfectRelativeTo
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U)) :
    (isPerfectRelativeTo B S hS f hflat hlfp T).IsClosedUnderIsomorphisms :=
  ⟨fun ε h ↦ ⟨isPseudoCoherent_of_iso B S hS ε h.1,
    locallyHasFiniteTorDimension_of_iso B S hS f T
      ((derivedScalarRestriction B S hS f).mapIso ε) h.2⟩⟩

variable
    [∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
    [hDerX : ∀ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
      HasDerivedCategory.{d}
        (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).over U))]

variable
    [(DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (inverseImageRingedSite B S hS f).O).Additive]
    [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (inverseImageRingedSite B S hS f).O).obj M).Additive]
    [∀ (K L : CochainComplex
        (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (DCAG.SheafOfModules.Tensor.sheafTensor (inverseImageRingedSite B S hS f).O)
        (ComplexShape.up ℤ)]

/-- The small étale site of `X` is essentially small. -/
local instance essentiallySmall_inverseImageRingedSite :
    EssentiallySmall.{u} (inverseImageRingedSite B S hS f).C :=
  inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS X.1))

/-- The canonical derived tensor products on the slices of `inverseImageRingedSite`. -/
def canonicalSliceDerivedTensorProduct :
    ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U) :=
  fun U ↦ DCAG.SheafOfModules.canonicalDerivedTensorProduct
    ((inverseImageRingedSite B S hS f).over U)

/-- The object `E` of `D(𝒪_X)` is perfect relative to `Y`, for the canonical derived tensor
products. -/
abbrev IsPerfectRelativeToCanonical
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  IsPerfectRelativeTo B S hS f hflat hlfp (canonicalSliceDerivedTensorProduct B S hS f) E

/-- The objects of `D(𝒪_X)` that are perfect relative to `Y`, for the canonical derived tensor
products. -/
def isPerfectRelativeToCanonical
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom) :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  isPerfectRelativeTo B S hS f hflat hlfp (canonicalSliceDerivedTensorProduct B S hS f)

omit hDerX [(DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
    (inverseImageRingedSite B S hS f).O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
    (inverseImageRingedSite B S hS f).O).obj M).Additive]
  [∀ (K L : CochainComplex
      (RingedSite.Modules.{u + 1, u, u} (inverseImageRingedSite B S hS f)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor (inverseImageRingedSite B S hS f).O)
      (ComplexShape.up ℤ)] in
/-- An object isomorphic to one that is perfect relative to `Y`, for the canonical derived tensor
products, is perfect relative to `Y`. -/
@[stacks 0DKR "isomorphism closure, for an actual f"]
theorem isClosedUnderIsomorphisms_isPerfectRelativeToCanonical
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom) :
    (isPerfectRelativeToCanonical B S hS f hflat hlfp).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_isPerfectRelativeTo B S hS f hflat hlfp _

end AlgebraicGeometry.Space

end
