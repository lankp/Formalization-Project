/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Summands
public import Preliminaries.CohomologyOnSites.TorAmplitude.DirectSummands
public import Preliminaries.CohomologyOnSites.TorAmplitude.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOfSize
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DirectSummands
import Preliminaries.Tags.StacksAttribute

/-!
# The objects of `D(𝒪_X)` perfect relative to a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is flat and locally
of finite presentation.  The `Y`-perfect objects of `D(𝒪_X)` of Stacks 0DKN, packaged as a
property of the objects of `D(𝒪_X)`, form a strictly full, saturated, triangulated
subcategory.  This is Stacks 0DKR.

## Main definitions

* `AlgebraicGeometry.Space.isPerfectRelativeTo`: relative perfectness as a property of the
  objects of `D(𝒪_X)`.
* `AlgebraicGeometry.Space.canonicalSliceDerivedTensorProduct`: the family of derived tensor
  products on the slices of the small étale site that the Tor clause is measured against,
  constructed by Stacks 06YU.
* `AlgebraicGeometry.Space.isPerfectRelativeToCanonical`: relative perfectness measured against
  that family, so a property of `f` alone.

## Main results

* `AlgebraicGeometry.Space.isClosedUnderIsomorphisms_isPerfectRelativeTo`: relative
  perfectness is invariant under isomorphism in `D(𝒪_X)`, so the `Y`-perfect objects form a
  strictly full subcategory.
* `AlgebraicGeometry.Space.isTriangulated_isPerfectRelativeTo`: the subcategory is
  triangulated, i.e. also closed under extensions.
* `AlgebraicGeometry.Space.isClosedUnderIsomorphisms_isPerfectRelativeToCanonical`,
  `isSaturated_`, `containsZero_`, `isStableUnderShift_` and
  `isTriangulated_isPerfectRelativeToCanonical`: the same five clauses for `f` itself, with the
  family of derived tensor products on the slices discharged.

## Implementation notes

Each closure property splits along the two clauses of relative perfectness.  Isomorphism
invariance transports the pseudo-coherent witness and, for the Tor clause, uses
`DCAG.SheafOfModules.DerivedTensorProduct.HasTorAmplitude.of_iso` with the same covering and
interval.  Saturation is Stacks 08FW in the form
`AlgebraicGeometry.RingedSite.isPseudoCoherent_left_of_biprod_general`, with independent
universes since the small étale ringed site of `X` is `RingedSite.{u + 1, u, u}`, and a retract
argument for the Tor clause.  Triangulatedness is two-out-of-three in a distinguished triangle:
Stacks 08FV via `AlgebraicGeometry.RingedSite.isPseudoCoherent_of_distinguished_general` and
Stacks 08G2 via
`DCAG.SheafOfModules.DerivedTensorProduct.locallyHasFiniteTorDimension_of_distinguished`.
Closure under extensions needs a common refinement of two coverings, and so the transport of
finite Tor dimension along an arrow of the site,
`DCAG.SheafOfModules.DerivedTensorProduct.OfEssentiallySmall.finiteTorDimensionRestricts`,
available because the small étale site is essentially `u`-small.

Finite Tor dimension on a slice is measured against a derived tensor product datum on it, so
every clause first takes the family `T` of Stacks 0DKN; the clauses are then restated at
`AlgebraicGeometry.Space.canonicalSliceDerivedTensorProduct`, built by Stacks 06YU.  Saturation
needs, in addition, sheafification and a derived category on each slice of the small étale site
for `𝒪_X`-modules; these are hypotheses of the statement.

## References

* [Stacks Project, Tag 0DKR](https://stacks.math.columbia.edu/tag/0DKR)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
* [Stacks Project, Tag 08G2](https://stacks.math.columbia.edu/tag/08G2)
* [Stacks Project, Tag 05RB](https://stacks.math.columbia.edu/tag/05RB)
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
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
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

/-- The objects of `D(𝒪_X)` perfect relative to `Y` (Stacks 0DKN), viewed as a property of the
objects of `D(𝒪_X)`. -/
def isPerfectRelativeTo
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U)) :
    ObjectProperty (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :=
  fun E => IsPerfectRelativeTo B S hS f hflat hlfp T E

/-- Pseudo-coherence of an object of `D(𝒪_X)` transports along an isomorphism. -/
private theorem isPseudoCoherent_of_iso
    {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (ε : E ≅ E')
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E' := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := h
  exact ⟨K, hK, ⟨eK ≪≫ ε⟩⟩

omit [HasDerivedCategory.{d} (Modules.{u, u} B S hS X.1 X.2)] in
/-- Locally finite Tor dimension of an object of `D(f⁻¹𝒪_Y)` transports along an
isomorphism. -/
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
  refine ⟨P, hP, fun {V} g hg => ?_⟩
  obtain ⟨a, b, hab⟩ := hdata g hg
  exact ⟨a, b, hab.of_iso
    ((RingedSite.derivedRestriction.{u + 1, u, u, e}
      (inverseImageRingedSite B S hS f) V).mapIso ε)⟩

/-- For a morphism `f : X ⟶ Y` of algebraic spaces which is flat and locally of finite
presentation, the `Y`-perfect objects of `D(𝒪_X)` form a *strictly full* subcategory:
relative perfectness is invariant under isomorphism in `D(𝒪_X)`. -/
@[stacks 0DKR "isomorphism closure"]
theorem isClosedUnderIsomorphisms_isPerfectRelativeTo
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (T : ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U)) :
    (isPerfectRelativeTo B S hS f hflat hlfp T).IsClosedUnderIsomorphisms :=
  ⟨fun ε h => ⟨isPseudoCoherent_of_iso B S hS ε h.1,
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

open DCAG.SheafOfModules.DerivedTensorProduct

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

/-- The small étale site of `X` is essentially `u`-small (Stacks 03ED), restated for the
projection of `AlgebraicGeometry.Space.inverseImageRingedSite`, which instance search does not
unfold. -/
local instance essentiallySmall_inverseImageRingedSite :
    EssentiallySmall.{u} (inverseImageRingedSite B S hS f).C :=
  inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS X.1))

/-! ### The five clauses for an actual morphism `f : X ⟶ Y`, with no parameter left -/

/-- The canonical family of derived tensor products on the slices of
`AlgebraicGeometry.Space.inverseImageRingedSite`: on the slice over `U` it is
`DCAG.SheafOfModules.canonicalDerivedTensorProduct` of Stacks 06YU. -/
def canonicalSliceDerivedTensorProduct :
    ∀ U : (inverseImageRingedSite B S hS f).C,
      DCAG.SheafOfModules.DerivedTensorProduct.{u + 1, u, u, e}
        ((inverseImageRingedSite B S hS f).over U) :=
  fun U => DCAG.SheafOfModules.canonicalDerivedTensorProduct
    ((inverseImageRingedSite B S hS f).over U)

/-- An object `E` of `D(𝒪_X)` is *perfect relative to `Y`* (Stacks 0DKN) when it is
pseudo-coherent and, read through restriction of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X`, locally has
finite Tor dimension, measured against
`AlgebraicGeometry.Space.canonicalSliceDerivedTensorProduct`. -/
abbrev IsPerfectRelativeToCanonical
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  IsPerfectRelativeTo B S hS f hflat hlfp (canonicalSliceDerivedTensorProduct B S hS f) E

/-- The `Y`-perfect objects of `D(𝒪_X)`, as a property of the objects of `D(𝒪_X)`, with the
family of derived tensor products on the slices discharged by Stacks 06YU. -/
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
/-- For a morphism `f : X ⟶ Y` of algebraic spaces which is flat and locally of finite
presentation, the `Y`-perfect objects of `D(𝒪_X)` form a *strictly full* subcategory. -/
@[stacks 0DKR "isomorphism closure, for an actual f"]
theorem isClosedUnderIsomorphisms_isPerfectRelativeToCanonical
    (hflat : IsFlat B S hS f.hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS f.hom) :
    (isPerfectRelativeToCanonical B S hS f hflat hlfp).IsClosedUnderIsomorphisms :=
  isClosedUnderIsomorphisms_isPerfectRelativeTo B S hS f hflat hlfp _

end AlgebraicGeometry.Space

end
