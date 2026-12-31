/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/StalkInvertibleCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkInvertibleTransport
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.MoreOnAlgebra.Tor.CanonicalTensorDerivedBifunctor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# Derived stalks of invertible objects, for the canonical monoidal structures

The derived tensor product makes `D(𝒪)` and `D(𝒪_x)` symmetric monoidal categories, with the
structure sheaf and the stalk ring in degree zero as units. An invertible object `K` of `D(𝒪)` has
invertible derived stalks in `D(𝒪_x)`.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorStalk.stalkMonoidal`,
  `DCAG.SheafOfModules.DerivedTensorStalk.stalkBraided`: the symmetric monoidal structure on
  `D(𝒪_x)`.
* `DCAG.SheafOfModules.DerivedTensorStalk.stalkTensorComparison`,
  `DCAG.SheafOfModules.DerivedTensorStalk.stalkUnitComparison`: its tensor product is the derived
  tensor product, and its unit is the stalk ring in degree zero.

## Main results

* `DCAG.SheafOfModules.DerivedTensorStalk.isInvertible_derivedStalk`: derived stalks of invertible
  objects are invertible.

## Implementation notes

The structure on `D(𝒪_x)` is given by definitions with the stalk ring in `RingCat`. It is
constructed for the ring structure derived from a `CommRing`, and instance search does not find that
the two agree. It exists for `HasDerivedCategory.standard` only.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SheafOfModules

universe u

namespace DCAG.SheafOfModules.DerivedTensorStalk

attribute [local instance] DCAG.SheafOfModules.KFlatStalkCriterion.monoidalStalkModuleCat
  DCAG.SheafOfModules.KFlatStalkCriterion.monoidalPreadditiveStalkModuleCat
  stalkKFlatQ_isLocalization stalkKFlatQLeft_isLocalization
  SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {Z : TopCat.{u}}
  (Rc : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology Z) CommRingCat.{u})
  (x : Z)

/-! ### The structure of `Mod(𝒪_Z)`

These instances name the universes of the site `Opens Z`, which instance search does not find. -/

/-- Weak equivalences of presheaves of abelian groups on `Opens Z` are the locally bijective
morphisms. The search for this instance is long, so that it is named. -/
local instance wEqualsLocallyBijectiveSpace :
    (Opens.grothendieckTopology Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

/-- `⊗_{𝒪_Z}` is additive in its first variable. -/
local instance sheafTensorAdditiveSpace :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} Rc).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_additive (J := Opens.grothendieckTopology Z) Rc

/-- `ℱ ⊗_{𝒪_Z} -` is additive. -/
local instance sheafTensorObjAdditiveSpace (A : SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Rc)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u} Rc).obj A).Additive :=
  DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive (J := Opens.grothendieckTopology Z) Rc A

/-- The monoidal structure on `Mod(𝒪_Z)` whose tensor product is `⊗_{𝒪_Z}`. -/
local instance monoidalSpace : MonoidalCategory
    (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc) :=
  SheafOfModules.monoidalCategorySheafTensor (J := Opens.grothendieckTopology Z) Rc

/-- The graded tensor products of `𝒪_Z`-modules exist. -/
local instance hasTensorSpace : ∀ (X₁ X₂ : GradedObject ℤ
    (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)), GradedObject.HasTensor X₁ X₂ :=
  fun _ _ ↦ inferInstance

/-- The left-bracketed triple graded tensor products of `𝒪_Z`-modules are good. -/
local instance hasGoodTensor₁₂TensorSpace : ∀ (X₁ X₂ X₃ : GradedObject ℤ
    (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)),
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃ := fun _ _ _ ↦ inferInstance

/-- The right-bracketed triple graded tensor products of `𝒪_Z`-modules are good. -/
local instance hasGoodTensorTensor₂₃Space : ∀ (X₁ X₂ X₃ : GradedObject ℤ
    (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃ := fun _ _ _ ↦ inferInstance

/-- A morphism out of a fourfold graded tensor product of `𝒪_Z`-modules is determined on the
summands. -/
local instance hasTensor₄ObjExtSpace : ∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ
    (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)),
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄ := fun _ _ _ _ ↦ inferInstance

variable [HasDerivedCategory.{u + 1} (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)]

/-! ### The monoidal structure on the derived category of the stalk ring -/

/-- The standard derived category of modules over the stalk ring. -/
abbrev stalkStd : HasDerivedCategory.{u + 1} (ModuleCat.{u} (stalkRing Rc x)) :=
  HasDerivedCategory.standard _

/-- The monoidal structure on `D(𝒪_x)` given by the derived tensor product ([Stacks, Tag 0FNQ]). -/
@[instance_reducible]
def stalkMonoidal :
    letI := stalkStd Rc x
    MonoidalCategory (DerivedCategory (ModuleCat.{u} (stalkRing Rc x))) :=
  (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (stalkRing Rc x : Type u)).choose

/-- The braiding of the derived tensor product on `D(𝒪_x)`: the exchange of the factors, with the
sign `(-1)^{pq}` in degrees `p` and `q` ([Stacks, Tag 0FNQ]). -/
@[instance_reducible]
def stalkBraided :
    letI := stalkStd Rc x
    letI := stalkMonoidal Rc x
    BraidedCategory (DerivedCategory (ModuleCat.{u} (stalkRing Rc x))) :=
  (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (stalkRing Rc x : Type u)).choose_spec.choose.toBraidedCategory

/-- The tensor product of `stalkMonoidal` is the derived tensor product. -/
def stalkTensorComparison :
    letI := stalkStd Rc x
    letI := stalkMonoidal Rc x
    ∀ A B : DerivedCategory (ModuleCat.{u} (stalkRing Rc x)),
      A ⊗ B ≅ ((CochainComplex.KFlatBifunctor.derivedBifunctor
        (curriedTensor (ModuleCat.{u} (stalkRing Rc x)))).obj A).obj B :=
  fun A B ↦ CochainComplex.DerivedTensor.monoidalTensorObjIsoDerivedBifunctorObj
    (stalkRing Rc x : Type u) A B

/-- The unit of `stalkMonoidal` is the stalk ring in degree zero. -/
def stalkUnitComparison :
    letI := stalkStd Rc x
    letI := stalkMonoidal Rc x
    𝟙_ (DerivedCategory (ModuleCat.{u} (stalkRing Rc x))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (stalkRing Rc x)) 0).obj
        (ModuleCat.of (stalkRing Rc x) (stalkRing Rc x)) :=
  CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj (stalkRing Rc x : Type u)

/-! ### Invertibility passes to derived stalks -/

/-- An invertible object of `D(𝒪)`, for the derived tensor product, has an invertible derived stalk
in `D(𝒪_x)` at every point. -/
theorem isInvertible_derivedStalk
    (K : DerivedCategory (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc))
    (hK : letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Rc
      CategoryTheory.MonoidalCategory.IsInvertible K) :
    letI := stalkStd Rc x
    letI := stalkMonoidal Rc x
    CategoryTheory.MonoidalCategory.IsInvertible ((derivedStalk Rc x).obj K) :=
  let := stalkStd Rc x
  let : ∀ (left right : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
      HomologicalComplex.HasMapBifunctor left right
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Rc) (ComplexShape.up ℤ) :=
    fun left right ↦ DCAG.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor Rc left right
  isInvertible_derivedStalk_of_isInvertible Rc x
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Rc)
    (stalkMonoidal Rc x) (stalkBraided Rc x)
    (fun A B ↦ ((CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso
      (DCAG.SheafOfModules.DerivedMonoidal.Mod Rc)
      (DCAG.SheafOfModules.DerivedMonoidal.exists_kFlat_resolution Rc)).app A).app B)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso Rc)
    (stalkTensorComparison Rc x) (stalkUnitComparison Rc x) K hK

end DCAG.SheafOfModules.DerivedTensorStalk

end
