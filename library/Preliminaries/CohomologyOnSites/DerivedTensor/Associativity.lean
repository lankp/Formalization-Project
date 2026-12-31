/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Associativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# Associativity of the derived tensor product on a ringed site

Let `(C, O)` be a ringed site and let `T` be a derived tensor product on `D(Mod(O))`. For
objects `K`, `L`, `M` of `D(Mod(O))` there is an isomorphism

`(K ⊗^L_O L) ⊗^L_O M ≅ K ⊗^L_O (L ⊗^L_O M)`,

natural in each of the three variables separately.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso`: the tensor product of
  `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` is isomorphic to the bifunctor of a
  prescribed derived tensor product.
* `DCAG.SheafOfModules.DerivedMonoidal.reseatedDerivedMonoidal`: a monoidal structure on
  `D(Mod(O))` whose tensor product is the bifunctor of a prescribed derived tensor product, on
  the nose.
* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator`: the associativity
  isomorphism of a derived tensor product over the structure sheaf.

## Main results

* `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator_naturality_left`,
  `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator_naturality_middle`,
  `DCAG.SheafOfModules.DerivedMonoidal.derivedTensorAssociator_naturality_right`: naturality
  of the associator in each of the three variables.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w d

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)

/-- The tensor product of the monoidal structure
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` on the derived category is isomorphic, as
a bifunctor, to the bifunctor of an arbitrary derived tensor product. -/
def derivedTensorMonoidalIso :
    @curriedTensor (DerivedModules R) _ (derivedMonoidal R) ≅ T.tensor :=
  derivedTensorBifunctorIso R ≪≫ derivedBifunctorTensorIso R T

/-- The monoidal structure on the derived category of modules whose tensor product is a
prescribed derived tensor product, on the nose: the structure
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal` transported along
`DCAG.SheafOfModules.DerivedMonoidal.derivedTensorMonoidalIso` by
`CategoryTheory.MonoidalCategory.reseat`. -/
@[instance_reducible]
def reseatedDerivedMonoidal : MonoidalCategory (DerivedModules R) :=
  @reseat (DerivedModules R) _ (derivedMonoidal R) _ _
    (derivedTensorMonoidalIso R T) (canonicalUnitIso R)

/-- Associativity of the derived tensor product: `(K ⊗^L L) ⊗^L M ≅ K ⊗^L (L ⊗^L M)`, the
associator of `DCAG.SheafOfModules.DerivedMonoidal.reseatedDerivedMonoidal`. -/
def derivedTensorAssociator (K L M : DerivedModules R) :
    (T.tensor.obj ((T.tensor.obj K).obj L)).obj M ≅
      (T.tensor.obj K).obj ((T.tensor.obj L).obj M) :=
  letI := reseatedDerivedMonoidal R T
  α_ K L M

/-- The associator is natural in the first variable. -/
theorem derivedTensorAssociator_naturality_left {K K' : DerivedModules R} (f : K ⟶ K')
    (L M : DerivedModules R) :
    (T.tensor.map ((T.tensor.map f).app L)).app M ≫ (derivedTensorAssociator R T K' L M).hom =
      (derivedTensorAssociator R T K L M).hom ≫
        (T.tensor.map f).app ((T.tensor.obj L).obj M) :=
  @associator_naturality_left (DerivedModules R) _ (reseatedDerivedMonoidal R T) _ _ f L M

end DCAG.SheafOfModules.DerivedMonoidal

end
