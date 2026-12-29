/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategoryGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOfSize
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization

/-!
# The derived category of modules on a ringed site is symmetric monoidal, at general universes

Let `(C, O)` be a ringed site whose objects live in a universe `c` and whose morphisms and sections
live in the universe `u` of the sheaf of rings. `D(Mod(O))` with the derived tensor product of
Stacks 06YU is a symmetric monoidal category (Stacks 0FPT), K-flat resolutions coming from Stacks
06YS. The graded and colimit instances of `Mod(O)` that the monoidal structure on complexes needs
at these universes are global instances here.

## Implementation notes

This is the part of `Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory` that
does not need `C` to be a `SmallCategory.{u}`, for a site `C : Type c` with `[Category.{u} C]`; the
statements and proofs are the same, in the namespace
`DCAG.SheafOfModules.DerivedMonoidalGeneral`.
This applies to the small étale ringed site of an algebraic space.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe d c u

namespace DCAG.SheafOfModules.DerivedMonoidalGeneral

variable {C : Type c} [Category.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- `Mod(O)`, the category of `O`-modules on the ringed site `(C, O)`. -/
abbrev Mod := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R)

/-- `Comp(Mod(O))`, the category of cochain complexes of `O`-modules. -/
abbrev Complexes := CochainComplex (Mod R) ℤ

variable [HasDerivedCategory.{d} (Mod R)]

/-- `D(Mod(O))`, the unbounded derived category of `O`-modules. -/
abbrev DerivedModules := DerivedCategory (Mod R)

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor

/-- Tensoring on the left with a fixed `O`-module preserves the colimits of small shapes, for the
monoidal structure whose tensor product is `DCAG.SheafOfModules.Tensor.sheafTensor R`
(Stacks 05NB). -/
instance preservesColimitsOfSize_tensorLeft (M : Mod R) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
  letI := DCAG.SheafOfModules.preservesColimits_sheafTensorObj R M
  preservesSmallestColimits_of_preservesColimits
    ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M)

/-- Tensoring on the right with a fixed `O`-module preserves the colimits of small shapes. -/
instance preservesColimitsOfSize_tensorRight (M : Mod R) :
    PreservesColimitsOfSize.{0, 0} (tensorRight M) :=
  letI := DCAG.SheafOfModules.preservesColimits_sheafTensorFlipObj R M
  preservesSmallestColimits_of_preservesColimits
    ((DCAG.SheafOfModules.Tensor.sheafTensor R).flip.obj M)

/-- `Mod(O)` has the colimits of every shape in `Type 0`, whatever the universes of the site:
they are sheafified colimits of presheaves of modules. -/
instance hasColimitsOfSize_mod : HasColimitsOfSize.{0, 0} (Mod R) :=
  let _ : HasColimitsOfSize.{0, 0}
      (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R).obj) :=
    inferInstance
  inferInstance

/-- The coproducts along the antidiagonals of two graded `O`-modules exist. -/
instance hasTensor_mod (X₁ X₂ : GradedObject ℤ (Mod R)) : GradedObject.HasTensor X₁ X₂ :=
  fun _ => ((hasColimitsOfSize_mod R).has_colimits_of_shape _).has_colimit _

/-- Tensoring on the left commutes with the coproducts of a threefold graded tensor product. -/
instance hasTensor₄ObjExt_mod (X₁ X₂ X₃ X₄ : GradedObject ℤ (Mod R)) :
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄ :=
  inferInstance

/-- Tensoring on the right commutes with the coproducts of the first two graded variables. -/
instance hasGoodTensor₁₂Tensor_mod (X₁ X₂ X₃ : GradedObject ℤ (Mod R)) :
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃ :=
  inferInstance

/-- Tensoring on the left commutes with the coproducts of the last two graded variables. -/
instance hasGoodTensorTensor₂₃_mod (X₁ X₂ X₃ : GradedObject ℤ (Mod R)) :
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃ :=
  inferInstance

/-- Tensoring on the left preserves the initial object. -/
instance preservesColimit_empty_tensorLeft_mod (X : Mod R) :
    PreservesColimit (Functor.empty.{0} (Mod R)) ((curriedTensor (Mod R)).obj X) :=
  inferInstanceAs (PreservesColimit _ (tensorLeft X))

/-- Tensoring on the right preserves the initial object. -/
instance preservesColimit_empty_tensorRight_mod (X : Mod R) :
    PreservesColimit (Functor.empty.{0} (Mod R)) ((curriedTensor (Mod R)).flip.obj X) :=
  inferInstanceAs (PreservesColimit _ (tensorRight X))

attribute [local instance] CochainComplex.symmetricCategory

omit [HasDerivedCategory.{d} (Mod R)] in
/-- Every complex of `O`-modules receives a quasi-isomorphism from a K-flat one, in the form
the generic construction consumes.  This is `DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso`
  with the
K-flatness read at `curriedTensor (Mod R)`, which is `DCAG.SheafOfModules.Tensor.sheafTensor R`.
-/
theorem exists_kFlat_resolution
    {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : Complexes R) :
    ∃ (P : Complexes R) (f : P ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Mod R)) P ∧ QuasiIso f :=
  let ⟨P, f, hP, _, hf, _⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution_ofSize R G
  ⟨P, f, hP, hf⟩

/-- **The derived category of modules on a ringed site is monoidal**, under the derived
tensor product. -/
@[instance_reducible]
def derivedMonoidal
    {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{d} (Mod R)] :
    MonoidalCategory (DerivedModules R) :=
  CochainComplex.KFlatMonoidal.derivedMonoidal (Mod R) (exists_kFlat_resolution R)

/-- **The derived category of modules on a ringed site is symmetric monoidal**, with the
commutativity constraint induced by the Koszul symmetry of complexes. -/
@[instance_reducible]
def derivedSymmetric
    {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{d} (Mod R)] :
    @SymmetricCategory (DerivedModules R) _ (derivedMonoidal R) :=
  CochainComplex.KFlatMonoidal.derivedSymmetric (Mod R) (exists_kFlat_resolution R)

/-! ### The field types of `SymmetricMonoidalDerived` -/

/-- K-flatness of a complex of `O`-modules, Stacks Tag 06YN, in the spelling
`DCAG.DerivedTensor.RingedSite` uses. -/
abbrev KFlat (K : Complexes R) : Prop :=
  CochainComplex.KFlatBifunctor.KFlat
    (DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} R) K

/-! ### The monoidal structures on `Mod(O)` and `Comp(Mod(O))`, at pinned universes

The sections universe of `SheafOfModules.monoidalCategorySheafTensor` and of the three
structures built on it is `max u v` in the two site universes, which instance synthesis has to
solve from the `u` of `Mod R` at every use.  A monoidal structure on `Comp(Mod(O))` synthesized
from one whose universes are still unsolved is a structure the whiskerings of the
consumers cannot reduce through.  Each of these pins the morphism universe of the site and the
sections universe at the universe `u` of the sheaf of rings, and the object universe at `c`; the
closed structure needs the objects in `u` as well.  They are `local`: the consumers put them back
in scope by name. -/

/-- `Mod(O)` is monoidal, at pinned universes. -/
@[instance_reducible] local instance monoidalCategoryMod : MonoidalCategory (Mod R) :=
  SheafOfModules.monoidalCategorySheafTensor.{u, c, u} R

/-- `Mod(O)` is symmetric monoidal, at pinned universes. -/
@[instance_reducible] local instance symmetricCategoryMod : SymmetricCategory (Mod R) :=
  SheafOfModules.symmetricCategorySheafTensor.{u, c, u} R

/-- `⊗_O` is bilinear on morphisms, at pinned universes. -/
local instance monoidalPreadditiveMod : MonoidalPreadditive (Mod R) :=
  SheafOfModules.monoidalPreadditiveSheafTensor.{u, c, u} R

/-- `Mod(O)` is monoidal closed, at pinned universes, when the objects and the morphisms of the
site lie in the universe of the sheaf of rings. -/
@[instance_reducible] local instance monoidalClosedMod {C : Type u} [SmallCategory.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] : MonoidalClosed (Mod R) :=
  SheafOfModules.monoidalClosedSheafTensor.{u, u, u} R

/-- The graded tensor products of `O`-modules exist. -/
local instance hasTensorMod
    {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{d} (Mod R)] :
    ∀ A B : GradedObject ℤ (Mod R), GradedObject.HasTensor A B :=
  fun _ _ => inferInstance

/-- `Comp(Mod(O))` is monoidal, at pinned universes. -/
@[instance_reducible] local instance monoidalComplexes : MonoidalCategory (Complexes R) :=
  HomologicalComplex.monoidalCategory _ _

end DCAG.SheafOfModules.DerivedMonoidalGeneral

end
