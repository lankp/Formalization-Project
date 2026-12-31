/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategory.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedCategoryGeneral.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorReseatGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files joined; one statement
for sites with objects in any universe; shorter statements and docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The symmetric monoidal derived category of a ringed site

Let `(C, O)` be a ringed site. Its derived category `D(O)` is symmetric monoidal with the derived
tensor product, and the unit is `O` in degree zero. The objects of `C` lie in any universe `c`; the
morphisms, the sections and the modules lie in one universe `u`. The small étale site of an
algebraic space is such a site.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal`,
  `DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric`: the symmetric monoidal structure.
* `DCAG.SheafOfModules.DerivedMonoidal.symmetricMonoidalDerived`: this structure with the comparison
  `K ⊗ L ≅ Tot(K ⊗_O L)` for K-flat complexes and the isomorphism of its unit with `O`.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe d c u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type c} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The category `Mod(O)` of `O`-modules on the ringed site `(C, O)`. -/
abbrev Mod := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R)

/-- The category `Comp(Mod(O))` of cochain complexes of `O`-modules. -/
abbrev Complexes := CochainComplex (Mod R) ℤ

/-- The unbounded derived category `D(O)` of `O`-modules. -/
abbrev DerivedModules [HasDerivedCategory.{d} (Mod R)] := DerivedCategory (Mod R)

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  SheafOfModules.monoidalCategorySheafTensor SheafOfModules.symmetricCategorySheafTensor
  SheafOfModules.monoidalPreadditiveSheafTensor

/-! ### Colimits of modules and the tensor product -/

/-- The functor `M ⊗_O -` preserves small colimits (Tag 05NB). -/
instance preservesColimitsOfSize_tensorLeft (M : Mod R) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft M) :=
  letI := DCAG.SheafOfModules.preservesColimits_sheafTensorObj R M
  preservesSmallestColimits_of_preservesColimits
    ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M)

/-- The functor `- ⊗_O M` preserves small colimits. -/
instance preservesColimitsOfSize_tensorRight (M : Mod R) :
    PreservesColimitsOfSize.{0, 0} (tensorRight M) :=
  letI := DCAG.SheafOfModules.preservesColimits_sheafTensorFlipObj R M
  preservesSmallestColimits_of_preservesColimits
    ((DCAG.SheafOfModules.Tensor.sheafTensor R).flip.obj M)

/-- `Mod(O)` has the colimits over small categories in the lowest universe. -/
instance hasColimitsOfSize_mod : HasColimitsOfSize.{0, 0} (Mod R) :=
  let _ : HasColimitsOfSize.{0, 0}
      (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R).obj) :=
    inferInstance
  inferInstance

/-- The tensor product of two graded `O`-modules exists. -/
instance hasTensor_mod (X₁ X₂ : GradedObject ℤ (Mod R)) : GradedObject.HasTensor X₁ X₂ :=
  fun _ ↦ ((hasColimitsOfSize_mod R).has_colimits_of_shape _).has_colimit _

/-- The functor `X ⊗_O -` commutes with the coproducts of a threefold graded tensor product. -/
instance hasTensor₄ObjExt_mod (X₁ X₂ X₃ X₄ : GradedObject ℤ (Mod R)) :
    GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄ :=
  inferInstance

/-- The functor `- ⊗_O X` commutes with the coproducts of a graded tensor product. -/
instance hasGoodTensor₁₂Tensor_mod (X₁ X₂ X₃ : GradedObject ℤ (Mod R)) :
    GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃ :=
  inferInstance

/-- The functor `X ⊗_O -` commutes with the coproducts of a graded tensor product. -/
instance hasGoodTensorTensor₂₃_mod (X₁ X₂ X₃ : GradedObject ℤ (Mod R)) :
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃ :=
  inferInstance

/-- The functor `X ⊗_O -` preserves the initial object. -/
instance preservesColimit_empty_tensorLeft_mod (X : Mod R) :
    PreservesColimit (Functor.empty.{0} (Mod R)) ((curriedTensor (Mod R)).obj X) :=
  inferInstanceAs (PreservesColimit _ (tensorLeft X))

/-- The functor `- ⊗_O X` preserves the initial object. -/
instance preservesColimit_empty_tensorRight_mod (X : Mod R) :
    PreservesColimit (Functor.empty.{0} (Mod R)) ((curriedTensor (Mod R)).flip.obj X) :=
  inferInstanceAs (PreservesColimit _ (tensorRight X))

attribute [local instance] CochainComplex.symmetricCategory

/-! ### The symmetric monoidal structure -/

/-- Every complex of `O`-modules receives a quasi-isomorphism from a K-flat complex. -/
theorem exists_kFlat_resolution (G : Complexes R) :
    ∃ (P : Complexes R) (f : P ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Mod R)) P ∧ QuasiIso f :=
  let ⟨P, f, hP, _, hf, _⟩ := DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution R G
  ⟨P, f, hP, hf⟩

/-- A complex of `O`-modules is K-flat if the total complex of its tensor product with every acyclic
complex is acyclic (Tag 06YN). -/
abbrev KFlat (K : Complexes R) : Prop :=
  CochainComplex.KFlatBifunctor.KFlat (DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} R) K

section

variable [HasDerivedCategory.{d} (Mod R)]

/-- The derived category of a ringed site is monoidal with the derived tensor product. -/
@[instance_reducible]
def derivedMonoidal : MonoidalCategory (DerivedModules R) :=
  CochainComplex.KFlatMonoidal.derivedMonoidal (Mod R) (exists_kFlat_resolution R)

/-- The derived category of a ringed site is symmetric monoidal.  The braiding comes from the
symmetry of complexes with the Koszul signs. -/
@[instance_reducible]
def derivedSymmetric : @SymmetricCategory (DerivedModules R) _ (derivedMonoidal R) :=
  CochainComplex.KFlatMonoidal.derivedSymmetric (Mod R) (exists_kFlat_resolution R)

/-- The unit of the monoidal category `D(O)` is `O` in degree zero. -/
def canonicalUnitIso :
    letI := derivedMonoidal R
    𝟙_ (DerivedModules R) ≅ (DerivedCategory.singleFunctor (Mod R) 0).obj
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R)) :=
  CochainComplex.KFlatMonoidal.derivedUnitIso (Mod R) (exists_kFlat_resolution R)

/-- For K-flat complexes the tensor product of a monoidal structure on `D(O)` is the total complex
of `- ⊗_O -`. -/
abbrev Comparison [MonoidalCategory (DerivedModules R)] :=
  ∀ K L : Complexes R, KFlat R K → KFlat R L →
    Iso (C := DerivedModules R)
      (MonoidalCategoryStruct.tensorObj (C := DerivedModules R)
        ((DerivedCategory.Q (C := Mod R)).obj K) ((DerivedCategory.Q (C := Mod R)).obj L))
      ((DerivedCategory.Q (C := Mod R)).obj (K ⊗ L))

/-- The unit of a monoidal structure on `D(O)` is `O` in degree zero. -/
abbrev UnitIso [MonoidalCategory (DerivedModules R)] :=
  Iso (C := DerivedModules R) (𝟙_ (DerivedModules R))
    ((DerivedCategory.Q (C := Mod R)).obj ((CochainComplex.singleFunctor (Mod R) 0).obj
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} R))))

/-- A symmetric monoidal structure on `D(O)` whose tensor product is the derived tensor product: for
K-flat complexes it is the total complex of `- ⊗_O -`.  The unit is `O` in degree zero. -/
structure SymmetricMonoidalDerived where
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory (DerivedModules R)
  /-- The symmetry. -/
  symmetric : SymmetricCategory (DerivedModules R)
  /-- For K-flat complexes the tensor product is the total complex of `- ⊗_O -`. -/
  comparison : Comparison R
  /-- The unit is `O` in degree zero. -/
  unitIso : UnitIso R

/-- The derived category of a ringed site is symmetric monoidal; the tensor product is the derived
tensor product and the unit is `O` in degree zero. -/
def symmetricMonoidalDerived : SymmetricMonoidalDerived R where
  monoidal := derivedMonoidal R
  symmetric := derivedSymmetric R
  comparison _ _ hK hL :=
    CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R) hK hL
  unitIso := CochainComplex.KFlatMonoidal.derivedUnitIso (Mod R) (exists_kFlat_resolution R)

end

/-! ### The monoidal structures with fixed universes

The universe of the sections in `SheafOfModules.monoidalCategorySheafTensor` is a maximum, which
Lean does not solve from `Mod R`. These instances fix it. They are local; other files name them. -/

/-- `Mod(O)` is monoidal. -/
@[instance_reducible] local instance monoidalCategoryMod : MonoidalCategory (Mod R) :=
  SheafOfModules.monoidalCategorySheafTensor.{u, c, u} R

/-- `Mod(O)` is symmetric monoidal. -/
@[instance_reducible] local instance symmetricCategoryMod : SymmetricCategory (Mod R) :=
  SheafOfModules.symmetricCategorySheafTensor.{u, c, u} R

/-- The tensor product of `O`-modules is additive in both variables. -/
local instance monoidalPreadditiveMod : MonoidalPreadditive (Mod R) :=
  SheafOfModules.monoidalPreadditiveSheafTensor.{u, c, u} R

/-- `Mod(O)` is closed monoidal if the objects of the site lie in the universe of the sections. -/
@[instance_reducible] local instance monoidalClosedMod {C : Type u} [SmallCategory.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] : MonoidalClosed (Mod R) :=
  SheafOfModules.monoidalClosedSheafTensor.{u, u, u} R

/-- `Comp(Mod(O))` is monoidal. -/
@[instance_reducible] local instance monoidalComplexes : MonoidalCategory (Complexes R) :=
  HomologicalComplex.monoidalCategory _ _

end DCAG.SheafOfModules.DerivedMonoidal

end
