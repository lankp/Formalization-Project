/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/TensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# The structure sheaf is the unit of the tensor product

Let `(C, O)` be a ringed site.

## Main definitions

* `DCAG.SheafOfModules.sheafTensorUnitNatIsoFreeSections`: the isomorphism `F ⊗ O ≅ F`, natural in
  the sheaf of modules `F`.
* `DCAG.SheafOfModules.tensorComplexUnitIsoFreeSections`: the isomorphism `K ⊗ O[0] ≅ K` for a
  complex `K`.

## Main results

* `DCAG.SheafOfModules.isKFlat_single_unit`: the complex `O[0]` is K-flat.

## Implementation notes

The declarations without the suffix `FreeSections` use the monoidal structure on sheaves of modules
and need sections in the universe `max u v` of the site. Those with it hold for every universe.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor

/-- The functor `- ⊗ O` is the tensor product with the unit of the monoidal structure. -/
lemma sheafTensor_flip_obj_unit_eq :
    (DCAG.SheafOfModules.Tensor.sheafTensor R).flip.obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) =
      tensorUnitRight (_root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))
        := by
  rw [← _root_.SheafOfModules.curriedTensor_sheafTensor R,
    ← _root_.SheafOfModules.tensorUnit_sheafTensor R]

/-- The isomorphism `F ⊗ O ≅ F`, natural in the sheaf of modules `F`. -/
def sheafTensorUnitNatIso :
    (DCAG.SheafOfModules.Tensor.sheafTensor R).flip.obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) ≅
      𝟭 (_root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  eqToIso (sheafTensor_flip_obj_unit_eq R) ≪≫
    rightUnitorNatIso (_root_.SheafOfModules.{max u v} (DCAG.SheafOfModules.Tensor.ringSheaf R))

variable [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, max u v, max u v} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, max u v, max u v} R).obj M).Additive]
  [∀ (K L : CochainComplex (_root_.SheafOfModules.{max u v}
      (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

open CochainComplex.KFlatBifunctor in
/-- The complex `p ↦ K^p ⊗ O` is `K`. -/
def rowComplexUnitIso
    (K : CochainComplex (_root_.SheafOfModules.{max u v}
      (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ) :
    rowComplex (DCAG.SheafOfModules.Tensor.sheafTensor R) K
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) ≅ K :=
  (NatIso.mapHomologicalComplex (sheafTensorUnitNatIso R) (ComplexShape.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app K

/-- The isomorphism `K ⊗ O[0] ≅ K` for a complex `K`. -/
def tensorComplexUnitIso
    (K : CochainComplex (_root_.SheafOfModules.{max u v}
      (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ) :
    ((DCAG.SheafOfModules.Tensor.tensorComplex R).obj K).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R))) ≅ K :=
  CochainComplex.KFlatBifunctor.totalSingleIso (DCAG.SheafOfModules.Tensor.sheafTensor R) K
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf R)) ≪≫
    rowComplexUnitIso R K

/-! ### The unit law at a free universe of the sections -/

section FreeSections

variable (S : Sheaf J CommRingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.Tensor.ringSheafPresheafMonoidalCategory

/-- The isomorphism `F ⊗ O ≅ F`, for sections in an arbitrary universe. -/
def sheafTensorUnitIsoFreeSections
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf S)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor S).flip.obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S))).obj F ≅ F :=
  (DCAG.SheafOfModules.Tensor.sheafification S).mapIso
      (ρ_ ((_root_.SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf S)).obj F)) ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction S).counit).app F

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- The isomorphism `F ⊗ O ≅ F` is natural in the sheaf of modules `F`. -/
theorem sheafTensorUnitIsoFreeSections_naturality
    {F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf S)} (f : F ⟶ G) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor S).flip.obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S))).map f ≫
        (sheafTensorUnitIsoFreeSections S G).hom =
      (sheafTensorUnitIsoFreeSections S F).hom ≫ f := by
  refine ((DCAG.SheafOfModules.Tensor.sheafification S).map_comp_assoc
    ((_root_.SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf S)).map f ▷
      𝟙_ (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf S).obj))
    (ρ_ ((_root_.SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf S)).obj G)).hom
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction S).counit.app G)).symm.trans ?_
  rw [MonoidalCategory.rightUnitor_naturality, Functor.map_comp_assoc]
  exact (congrArg _
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction S).counit_naturality f)).trans
      (Category.assoc _ _ _).symm

/-- The natural isomorphism `- ⊗ O ≅ 𝟭`, for sections in an arbitrary universe. -/
def sheafTensorUnitNatIsoFreeSections :
    (DCAG.SheafOfModules.Tensor.sheafTensor S).flip.obj
        (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S)) ≅
      𝟭 (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf S)) :=
  NatIso.ofComponents (sheafTensorUnitIsoFreeSections S)
    (sheafTensorUnitIsoFreeSections_naturality S)

variable [HasSheafify J AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} S).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} S).obj M).Additive]
  [∀ (K L : CochainComplex (_root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf S)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor S)
      (ComplexShape.up ℤ)]

open CochainComplex.KFlatBifunctor in
/-- The complex `p ↦ K^p ⊗ O` is `K`, for sections in an arbitrary universe. -/
def rowComplexUnitIsoFreeSections
    (K : CochainComplex (_root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf S)) ℤ) :
    rowComplex (DCAG.SheafOfModules.Tensor.sheafTensor S) K
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S)) ≅ K :=
  (NatIso.mapHomologicalComplex (sheafTensorUnitNatIsoFreeSections S)
      (ComplexShape.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app K

omit [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
open CochainComplex.KFlatBifunctor in
/-- The complex `O[0]` is K-flat. -/
theorem isKFlat_single_unit :
    IsKFlat S ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S))) :=
  kFlat_single_of_exact (DCAG.SheafOfModules.Tensor.sheafTensor S) _ 0
    (fun G hG n =>
      HomologicalComplex.ExactAt.of_iso (hG n) (rowComplexUnitIsoFreeSections S G).symm)

/-- The isomorphism `K ⊗ O[0] ≅ K` for a complex `K`, for sections in an arbitrary universe. -/
def tensorComplexUnitIsoFreeSections
    (K : CochainComplex (_root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf S)) ℤ) :
    ((DCAG.SheafOfModules.Tensor.tensorComplex S).obj K).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S))) ≅ K :=
  CochainComplex.KFlatBifunctor.totalSingleIso (DCAG.SheafOfModules.Tensor.sheafTensor S) K
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf S)) ≪≫
    rowComplexUnitIsoFreeSections S K

end FreeSections

end DCAG.SheafOfModules

end
