/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedTensorExact.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts

/-!
# Tensoring on the right in `D_QCoh(𝒪_X)` is exact and commutes with direct sums

Let `X` be a scheme and `M` an object of `D_QCoh(𝒪_X)`. The functor `K ↦ K ⊗ᴸ_{𝒪_X} M` of
`D_QCoh(𝒪_X)` commutes with the shift, sends distinguished triangles to distinguished triangles,
and commutes with direct sums indexed by the universe of `X`.

## Main results

* `DCAG.Duality.instCommShiftQuasiCoherentDerivedTensorFlipObj`,
  `DCAG.Duality.isTriangulated_quasiCoherentDerivedTensorFlipObj`,
  `DCAG.Duality.preservesColimitsOfShape_quasiCoherentDerivedTensorFlipObj`: the three facts.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DCAG.Duality

variable (X : Scheme.{u}) (M : quasiCoherentDerivedCategory X)

/-- Tensoring with `M` on the right, followed by the inclusion `D_QCoh(𝒪_X) ⥤ D(𝒪_X)`, is the
inclusion followed by tensoring with `M` on the right in `D(𝒪_X)`; the components are
identities. -/
def quasiCoherentDerivedTensorFlipObjCompιIso :
    (quasiCoherentDerivedTensor X).flip.obj M ⋙
        (DerivedCategoryB.derivedCategoryB (A := X.Modules)
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙
        (derivedTensor X).flip.obj M.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {_ _} g ↦
    (Category.comp_id _).trans ((quasiCoherentDerivedTensor_map_app_hom X g M).trans
      (Category.id_comp _).symm))

/-- `K ↦ K ⊗ᴸ M` on `D(𝒪_X)` commutes with the shift: part of the structure of the derived tensor
product ([Stacks, Tag 06YU]). -/
@[instance_reducible]
def commShiftDerivedTensorFlipObj (L : DerivedCategory X.Modules) :
    ((derivedTensor X).flip.obj L).CommShift ℤ :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).commShiftLeft L

/-- `K ↦ K ⊗ᴸ M` on `D(𝒪_X)` is exact: part of the structure of the derived tensor product ([Stacks,
Tag 06YU]). -/
theorem isTriangulated_derivedTensorFlipObj (L : DerivedCategory X.Modules) :
    letI := commShiftDerivedTensorFlipObj X L
    ((derivedTensor X).flip.obj L).IsTriangulated :=
  (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).exact_left L

/-- Tensoring on the right in `D_QCoh(𝒪_X)` commutes with the shift. -/
instance instCommShiftQuasiCoherentDerivedTensorFlipObj :
    ((quasiCoherentDerivedTensor X).flip.obj M).CommShift ℤ :=
  letI := commShiftDerivedTensorFlipObj X M.obj
  Functor.CommShift.ofComp (quasiCoherentDerivedTensorFlipObjCompιIso X M) ℤ

/-- Tensoring on the right in `D_QCoh(𝒪_X)` is an exact functor. -/
instance isTriangulated_quasiCoherentDerivedTensorFlipObj :
    ((quasiCoherentDerivedTensor X).flip.obj M).IsTriangulated := by
  let := commShiftDerivedTensorFlipObj X M.obj
  have : NatTrans.CommShift (quasiCoherentDerivedTensorFlipObjCompιIso X M).hom ℤ :=
    Functor.CommShift.ofComp_compatibility _ _
  have := isTriangulated_derivedTensorFlipObj X M.obj
  rw [Functor.isTriangulated_iff_comp_right (quasiCoherentDerivedTensorFlipObjCompιIso X M)]
  infer_instance

/-- `K ↦ K ⊗ᴸ L` on `D(𝒪_X)` commutes with direct sums indexed by the universe of `X`: the monoidal
structure on `D(𝒪_X)` is symmetric ([Stacks, Tag 0FPT]), and `L ⊗ᴸ -` commutes with direct sums. -/
theorem preservesColimitsOfShape_derivedTensorFlipObj (L : DerivedCategory X.Modules)
    (J : Type u) : PreservesColimitsOfShape (Discrete J) ((derivedTensor X).flip.obj L) := by
  let := Scheme.Modules.derivedMonoidal X
  let := Scheme.Modules.derivedSymmetric X
  have : PreservesColimitsOfShape (Discrete J) (tensorLeft L) :=
    DCAG.SheafOfModules.DerivedMonoidal.preservesColimitsOfShape_derivedTensorLeft X.sheaf L J
  have : PreservesColimitsOfShape (Discrete J) (tensorRight L) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight L)
  have e : curriedTensor (DerivedCategory X.Modules) ≅ derivedTensor X :=
    DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso X.sheaf
  have e' : tensorRight L ≅ (derivedTensor X).flip.obj L := ((flipFunctor _ _ _).mapIso e).app L
  exact preservesColimitsOfShape_of_natIso e'

/-- Tensoring on the right in `D_QCoh(𝒪_X)` commutes with direct sums indexed by the universe of
`X`. -/
instance preservesColimitsOfShape_quasiCoherentDerivedTensorFlipObj (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((quasiCoherentDerivedTensor X).flip.obj M) := by
  have := DerivedPushforward.derivedQuasicoherent_isClosedUnderCoproducts X J
  have := preservesColimitsOfShape_derivedTensorFlipObj X M.obj J
  have : PreservesColimitsOfShape (Discrete J) ((quasiCoherentDerivedTensor X).flip.obj M ⋙
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι) :=
    preservesColimitsOfShape_of_natIso (quasiCoherentDerivedTensorFlipObjCompιIso X M).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι

/-! ### The same, for `tensorRight M` of the monoidal category `D_QCoh(𝒪_X)` -/

/-- `tensorRight M` in the monoidal category `D_QCoh(𝒪_X)` commutes with the shift. -/
instance instCommShiftTensorRightQuasiCoherentDerivedMonoidal :
    (@MonoidalCategory.tensorRight _ _ (quasiCoherentDerivedMonoidal X) M).CommShift ℤ :=
  instCommShiftQuasiCoherentDerivedTensorFlipObj X M

/-- `tensorRight M` in the monoidal category `D_QCoh(𝒪_X)` is exact. -/
instance isTriangulated_tensorRight_quasiCoherentDerivedMonoidal :
    (@MonoidalCategory.tensorRight _ _ (quasiCoherentDerivedMonoidal X) M).IsTriangulated :=
  isTriangulated_quasiCoherentDerivedTensorFlipObj X M

/-- `tensorRight M` in the monoidal category `D_QCoh(𝒪_X)` commutes with direct sums indexed by the
universe of `X`. -/
instance preservesColimitsOfShape_tensorRight_quasiCoherentDerivedMonoidal (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (@MonoidalCategory.tensorRight _ _ (quasiCoherentDerivedMonoidal X) M) :=
  preservesColimitsOfShape_quasiCoherentDerivedTensorFlipObj X M J

end DCAG.Duality
