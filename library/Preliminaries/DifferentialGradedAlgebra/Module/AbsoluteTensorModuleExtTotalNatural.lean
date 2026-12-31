/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotalNatural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleExtTotal
public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleLeftFunctor

/-!
# Naturality of the comparison with the change-of-rings tensor complex

The isomorphism between the complex `(A ⊗_R L) ⊗_A N` and the complex of `A`-modules of `L ⊗_R N` is
natural in the differential graded module `L`.

## Main definitions

* `DifferentialGraded.absExtTensorRightNatIso`: the natural isomorphism

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

universe u

namespace DifferentialGraded

open DifferentialGradedAlgebra DifferentialGradedModule

attribute [local instance] DifferentialGradedModule.degreeZeroOppositeModule
  DifferentialGradedModule.degreeZeroOppositeModule_isScalarTower
  DifferentialGradedModule.degreeZeroComponentModule
  DifferentialGradedModule.degreeZeroComponent_smulCommClass
  DifferentialGradedModule.degreeZeroComponent_isScalarTower
  DifferentialGradedModule.absModRightModule DifferentialGradedModule.absModRightScalarTower
  DifferentialGradedModule.absModDecomposition
  DifferentialGradedModule.absModOppositeModule DifferentialGradedModule.absModGradingModule
  DifferentialGradedModule.absModSummandModule
  DifferentialGradedModule.absModSummand_isScalarTower

attribute [local instance 10000] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The base change of a homomorphism of differential graded modules in degree `p`. -/
def extendScalarsLargeMap (f : R →+* A) :
    letI := f.toAlgebra
    ∀ {A₁ : DifferentialGradedAlgebra.{u, u} R} {L L' : DifferentialGradedModule.{u, u, u} A₁}
      (_φ : L ⟶ L') (p : ℤ),
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).X p ⟶
        ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L'.toCochainComplex).X p := by
  letI := f.toAlgebra
  intro A₁ L L' φ p
  exact (ModuleCat.ofHom (LinearMap.baseChange A (φ.gradedMap p)) :
    ModuleCat.of A (A ⊗[R] L.grading p) ⟶ ModuleCat.of A (A ⊗[R] L'.grading p))

/-- The map of tensor products given by a base change is `LinearMap.rTensor` of the base change. -/
theorem curriedTensor_extendScalarsLarge_map (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} {L L' : DifferentialGradedModule.{u, u, u} A₁}
      (φ : L ⟶ L') (p q : ℤ),
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} A)).map
            (((CochainComplex.extendScalarsLarge.{u, u, u} f).map φ.toCochainMap).f p)).app
          ((degreeZeroComplex N).X q) =
        ModuleCat.ofHom (LinearMap.rTensor (N.grading q)
          (LinearMap.baseChange A (φ.gradedMap p))) := by
  let := f.toAlgebra
  intro N A₁ L L' φ p q
  rfl

/-- The map `(A ⊗_R L^p) ⊗_A N^q → (L ⊗_R N)^n` is natural in `L`, on elements. -/
theorem absModSummandToGrading_naturality (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} {L L' : DifferentialGradedModule.{u, u, u} A₁}
      (φ : L ⟶ L') (p q n : ℤ) (h : p + q = n) (a : A) (x : L.grading p) (y : N.grading q),
      ((absModSummandToGrading L' N p q n h
            (LinearMap.baseChange A (φ.gradedMap p) (a ⊗ₜ[R] x) ⊗ₜ[A] y) :
          (absoluteTensorModule L' N).grading n) : L'.M ⊗[R] N.M) =
        ((absModLeftMap φ N).gradedMap n
            (absModSummandToGrading L N p q n h ((a ⊗ₜ[R] x) ⊗ₜ[A] y)) :
          L'.M ⊗[R] N.M) := by
  let := f.toAlgebra
  intro N A₁ L L' φ p q n h a x y
  rw [LinearMap.baseChange_tmul,
    absModSummandToGrading_tmul L' N p q n h a (φ.gradedMap p x) y]
  change _ = (absModLeftMap φ N).toFun
    ((absModSummandToGrading L N p q n h ((a ⊗ₜ[R] x) ⊗ₜ[A] y) :
      (absoluteTensorModule L N).grading n) : L.M ⊗[R] N.M)
  rw [absModSummandToGrading_tmul L N p q n h a x y]
  exact (absModLeftMap_tmul ..).symm

/-- The map `(A ⊗_R L^p) ⊗_A N^q → (L ⊗_R N)^n` is natural in `L`. -/
theorem absExtSummand_naturality (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} {L L' : DifferentialGradedModule.{u, u, u} A₁}
      (φ : L ⟶ L') (p q n : ℤ) (h : p + q = n),
      ModuleCat.ofHom (LinearMap.rTensor (N.grading q)
            (LinearMap.baseChange A (φ.gradedMap p))) ≫ absExtSummand f N L' p q n h =
        absExtSummand f N L p q n h ≫ (degreeZeroComplexMap (absModLeftMap φ N)).f n := by
  let := f.toAlgebra
  intro N A₁ L L' φ p q n h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul w y =>
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | tmul a x =>
      apply Subtype.ext
      exact absModSummandToGrading_naturality f N φ p q n h a x y

/-- The map of complexes from `(A ⊗_R L) ⊗_A N` to `L ⊗_R N` is natural in `L`. -/
theorem absExtForward_naturality (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} {L L' : DifferentialGradedModule.{u, u, u} A₁}
      (φ : L ⟶ L') (n : ℤ),
      (HomologicalComplex.mapBifunctorMap
            ((CochainComplex.extendScalarsLarge.{u, u, u} f).map φ.toCochainMap)
            (𝟙 (degreeZeroComplex N)) (MonoidalCategory.curriedTensor (ModuleCat.{u} A))
            (ComplexShape.up ℤ)).f n ≫ absExtForward f N L' n =
        absExtForward f N L n ≫ (degreeZeroComplexMap (absModLeftMap φ N)).f n := by
  let := f.toAlgebra
  intro N A₁ L L' φ n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc _ _ _ _ p q n hpq, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, Category.id_comp, absExtForward_ι_comp,
    curriedTensor_extendScalarsLarge_map f N φ p q, ← Category.assoc,
    absExtForward_ι_comp]
  exact absExtSummand_naturality f N φ p q n hpq

/-- The isomorphism between the complex `(A ⊗_R L) ⊗_A N` and the complex of `A`-modules of
`L ⊗_R N`, natural in `L`. -/
def absExtTensorRightNatIso (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      (A₁ : DifferentialGradedAlgebra.{u, u} R),
      DifferentialGradedModule.forgetToCochainComplex.{u, u, u} A₁ ⋙
            CochainComplex.extendScalarsLarge.{u, u, u} f ⋙
            CochainComplex.tensorRightLarge.{u, u} (degreeZeroComplex N) ≅
        absoluteTensorLeftFunctor (A := A₁) N ⋙ degreeZeroComponentFunctor R A := by
  letI := f.toAlgebra
  intro N A₁
  refine NatIso.ofComponents (fun L ↦ absExtTensorRightIso f N L) ?_
  intro L L' φ
  exact HomologicalComplex.hom_ext _ _ (fun n ↦ absExtForward_naturality f N φ n)

end DifferentialGraded

end
