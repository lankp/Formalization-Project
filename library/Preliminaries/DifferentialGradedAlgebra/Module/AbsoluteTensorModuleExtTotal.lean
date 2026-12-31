/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleALinear
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse

/-!
# The tensor product with a module in degree zero as a change of rings

Let `f : R → A` be a homomorphism of commutative rings, `N` a right differential graded module over
`A` placed in degree zero, and `L` a right differential graded module over a differential graded
`R`-algebra. The complex of `A`-modules underlying `L ⊗_R N` is isomorphic to the total tensor
product over `A` of the complex `A ⊗_R L^•` with `N^•`.

In degree `n` the isomorphism is the sum of the maps `(A ⊗_R L^p) ⊗_A N^q ≅ L^p ⊗_R N^q` over
`p + q = n`. The differentials agree, as both have the sign `(-1)^p` on the second term.

## Main definitions

* `DifferentialGraded.absExtTotalIso`: the isomorphism of complexes of `A`-modules
* `DifferentialGraded.absExtTensorRightIso`: the same with the functors
  `CochainComplex.extendScalarsLarge f` and `CochainComplex.tensorRightLarge`

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [Stacks Project, Tag 06Y0](https://stacks.math.columbia.edu/tag/06Y0)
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

/-- The map `(A ⊗_R L^p) ⊗_A N^q ⟶ (L ⊗_R N)^{p+q}` in the category of `A`-modules. -/
def absExtSummand (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q n : ℤ) (_ : p + q = n),
      MonoidalCategoryStruct.tensorObj
          (((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).X p)
          ((degreeZeroComplex N).X q) ⟶
        (degreeZeroComplex (absoluteTensorModule L N)).X n := by
  letI := f.toAlgebra
  intro N A₁ L p q n h
  exact ModuleCat.ofHom (absModSummandToGrading L N p q n h)

/-- The differential of the extended complex is the base change of the differential. -/
theorem extendScalarsLarge_d (f : R →+* A) :
    letI := f.toAlgebra
    ∀ {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p : ℤ),
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).d p (p + 1) =
        ModuleCat.ofHom (LinearMap.baseChange A (L.gradedDifferential p)) := by
  let := f.toAlgebra
  intro A₁ L p
  simp only [CochainComplex.extendScalarsLarge, Functor.mapHomologicalComplex_obj_d,
    DifferentialGradedModule.toCochainComplex_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The differential `A ⊗_R L^p ⟶ A ⊗_R L^{p+1}` as a morphism between terms of the extended
complex. -/
def extendScalarsLargeDiff (f : R →+* A) :
    letI := f.toAlgebra
    ∀ {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p : ℤ),
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).X p ⟶
        ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).X (p + 1) := by
  letI := f.toAlgebra
  intro A₁ L p
  exact (ModuleCat.ofHom (LinearMap.baseChange A (L.gradedDifferential p)) :
    ModuleCat.of A (A ⊗[R] L.grading p) ⟶ ModuleCat.of A (A ⊗[R] L.grading (p + 1)))

/-- The differential of the extended complex is `A ⊗_R d_L`. -/
theorem extendScalarsLarge_d_self (f : R →+* A) :
    letI := f.toAlgebra
    ∀ {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p : ℤ),
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).d p (p + 1) =
        extendScalarsLargeDiff f L p := by
  let := f.toAlgebra
  intro A₁ L p
  exact extendScalarsLarge_d f L p

/-- The first partial differential of the tensor product is `(A ⊗_R d_L) ⊗_A N^q`. -/
theorem curriedTensor_extendScalarsLarge_d (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q : ℤ),
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} A)).map
            (((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).d
              p (p + 1))).app ((degreeZeroComplex N).X q) =
        ModuleCat.ofHom (LinearMap.rTensor (N.grading q)
          (LinearMap.baseChange A (L.gradedDifferential p))) := by
  let := f.toAlgebra
  intro N A₁ L p q
  exact congrArg (fun g ↦ ModuleCat.ofHom (LinearMap.rTensor (N.grading q) g.hom))
    (extendScalarsLarge_d_self f L p)

/-- The second partial differential of the tensor product is `(A ⊗_R L^p) ⊗_A d_N`, up to sign. -/
theorem curriedTensor_degreeZeroComplex_d (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q : ℤ),
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} A)).obj
            (((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex).X p)).map
          ((degreeZeroComplex N).d q (q + 1)) =
        ModuleCat.ofHom (LinearMap.lTensor (A ⊗[R] L.grading p)
          (degreeZeroDifferential (A := A) N q)) := by
  let := f.toAlgebra
  intro N A₁ L p q
  exact congrArg (fun g : (degreeZeroComplex N).X q ⟶ (degreeZeroComplex N).X (q + 1) ↦
    ModuleCat.ofHom (LinearMap.lTensor (R := A) (A ⊗[R] L.grading p) g.hom))
    (degreeZeroComplex_d_self ..)

/-- On `(A ⊗_R L^p) ⊗_A N^q` the map to `L ⊗_R N` commutes with the differentials. -/
theorem absExtSummand_d (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q n : ℤ) (h : p + q = n),
      absExtSummand f N L p q n h ≫ degreeZeroComplexDiff (absoluteTensorModule L N) n =
        ModuleCat.ofHom (LinearMap.rTensor (N.grading q)
              (LinearMap.baseChange A (L.gradedDifferential p))) ≫
            absExtSummand f N L (p + 1) q (n + 1) (by lia) +
          (p.negOnePow : ℤ) • (ModuleCat.ofHom (LinearMap.lTensor (A ⊗[R] L.grading p)
              (degreeZeroDifferential (A := A) N q)) ≫
            absExtSummand f N L p (q + 1) (n + 1) (by lia)) := by
  let := f.toAlgebra
  intro N A₁ L p q n h
  exact ModuleCat.hom_ext (absModSummandToGrading_differential_linear L N p q n h)

/-- The map from the total tensor product to `L ⊗_R N` in degree `n`. -/
def absExtForward (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ),
      (HomologicalComplex.tensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N)).X n ⟶
        (degreeZeroComplex (absoluteTensorModule L N)).X n := by
  letI := f.toAlgebra
  intro N A₁ L n
  exact HomologicalComplex.mapBifunctorDesc (fun p q h ↦ absExtSummand f N L p q n h)

/-- The map `absExtForward` on the summand `(A ⊗_R L^p) ⊗_A N^q`. -/
theorem absExtForward_ι (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q n : ℤ) (h : p + q = n)
      (w : (A ⊗[R] L.grading p) ⊗[A] N.grading q),
      absExtForward f N L n
          (HomologicalComplex.ιTensorObj
            ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
            (degreeZeroComplex N) p q n h w) =
        absModSummandToGrading L N p q n h w := by
  let := f.toAlgebra
  intro N A₁ L p q n h w
  have h' := HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := (CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
    (K₂ := degreeZeroComplex N)
    (F := MonoidalCategory.curriedTensor (ModuleCat.{u} A)) (c := ComplexShape.up ℤ)
    (fun p q h ↦ absExtSummand f N L p q n h) p q h
  exact congrArg (fun g ↦ g w) h'

/-- The map from the bigraded pieces of total degree `n` into the change-of-rings tensor complex:
on each summand it is the inverse of the base-change comparison followed by the inclusion. -/
def absExtBackwardLinear (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ),
      absModComponents L N n →ₗ[A]
        (HomologicalComplex.tensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N)).X n := by
  letI := f.toAlgebra
  intro N A₁ L n
  exact DirectSum.toModule A _ _ (fun pq ↦
    (HomologicalComplex.ιTensorObj
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
      (degreeZeroComplex N) pq.val.1 pq.val.2 n pq.property).hom ∘ₗ
      (absModSummandBaseChange L N pq.val.1 pq.val.2).symm.toLinearMap)

/-- On `L^p ⊗_R N^q` the map `absExtBackwardLinear` is the inverse of the base change followed by
the inclusion of the summand. -/
theorem absExtBackwardLinear_lof (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ) (pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n})
      (z : L.grading pq.val.1 ⊗[R] N.grading pq.val.2),
      absExtBackwardLinear f N L n (absModSummandLof L N n pq z) =
        HomologicalComplex.ιTensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N) pq.val.1 pq.val.2 n pq.property
          ((absModSummandBaseChange L N pq.val.1 pq.val.2).symm z) := by
  let := f.toAlgebra
  intro N A₁ L n pq z
  change DirectSum.toModule A _ _ _ (absModSummandLof L N n pq z) = _
  exact DirectSum.toModule_lof ..

/-- The map from `L ⊗_R N` to the total tensor product in degree `n`. -/
def absExtBackward (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ),
      (degreeZeroComplex (absoluteTensorModule L N)).X n ⟶
        (HomologicalComplex.tensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N)).X n := by
  letI := f.toAlgebra
  intro N A₁ L n
  exact ModuleCat.ofHom
    (absExtBackwardLinear f N L n ∘ₗ (absModComponentAEquiv L N n).symm.toLinearMap)

/-- The backward map undoes the forward summand map. -/
theorem absExtBackward_summand (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q n : ℤ) (h : p + q = n) (w : (A ⊗[R] L.grading p) ⊗[A] N.grading q),
      absExtBackward f N L n (absModSummandToGrading L N p q n h w) =
        HomologicalComplex.ιTensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N) p q n h w := by
  let := f.toAlgebra
  intro N A₁ L p q n h w
  have hsymm : (absModComponentAEquiv L N n).symm
      (absModSummandToGrading L N p q n h w) =
      absModSummandLof L N n ⟨(p, q), h⟩ (absModSummandBaseChange L N p q w) := by
    apply (absModComponentAEquiv L N n).injective
    exact LinearEquiv.apply_symm_apply ..
  change absExtBackwardLinear f N L n ((absModComponentAEquiv L N n).symm _) = _
  rw [hsymm, absExtBackwardLinear_lof, LinearEquiv.symm_apply_apply]

/-- The composite of `absExtBackwardLinear` with `absExtForward` is the decomposition of
`(L ⊗_R N)^n`. -/
theorem absExtForward_comp_backwardLinear (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ),
      (absExtForward f N L n).hom ∘ₗ absExtBackwardLinear f N L n =
        (absModComponentAEquiv L N n).toLinearMap := by
  let := f.toAlgebra
  intro N A₁ L n
  refine DirectSum.linearMap_ext A fun pq ↦ LinearMap.ext fun z ↦ ?_
  change (absExtForward f N L n).hom (absExtBackwardLinear f N L n
    (absModSummandLof L N n pq z)) = absModComponentAEquiv L N n (absModSummandLof L N n pq z)
  rw [absExtBackwardLinear_lof f N L n pq z]
  refine (absExtForward_ι f N L pq.val.1 pq.val.2 n pq.property
    ((absModSummandBaseChange L N pq.val.1 pq.val.2).symm z)).trans ?_
  rw [absModSummandToGrading]
  exact congrArg (fun w ↦ absModComponentAEquiv L N n (absModSummandLof L N n pq w))
    (LinearEquiv.apply_symm_apply ..)

/-- The backward comparison followed by the forward comparison is the identity. -/
theorem absExtBackward_forward (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ), absExtBackward f N L n ≫ absExtForward f N L n = 𝟙 _ := by
  let := f.toAlgebra
  intro N A₁ L n
  apply ModuleCat.hom_ext
  change (absExtForward f N L n).hom ∘ₗ
      (absExtBackwardLinear f N L n ∘ₗ (absModComponentAEquiv L N n).symm.toLinearMap) =
    LinearMap.id
  rw [← LinearMap.comp_assoc, absExtForward_comp_backwardLinear]
  exact LinearMap.ext fun z ↦ (absModComponentAEquiv L N n).apply_symm_apply z

/-- The forward comparison followed by the backward comparison is the identity. -/
theorem absExtForward_backward (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n : ℤ), absExtForward f N L n ≫ absExtBackward f N L n = 𝟙 _ := by
  let := f.toAlgebra
  intro N A₁ L n
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦
    ModuleCat.hom_ext (LinearMap.ext fun w ↦ ?_)
  change absExtBackward f N L n (absExtForward f N L n
    (HomologicalComplex.ιTensorObj
      ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
      (degreeZeroComplex N) p q n h w)) = _
  rw [absExtForward_ι f N L p q n h w]
  exact absExtBackward_summand f N L p q n h w

/-- The inclusion of a summand followed by `absExtForward`, as an equality of morphisms. -/
theorem absExtForward_ι_comp (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (p q n : ℤ) (h : p + q = n),
      HomologicalComplex.ιTensorObj
            ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
            (degreeZeroComplex N) p q n h ≫ absExtForward f N L n =
        absExtSummand f N L p q n h := by
  let := f.toAlgebra
  intro N A₁ L p q n h
  exact ModuleCat.hom_ext (LinearMap.ext fun w ↦ absExtForward_ι f N L p q n h w)

/-- The maps `absExtForward` commute with the differentials. -/
theorem absExtForward_comm (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁)
      (n m : ℤ) (_ : n + 1 = m),
      absExtForward f N L n ≫ (degreeZeroComplex (absoluteTensorModule L N)).d n m =
        (HomologicalComplex.tensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N)).d n m ≫ absExtForward f N L m := by
  let := f.toAlgebra
  intro N A₁ L n m hnm
  subst m
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  change p + q = n at hpq
  have h₁ : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have h₂ : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  have ha : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p + 1, q) = n + 1 := by
    change p + 1 + q = n + 1
    lia
  have hb : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q + 1) = n + 1 := by
    change p + (q + 1) = n + 1
    lia
  rw [HomologicalComplex.mapBifunctor.d_eq]
  simp only [Preadditive.add_comp, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ h₁ q (n + 1) ha,
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ p h₂ (n + 1) hb]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [absExtForward_ι_comp, absExtForward_ι_comp]
  conv_lhs => rw [← Category.assoc, absExtForward_ι_comp]
  rw [degreeZeroComplex_d_self, curriedTensor_extendScalarsLarge_d f N L p q,
    curriedTensor_degreeZeroComplex_d f N L p q]
  rw [show (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1 from rfl,
    show (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) =
      Int.negOnePow p from rfl, one_smul, Units.smul_def]
  exact absExtSummand_d f N L p q n hpq

/-- The total tensor product of `A ⊗_R L^•` with `N^•` over `A` is isomorphic to the complex of
`A`-modules underlying `L ⊗_R N`. -/
def absExtTotalIso (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁),
      HomologicalComplex.tensorObj
          ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj L.toCochainComplex)
          (degreeZeroComplex N) ≅
        degreeZeroComplex (absoluteTensorModule L N) := by
  letI := f.toAlgebra
  intro N A₁ L
  exact HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ⟨absExtForward f N L n, absExtBackward f N L n,
      absExtForward_backward f N L n, absExtBackward_forward f N L n⟩)
    (fun n m h ↦ absExtForward_comm f N L n m h)

/-- The isomorphism `absExtTotalIso` with its source written as the value of a composite of functors
at `L^•`. -/
def absExtTensorRightIso (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A))
      {A₁ : DifferentialGradedAlgebra.{u, u} R} (L : DifferentialGradedModule.{u, u, u} A₁),
      (CochainComplex.extendScalarsLarge.{u, u, u} f ⋙
            CochainComplex.tensorRightLarge.{u, u} (degreeZeroComplex N)).obj
          L.toCochainComplex ≅
        degreeZeroComplex (absoluteTensorModule L N) := by
  letI := f.toAlgebra
  intro N A₁ L
  exact absExtTotalIso f N L

end DifferentialGraded

end
