/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse

/-!
# The monoidal derived category in an independent module universe

For a commutative ring `A` in `Type u` and modules in `Type (max u v)`, the derived category is a
monoidal category: K-flat complexes are closed under the total tensor product, and the derived
category is a monoidal localization of them.

## Main definitions

* `CochainComplex.DerivedTensor.canonicalDerivedMonoidalStructure`: the monoidal structure.  It is
  not an instance; statements bind it.
* `CochainComplex.DerivedTensor.canonicalDerivedMonoidalTensorIso`: its tensor product is
  `CochainComplex.DerivedTensor.canonicalDerivedTensorProductGeneral`.
* `CochainComplex.DerivedTensor.canonicalDerivedMonoidalUnitIso`: its unit is the ring in degree
  zero.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory

universe u v w

namespace CochainComplex.DerivedTensor

section

variable (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ C, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [SymmetricCategory (CochainComplex C ℤ)] [HasDerivedCategory.{w} C]
  (hres : ∀ G : CochainComplex C ℤ, ∃ (P : CochainComplex C ℤ) (f : P ⟶ G),
    KFlatBifunctor.KFlat (curriedTensor C) P ∧ QuasiIso f)
  [(KFlatBifunctor.kFlatQ (curriedTensor C)).IsLocalization
    (KFlatBifunctor.kFlatQuasiIso (curriedTensor C))]
  [(KFlatBifunctor.kFlatQLeft (curriedTensor C)).IsLocalization
    (KFlatBifunctor.kFlatQuasiIsoLeft (curriedTensor C))]

/-- The tensor product of the monoidal derived category is the derived bifunctor of the tensor
product. -/
def curriedTensorIsoDerivedBifunctor :
    letI := KFlatMonoidal.derivedMonoidal C hres
    curriedTensor (DerivedCategory C) ≅ KFlatBifunctor.derivedBifunctor (curriedTensor C) :=
  letI := KFlatMonoidal.derivedMonoidal C hres
  letI := KFlatMonoidal.kFlatQRestrictionMonoidal C hres
  let Q := KFlatMonoidal.kFlatQRestriction C
  let W := KFlatBifunctor.kFlatComplexQuasiIso (curriedTensor C)
  let T := curriedTensor (KFlatBifunctor.kFlatComplexes (curriedTensor C)).FullSubcategory ⋙
    (Functor.whiskeringRight _ _ _).obj Q
  haveI : Q.IsLocalization W :=
    inferInstanceAs ((KFlatBifunctor.kFlatComplexQ (curriedTensor C)).IsLocalization W)
  letI : Localization.Lifting₂ Q Q W W T (curriedTensor (DerivedCategory C)) :=
    ⟨Functor.curriedTensorPreIsoPost Q⟩
  letI : Localization.Lifting₂ Q Q W W T (KFlatBifunctor.derivedBifunctor (curriedTensor C)) :=
    ⟨NatIso.ofComponents (fun X ↦ NatIso.ofComponents
        (fun Y ↦ KFlatBifunctor.comparisonRight (curriedTensor C) X.1 Y.1 Y.2)
        fun g ↦ KFlatBifunctor.comparisonRight_naturality_right (curriedTensor C) _ g.hom _ _)
      fun f ↦ by
        ext Y
        exact KFlatBifunctor.comparisonRight_naturality_left (curriedTensor C) f.hom _ _⟩
  Localization.lift₂NatIso Q Q W W T T _ _ (Iso.refl _)

end

attribute [local instance] HasDerivedCategory.standard

/-- The unit of the monoidal structure of
`DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory` is the ring in degree zero.
-/
def monoidalUnitIsoSingleFunctorObj
    (R : Type u) [CommRing R] :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
    𝟙_ (DerivedCategory (ModuleCat.{u} R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) := by
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  let T := canonicalSymmetricDerivedTensorProduct R
  let e := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    R).choose_spec.choose_spec.choose
  exact (T.tensorProduct.rightUnitor.app (𝟙_ _)).symm ≪≫ ((e.app (𝟙_ _)).app _).symm ≪≫ λ_ _

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct ModuleCat.liftedModuleMonoidal
  ModuleCat.liftedModuleMonoidalPreadditive
  ModuleCat.liftedModuleSymmetric ModuleCat.liftedModuleMonoidalClosed
  CochainComplex.symmetricCategory

variable (A : Type u) [CommRing A]

/-- The monoidal structure of the derived category, from the total tensor product of K-flat
complexes. -/
@[instance_reducible]
def canonicalDerivedMonoidalStructure :
    MonoidalCategory (DerivedCategory (ModuleCat.{max u v} A)) :=
  KFlatMonoidal.derivedMonoidal (ModuleCat.{max u v} A) (exists_kFlat_quasiIso.{u, v} A)

/-- The tensor product of the monoidal structure is the derived tensor product. -/
def canonicalDerivedMonoidalTensorIso :
    letI := canonicalDerivedMonoidalStructure.{u, v} A
    curriedTensor (DerivedCategory (ModuleCat.{max u v} A)) ≅
      (canonicalDerivedTensorProductGeneral.{u, v} A).tensor :=
  letI T := curriedTensor (ModuleCat.{max u v} A)
  haveI : (KFlatBifunctor.kFlatQ T).IsLocalization (KFlatBifunctor.kFlatQuasiIso T) :=
    kFlatQ_moduleTensor_isLocalization A
  haveI : (KFlatBifunctor.kFlatQLeft T).IsLocalization (KFlatBifunctor.kFlatQuasiIsoLeft T) :=
    kFlatQLeft_moduleTensor_isLocalization A
  curriedTensorIsoDerivedBifunctor (ModuleCat.{max u v} A) (exists_kFlat_quasiIso.{u, v} A)

/-- The unit of the monoidal structure is the ring in degree zero. -/
def canonicalDerivedMonoidalUnitIso :
    letI := canonicalDerivedMonoidalStructure.{u, v} A
    𝟙_ (DerivedCategory (ModuleCat.{max u v} A)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).obj
        (ModuleCat.of A (ULift.{v} A)) :=
  KFlatMonoidal.derivedUnitIso (ModuleCat.{max u v} A) (exists_kFlat_quasiIso.{u, v} A)

end CochainComplex.DerivedTensor

end
