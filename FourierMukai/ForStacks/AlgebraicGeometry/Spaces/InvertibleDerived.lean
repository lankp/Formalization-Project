/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedDuality.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.CategoryTheory.Monoidal.InvertibleTransport
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.EssentiallySmallDerivedDualAdjunction
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.InvertibleObjectsTFAE

/-!
# Invertible objects of `D(𝒪_X)` and the model of the small étale site

The small étale site of an algebraic space `X` has a model whose objects, morphisms and sections
lie in one universe, and `D(𝒪_X)` is equivalent to the derived category of the model
(`AlgebraicGeometry.Space.modelDerivedEquivalence`).  The equivalence commutes with the derived
tensor products and the structure sheaves, so an object of `D(𝒪_X)` is invertible exactly when the
object of the model it corresponds to is.

## Main definitions

* `AlgebraicGeometry.Space.modelDerivedEquivalenceTensorIso`: the equivalence with the model
  commutes with `⊗^L`.
* `AlgebraicGeometry.Space.modelDerivedEquivalenceUnitIso`: it carries `𝒪_X` to the unit.

## Main results

* `AlgebraicGeometry.Space.isInvertible_iff_isInvertibleObject_model`: it preserves and reflects
  invertible objects.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (X : AlgebraicSpaces B S hS)

/-- The small étale site of an algebraic space is essentially small. -/
instance essentiallySmall_smallEtaleRingedSite :
    EssentiallySmall.{u} (smallEtaleRingedSite B S hS X.1 X.2).C :=
  inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS X.1))

/-- The equivalence of `D(𝒪_X)` with the derived category of the model of the small étale site
commutes with the derived tensor products: `Φ(K ⊗^L L) ≅ Φ K ⊗^L Φ L`. -/
def modelDerivedEquivalenceTensorIso (K L : DerivedModules B S hS X.1 X.2) :
    letI := Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal
      (smallEtaleModelRingedSite B S hS X.1 X.2).O
    (modelDerivedEquivalence B S hS X.1 X.2).functor.obj
        (((smallEtaleDerivedTensor B S hS X).obj K).obj L) ≅
      (modelDerivedEquivalence B S hS X.1 X.2).functor.obj K ⊗
        (modelDerivedEquivalence B S hS X.1 X.2).functor.obj L :=
  (RingedSite.smallModelDerivedTensorFlipIso (smallEtaleRingedSite B S hS X.1 X.2) L).app K ≪≫
    (((Stacks.SheafOfModules.DerivedTensorProduct.monoidalTensorIso _).app _).app _).symm

/-- The equivalence of `D(𝒪_X)` with the derived category of the model of the small étale site
carries the structure sheaf to the unit of the derived tensor product. -/
def modelDerivedEquivalenceUnitIso :
    letI := Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal
      (smallEtaleModelRingedSite B S hS X.1 X.2).O
    (modelDerivedEquivalence B S hS X.1 X.2).functor.obj
      (RingedSite.derivedStructureSheaf (smallEtaleRingedSite B S hS X.1 X.2)) ≅
        𝟙_ (ModelDerivedModules B S hS X.1 X.2) :=
  RingedSite.smallModelDerivedEquivalenceStructureSheafIso
      (smallEtaleRingedSite B S hS X.1 X.2) ≪≫
    (Stacks.SheafOfModules.DerivedMonoidalGeneral.canonicalUnitIso
      (smallEtaleModelRingedSite B S hS X.1 X.2).O).symm

/-- An object of `D(𝒪_X)` is invertible for the derived tensor product if and only if the
corresponding object of the derived category of the model of the small étale site is. -/
theorem isInvertible_iff_isInvertibleObject_model (E : DerivedModules B S hS X.1 X.2) :
    letI := (smallEtaleDerivedTensorProduct B S hS X).monoidal
    IsInvertible E ↔ RingedSite.InvertibleDerived.IsInvertibleObject
      (smallEtaleModelRingedSite B S hS X.1 X.2)
      ((modelDerivedEquivalence B S hS X.1 X.2).functor.obj E) :=
  letI := (smallEtaleDerivedTensorProduct B S hS X).monoidal
  letI := Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal
    (smallEtaleModelRingedSite B S hS X.1 X.2).O
  letI := Stacks.SheafOfModules.DerivedMonoidal.derivedSymmetric
    (smallEtaleModelRingedSite B S hS X.1 X.2).O
  letI : SymmetricCategory (DerivedModules B S hS X.1 X.2) :=
    @reseatSymmetric _ _ (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
      (smallEtaleRingedSite B S hS X.1 X.2).O) _ _
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
        (smallEtaleRingedSite B S hS X.1 X.2).O)
      (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso
      (Stacks.SheafOfModules.DerivedMonoidalGeneral.canonicalUnitIso
        (smallEtaleRingedSite B S hS X.1 X.2).O)
  ⟨isInvertible_of_tensorComparison_of_braided (modelDerivedEquivalence B S hS X.1 X.2).functor
      (modelDerivedEquivalenceTensorIso X) (modelDerivedEquivalenceUnitIso X),
    isInvertible_of_isInvertible_obj_of_tensorComparison
      (modelDerivedEquivalence B S hS X.1 X.2).functor
      (modelDerivedEquivalenceTensorIso X) (modelDerivedEquivalenceUnitIso X)⟩

end AlgebraicGeometry.Space
