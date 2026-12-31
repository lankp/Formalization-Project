/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.Braiding
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout

/-!
# Characterizing lemmas for the internal Homs

Lemmas on the definitions of
`AlgebraicSpace/DerivedCategoriesOfSpaces/InternalHom/Defs.lean`: the values of
`- ⊗^L E` and `𝐑𝓗om(E, -)` on `D_qc(X)`, and of the adjunction of the tensor product and the sheaf
Hom.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The object of `D(𝒪_X)` underlying `F ⊗^L E` in `D_qc(X)` is `F ⊗^L E`. -/
@[simp] theorem tensorQcRight_obj_obj {X : AlgebraicSpaces B S hS}
    (E F : (Dqc X).FullSubcategory) : ((tensorQcRight E).obj F).obj = tensorObj F.obj E.obj :=
  rfl

/-- The morphism of `D(𝒪_X)` underlying `φ ⊗^L E` in `D_qc(X)` is `φ ⊗^L E`. -/
@[simp] theorem tensorQcRight_map_hom {X : AlgebraicSpaces B S hS} (E : (Dqc X).FullSubcategory)
    {F F' : (Dqc X).FullSubcategory} (φ : F ⟶ F') :
    ((tensorQcRight E).map φ).hom = ((tensor X).map φ.hom).app E.obj :=
  rfl

/-- The object of `D(𝒪_X)` underlying `E ⊗^L F` in `D_qc(X)` is `E ⊗^L F`. -/
@[simp] theorem tensorQc_obj_obj {X : AlgebraicSpaces B S hS}
    (E F : (Dqc X).FullSubcategory) : ((tensorQc E).obj F).obj = tensorObj E.obj F.obj :=
  rfl

/-- The morphism of `D(𝒪_X)` underlying `E ⊗^L φ` in `D_qc(X)` is `E ⊗^L φ`. -/
@[simp] theorem tensorQc_map_hom {X : AlgebraicSpaces B S hS} (E : (Dqc X).FullSubcategory)
    {F F' : (Dqc X).FullSubcategory} (φ : F ⟶ F') :
    ((tensorQc E).map φ).hom = ((tensor X).obj E.obj).map φ.hom :=
  rfl

/-- The adjunction `- ⊗^L P ⊣ R𝓗om(P, -)` is AxiomMath's. -/
theorem tensorSheafHomAdj_eq {X : AlgebraicSpaces B S hS} (P : D B S hS X) :
    tensorSheafHomAdj P = smallEtaleDerivedTensorSheafHomAdjunction B S hS X P :=
  rfl

/-- The symmetry of `⊗^L` is AxiomMath's `DerivedTensorProduct.braiding`. -/
theorem tensorBraiding_hom_app_app (X : AlgebraicSpaces B S hS) (E F : D B S hS X) :
    ((tensorBraiding X).hom.app E).app F =
      ((smallEtaleDerivedTensorProduct B S hS X).braiding E F).hom :=
  rfl

/-- The symmetry of `⊗^L` is its own inverse. -/
theorem tensorBraiding_inv_app_app (X : AlgebraicSpaces B S hS) (K A : D B S hS X) :
    ((tensorBraiding X).inv.app K).app A =
      ((smallEtaleDerivedTensorProduct B S hS X).braiding A K).hom := by
  let R := (smallEtaleRingedSite B S hS X.1 X.2).O
  have h := @SymmetricCategory.braiding_swap_eq_inv_braiding _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal R)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric R) K A
  exact (Category.assoc _ _ _).trans (congrArg (fun t ↦
    (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app A).app K).inv ≫ t ≫
      (((smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso.app K).app A).hom) h.symm)

/-- The components of the symmetry on `D_qc(X)` are those of the symmetry on `D(X)`. -/
theorem braidQc_hom_app_hom {X : AlgebraicSpaces B S hS} (M P : (Dqc X).FullSubcategory) :
    ((braidQc M).hom.app P).hom = ((tensorBraiding X).hom.app M.obj).app P.obj :=
  rfl

/-- `𝐑𝓗om(E, F) = Q(R𝓗om(E, F))`. -/
theorem qcHom_obj {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E F : (Dqc X).FullSubcategory) :
    (qcHom adj E).obj F = Q.obj (sheafHomObj E.obj F.obj) :=
  rfl

/-- `𝐑𝓗om(E, φ) = Q(R𝓗om(E, φ))`. -/
theorem qcHom_map {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory) {F F' : (Dqc X).FullSubcategory}
    (φ : F ⟶ F') : (qcHom adj E).map φ = Q.map (((sheafHom X).obj (op E.obj)).map φ.hom) :=
  rfl

end DCAG.AlgebraicSpace
