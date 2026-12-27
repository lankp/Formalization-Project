/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Defs

/-!
# Characterizing lemmas for the internal Homs

Lemmas on the definitions of `FourierMukai/AlgebraicSpace/InternalHom/Defs.lean`: the values of `-
⊗^L E` and `𝐑𝓗om(E, -)` on `D_qc(X)`, and of the adjunction of the tensor product and the sheaf Hom.
Other files use them, and not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace FourierMukai.AlgebraicSpace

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

end FourierMukai.AlgebraicSpace
