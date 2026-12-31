/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Functor.TrifunctorComparison
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexLocalization
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensor
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorAssoc
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorKFlat

/-!
# Associativity of derived tensor products of bimodules

In the situation of `Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorAssoc`, with
`a' : B → C₂` flat, this file constructs the isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M`
in `D(A)`, natural in the objects `P` of `D(C₁)`, `Q` of `D(C₂)` and `M` of `D(C)`.  On
complexes it is the isomorphism `x ⊗ (y ⊗ m) ↦ (x ⊗ y) ⊗ m`, and it is determined by its value on
K-flat complexes.

## Main definitions

* `CochainComplex.ExtendScalars.derivedBimoduleComp`: the functor `(P, Q) ↦ P ⊗ᴸ_B Q`.
* `CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso`: the associativity isomorphism.

## Main results

* `CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_comparison`: its value on complexes.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The functor from K-flat complexes of `R`-modules to `D(R)`: AxiomMath's
`CochainComplex.KFlatBifunctor.kFlatComplexQ` for the tensor product of modules. -/
local notation "Qᶠ" R:arg => KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat R))

section Comp

variable {C₁ C₂ D E : Type u} [CommRing C₁] [CommRing C₂] [CommRing D] [CommRing E] (e : E →+* D)
  (i₁ : C₁ →+* D) (i₂ : C₂ →+* D)

/-- The functor `(P, Q) ↦ (D ⊗ᴸ_{C₁} P) ⊗ᴸ_D (D ⊗ᴸ_{C₂} Q)` from `D(C₁) × D(C₂)` to `D(E)`, the
scalars being restricted along `e : E → D`.  If `D` is the pushout of `C₁` and `C₂` over a ring `B`,
it is the derived tensor product `P ⊗ᴸ_B Q`. -/
def derivedBimoduleComp :
    DerivedCategory (ModuleCat.{u} C₁) ⥤ DerivedCategory (ModuleCat.{u} C₂) ⥤
      DerivedCategory (ModuleCat.{u} E) :=
  (totalDerivedExtensionScalars.{u, u, u} i₁).functor ⋙ derivedRestrictTensor e i₂

/-- The functor `(P, Q) ↦ (D ⊗_{C₁} P) ⊗_D (D ⊗_{C₂} Q)` on complexes, the scalars being restricted
along `e : E → D`. -/
def bimoduleComp :
    CochainComplex (ModuleCat.{u} C₁) ℤ ⥤ CochainComplex (ModuleCat.{u} C₂) ℤ ⥤
      CochainComplex (ModuleCat.{u} E) ℤ :=
  mapCochainComplex i₁ ⋙ restrictTensorBifunctor e i₂

/-- The canonical morphism from the derived tensor product `P ⊗ᴸ_B Q` to the tensor product of
complexes `P ⊗_B Q`, natural in the complexes `P` and `Q`. -/
def derivedBimoduleCompComparison :
    DerivedCategory.Q ⋙ derivedBimoduleComp e i₁ i₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      bimoduleComp e i₁ i₂ ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Functor.whiskerRight (extendScalarsComparison i₁) (derivedRestrictTensor e i₂ ⋙
      (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q) ≫
    Functor.whiskerLeft (mapCochainComplex i₁) (derivedRestrictTensorComparison e i₂)

/-- The canonical morphism from `P ⊗ᴸ_B Q` to `P ⊗_B Q` is an isomorphism when `P` and `Q` are
K-flat. -/
lemma isIso_derivedBimoduleCompComparison_app_app {P : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (hP : P.KFlat) {Q : CochainComplex (ModuleCat.{u} C₂) ℤ} (hQ : Q.KFlat) :
    IsIso (((derivedBimoduleCompComparison e i₁ i₂).app P).app Q) := by
  have := isIso_extendScalarsComparison_app i₁ P hP
  have := isIso_derivedRestrictTensorComparison_app_app e i₂ ((mapCochainComplex i₁).obj P) hQ
  exact (((derivedRestrictTensor e i₂).mapIso (asIso ((extendScalarsComparison i₁).app P))).app _ ≪≫
    asIso (((derivedRestrictTensorComparison e i₂).app
      ((mapCochainComplex i₁).obj P)).app Q)).isIso_hom

end Comp

section Assoc

variable {A B C C₁ C₂ E D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing C₁]
  [CommRing C₂] [CommRing E] [CommRing D] {a : A →+* C₁} {j : B →+* C₁} {a' : B →+* C₂}
  {j' : C →+* C₂} {i₁ : C₁ →+* D} {i₂ : C₂ →+* D} {a'' : A →+* E} {j'' : C →+* E} {e : E →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁))
  (ha : i₁.comp a = e.comp a'') (hj : e.comp j'' = i₂.comp j')

/-- The functor `(P, Q, M) ↦ P ⊗_B (Q ⊗_C M)`. -/
local notation "T₂₃[" a ", " j ", " a' ", " j' "]" =>
  bifunctorComp₂₃ (restrictTensorBifunctor a j) (restrictTensorBifunctor a' j')

/-- The functor `(P, Q, M) ↦ (P ⊗_B Q) ⊗_C M`. -/
local notation "T₁₂[" e ", " i₁ ", " i₂ ", " a'' ", " j'' "]" =>
  bifunctorComp₁₂ (bimoduleComp e i₁ i₂) (restrictTensorBifunctor a'' j'')

/-- The associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` is natural in `M`, stated for
the two functors of three variables. -/
lemma bifunctorComp₂₃_obj_obj_map_comp_restrictTensorAssocIso_hom
    (P : CochainComplex (ModuleCat.{u} C₁) ℤ)
    (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) {M M' : CochainComplex (ModuleCat.{u} C) ℤ}
    (g : M ⟶ M') :
    ((T₂₃[a, j, a', j'].obj P).obj Q).map g ≫
        Iso.hom (X := ((T₂₃[a, j, a', j'].obj P).obj Q).obj M')
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q).obj M')
          (restrictTensorAssocIso hsq ha hj P Q M') =
      Iso.hom (X := ((T₂₃[a, j, a', j'].obj P).obj Q).obj M)
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q).obj M)
          (restrictTensorAssocIso hsq ha hj P Q M) ≫
        ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q).map g :=
  restrictTensorAssocIso_hom_naturality_right hsq ha hj g

/-- The associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` is natural in `Q`, stated for
the two functors of three variables. -/
lemma bifunctorComp₂₃_obj_map_app_comp_restrictTensorAssocIso_hom
    (P : CochainComplex (ModuleCat.{u} C₁) ℤ)
    {Q Q' : CochainComplex (ModuleCat.{u} C₂) ℤ} (g : Q ⟶ Q')
    (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((T₂₃[a, j, a', j'].obj P).map g).app M ≫
        Iso.hom (X := ((T₂₃[a, j, a', j'].obj P).obj Q').obj M)
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q').obj M)
          (restrictTensorAssocIso hsq ha hj P Q' M) =
      Iso.hom (X := ((T₂₃[a, j, a', j'].obj P).obj Q).obj M)
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q).obj M)
          (restrictTensorAssocIso hsq ha hj P Q M) ≫
        ((T₁₂[e, i₁, i₂, a'', j''].obj P).map g).app M :=
  restrictTensorAssocIso_hom_naturality_middle hsq ha hj g

/-- The associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` is natural in `P`, stated for
the two functors of three variables. -/
lemma bifunctorComp₂₃_map_app_app_comp_restrictTensorAssocIso_hom
    {P P' : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (f : P ⟶ P') (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
    (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((T₂₃[a, j, a', j'].map f).app Q).app M ≫
        Iso.hom (X := ((T₂₃[a, j, a', j'].obj P').obj Q).obj M)
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P').obj Q).obj M)
          (restrictTensorAssocIso hsq ha hj P' Q M) =
      Iso.hom (X := ((T₂₃[a, j, a', j'].obj P).obj Q).obj M)
          (Y := ((T₁₂[e, i₁, i₂, a'', j''].obj P).obj Q).obj M)
          (restrictTensorAssocIso hsq ha hj P Q M) ≫
        ((T₁₂[e, i₁, i₂, a'', j''].map f).app Q).app M :=
  restrictTensorAssocIso_hom_naturality_left (Q := Q) (M := M) hsq ha hj f

/-- For a complex `P`, the associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` as an
isomorphism of functors of `Q` and `M`. -/
def restrictTensorAssocNatIsoApp (P : CochainComplex (ModuleCat.{u} C₁) ℤ) :
    (bifunctorComp₂₃ (restrictTensorBifunctor a j) (restrictTensorBifunctor a' j')).obj P ≅
      (bifunctorComp₁₂ (bimoduleComp e i₁ i₂) (restrictTensorBifunctor a'' j'')).obj P :=
  NatIso.ofComponents
    (fun Q ↦ NatIso.ofComponents (fun M ↦ restrictTensorAssocIso hsq ha hj P Q M)
      fun g ↦ bifunctorComp₂₃_obj_obj_map_comp_restrictTensorAssocIso_hom hsq ha hj P Q g)
    fun g ↦ NatTrans.ext (funext fun M ↦
      bifunctorComp₂₃_obj_map_app_comp_restrictTensorAssocIso_hom hsq ha hj P g M)

/-- The components of the associativity isomorphism of functors of `Q` and `M`, for a fixed complex
`P`, are the isomorphisms `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` of complexes. -/
lemma restrictTensorAssocNatIsoApp_hom_app_app (P : CochainComplex (ModuleCat.{u} C₁) ℤ)
    (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((restrictTensorAssocNatIsoApp hsq ha hj P).hom.app Q).app M =
      (restrictTensorAssocIso hsq ha hj P Q M).hom :=
  rfl

/-- The associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` as an isomorphism of functors
of the three complexes. -/
def restrictTensorAssocNatIso :
    bifunctorComp₂₃ (restrictTensorBifunctor a j) (restrictTensorBifunctor a' j') ≅
      bifunctorComp₁₂ (bimoduleComp e i₁ i₂) (restrictTensorBifunctor a'' j'') :=
  NatIso.ofComponents (restrictTensorAssocNatIsoApp hsq ha hj) fun f ↦ by
    ext Q M : 4
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
    exact bifunctorComp₂₃_map_app_app_comp_restrictTensorAssocIso_hom hsq ha hj f Q M

variable (a j a' j') in
/-- The canonical morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to the complex `P ⊗_B (Q ⊗_C M)`. -/
def derivedRestrictTensorComp₂₃Comparison :=
  Functor.bifunctorComp₂₃Comparison (derivedRestrictTensorComparison a j)
    (derivedRestrictTensorComparison a' j')

/-- For complexes `P`, `Q` and `M`, the canonical morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to
`P ⊗_B (Q ⊗_C M)` is the morphism induced by `Q ⊗ᴸ_C M ⟶ Q ⊗_C M`, followed by the canonical
morphism for `P` and the complex `Q ⊗_C M`. -/
lemma derivedRestrictTensorComp₂₃Comparison_app_app_app (P : CochainComplex (ModuleCat.{u} C₁) ℤ)
    (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    (((derivedRestrictTensorComp₂₃Comparison a j a' j').app P).app Q).app M =
      ((derivedRestrictTensor a j).obj (DerivedCategory.Q.obj P)).map
          (((derivedRestrictTensorComparison a' j').app Q).app M) ≫
        ((derivedRestrictTensorComparison a j).app P).app (restrictTensor a' j' Q M) :=
  rfl

variable (e i₁ i₂ a'' j'') in
/-- The canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to the complex `(P ⊗_B Q) ⊗_C M`. -/
def derivedRestrictTensorComp₁₂Comparison :=
  Functor.bifunctorComp₁₂Comparison (derivedRestrictTensorComparison a'' j'')
    (derivedBimoduleCompComparison e i₁ i₂)

/-- For complexes `P`, `Q` and `M`, the canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to
`(P ⊗_B Q) ⊗_C M` is the morphism induced by `P ⊗ᴸ_B Q ⟶ P ⊗_B Q`, followed by the canonical
morphism for the complex `P ⊗_B Q` and `M`. -/
lemma derivedRestrictTensorComp₁₂Comparison_app_app_app (P : CochainComplex (ModuleCat.{u} C₁) ℤ)
    (Q : CochainComplex (ModuleCat.{u} C₂) ℤ) (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    (((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P).app Q).app M =
      ((derivedRestrictTensor a'' j'').map
          (((derivedBimoduleCompComparison e i₁ i₂).app P).app Q)).app (DerivedCategory.Q.obj M) ≫
        ((derivedRestrictTensorComparison a'' j'').app
          (((bimoduleComp e i₁ i₂).obj P).obj Q)).app M :=
  rfl

/-- For `a'` flat and `Q` and `M` K-flat, the canonical morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to
`P ⊗_B (Q ⊗_C M)` is an isomorphism. -/
lemma isIso_derivedRestrictTensorComp₂₃Comparison (ha' : a'.Flat)
    (P : CochainComplex (ModuleCat.{u} C₁) ℤ) {Q : CochainComplex (ModuleCat.{u} C₂) ℤ}
    (hQ : Q.KFlat) {M : CochainComplex (ModuleCat.{u} C) ℤ} (hM : M.KFlat) :
    IsIso ((((derivedRestrictTensorComp₂₃Comparison a j a' j').app P).app Q).app M) := by
  have := isIso_derivedRestrictTensorComparison_app_app a' j' Q hM
  have := isIso_derivedRestrictTensorComparison_app_app a j P (kFlat_restrictTensor a' j' ha' hQ hM)
  exact (((derivedRestrictTensor a j).obj (DerivedCategory.Q.obj P)).mapIso
      (asIso (((derivedRestrictTensorComparison a' j').app Q).app M)) ≪≫
    (asIso (((derivedRestrictTensorComparison a j).app P).app
      (restrictTensor a' j' Q M)) :)).isIso_hom

/-- For `P`, `Q` and `M` K-flat, the canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to
`(P ⊗_B Q) ⊗_C M` is an isomorphism. -/
lemma isIso_derivedRestrictTensorComp₁₂Comparison {P : CochainComplex (ModuleCat.{u} C₁) ℤ}
    (hP : P.KFlat) {Q : CochainComplex (ModuleCat.{u} C₂) ℤ} (hQ : Q.KFlat)
    {M : CochainComplex (ModuleCat.{u} C) ℤ} (hM : M.KFlat) :
    IsIso ((((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P).app Q).app M) := by
  have := isIso_derivedBimoduleCompComparison_app_app e i₁ i₂ hP hQ
  have := isIso_derivedRestrictTensorComparison_app_app a'' j''
    (((bimoduleComp e i₁ i₂).obj P).obj Q) hM
  exact (((derivedRestrictTensor a'' j'').mapIso
      (asIso (((derivedBimoduleCompComparison e i₁ i₂).app P).app Q))).app _ ≪≫
    asIso (((derivedRestrictTensorComparison a'' j'').app
      (((bimoduleComp e i₁ i₂).obj P).obj Q)).app M)).isIso_hom

/-- The restriction to K-flat complexes of trifunctors on complexes with values in `D(A)`. -/
local notation "resᶠ" =>
  Functor.obj (Functor.obj (Functor.obj (Functor.whiskeringLeft₃ (DerivedCategory (ModuleCat A)))
    (ObjectProperty.ι (kFlatComplexes (curriedTensor (ModuleCat C₁)))))
      (ObjectProperty.ι (kFlatComplexes (curriedTensor (ModuleCat C₂)))))
        (ObjectProperty.ι (kFlatComplexes (curriedTensor (ModuleCat C))))

/-- For `a'` flat, the canonical morphism from `P ⊗ᴸ_B (Q ⊗ᴸ_C M)` to `P ⊗_B (Q ⊗_C M)` is an
isomorphism of functors on K-flat complexes. -/
lemma isIso_derivedRestrictTensorKFlat_comp₂₃Comparison (ha' : a'.Flat) :
    IsIso (resᶠ.map (derivedRestrictTensorComp₂₃Comparison a j a' j')) := by
  simp only [NatTrans.isIso_iff_isIso_app]
  exact fun P Q M ↦ isIso_derivedRestrictTensorComp₂₃Comparison ha' P.obj Q.property M.property

/-- The canonical morphism from `(P ⊗ᴸ_B Q) ⊗ᴸ_C M` to `(P ⊗_B Q) ⊗_C M` is an isomorphism of
functors on K-flat complexes. -/
lemma isIso_derivedRestrictTensorKFlat_comp₁₂Comparison :
    IsIso (resᶠ.map
      (derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e)) := by
  simp only [NatTrans.isIso_iff_isIso_app]
  exact fun P Q M ↦ isIso_derivedRestrictTensorComp₁₂Comparison P.property Q.property M.property

/-- The associativity isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` for K-flat complexes. -/
def derivedRestrictTensorAssocKFlatIso (ha' : a'.Flat) :
    ((((Functor.whiskeringLeft₃ _).obj (Qᶠ C₁)).obj (Qᶠ C₂)).obj (Qᶠ C)).obj
      (bifunctorComp₂₃ (derivedRestrictTensor a j) (derivedRestrictTensor a' j')) ≅
    ((((Functor.whiskeringLeft₃ _).obj (Qᶠ C₁)).obj (Qᶠ C₂)).obj (Qᶠ C)).obj
      (bifunctorComp₁₂ (derivedBimoduleComp e i₁ i₂) (derivedRestrictTensor a'' j'')) :=
  haveI := isIso_derivedRestrictTensorKFlat_comp₂₃Comparison (a := a) (j := j) (j' := j') ha'
  haveI := isIso_derivedRestrictTensorKFlat_comp₁₂Comparison (i₁ := i₁) (i₂ := i₂) (a'' := a'')
    (j'' := j'') (e := e)
  (asIso (resᶠ.map (derivedRestrictTensorComp₂₃Comparison a j a' j')) :) ≪≫
    resᶠ.mapIso ((Functor.postcompose₃.obj DerivedCategory.Q).mapIso
      (restrictTensorAssocNatIso hsq ha hj)) ≪≫
    (asIso (resᶠ.map (derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e)) :).symm

/-- If an isomorphism is `α` followed by `φ` and the inverse of `β`, its composite with `β` is `α`
followed by `φ`. -/
lemma iso_trans_trans_symm_hom_comp {𝒟 : Type*} [Category* 𝒟] {X Y Z W : 𝒟}
    (α : X ≅ Y) (φ : Y ≅ Z) (β : W ≅ Z) :
    (α ≪≫ φ ≪≫ β.symm).hom ≫ β.hom = α.hom ≫ φ.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- For K-flat complexes `P`, `Q` and `M` and `a'` flat, the associativity isomorphism of the
derived tensor products corresponds, under the canonical morphisms to the tensor products of
complexes, to the associativity isomorphism `P ⊗_B (Q ⊗_C M) ≅ (P ⊗_B Q) ⊗_C M` of complexes. -/
lemma derivedRestrictTensorAssocKFlatIso_hom_app_comp (ha' : a'.Flat)
    (P : (kFlatComplexes (curriedTensor (ModuleCat.{u} C₁))).FullSubcategory)
    (Q : (kFlatComplexes (curriedTensor (ModuleCat.{u} C₂))).FullSubcategory)
    (M : (kFlatComplexes (curriedTensor (ModuleCat.{u} C))).FullSubcategory) :
    (((derivedRestrictTensorAssocKFlatIso hsq ha hj ha').hom.app P).app Q).app M ≫
        (((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P.obj).app Q.obj).app M.obj =
      (((derivedRestrictTensorComp₂₃Comparison a j a' j').app P.obj).app Q.obj).app M.obj ≫
        DerivedCategory.Q.map (restrictTensorAssocIso hsq ha hj P.obj Q.obj M.obj).hom := by
  have := isIso_derivedRestrictTensorKFlat_comp₂₃Comparison (a := a) (j := j) (j' := j') ha'
  have := isIso_derivedRestrictTensorKFlat_comp₁₂Comparison (i₁ := i₁) (i₂ := i₂) (a'' := a'')
    (j'' := j'') (e := e)
  exact congrArg (fun τ ↦ ((NatTrans.app τ P).app Q).app M)
    (iso_trans_trans_symm_hom_comp
      (asIso (resᶠ.map (derivedRestrictTensorComp₂₃Comparison a j a' j')) :) _
      (asIso (resᶠ.map (derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e)) :))

/-- **Associativity of the derived tensor product of bimodules.**  In the situation of
`restrictTensorAssocIso`, with `a' : B → C₂` flat, the isomorphism
`P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` in `D(A)`, natural in `P`, `Q` and `M`. -/
def derivedRestrictTensorAssocIso (ha' : a'.Flat) :
    bifunctorComp₂₃ (derivedRestrictTensor a j) (derivedRestrictTensor a' j') ≅
      bifunctorComp₁₂ (derivedBimoduleComp e i₁ i₂) (derivedRestrictTensor a'' j'') :=
  (Functor.FullyFaithful.whiskeringLeft₃
    (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C₁) (kFlatComplexQuasiIso _) _)
    (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C₂) (kFlatComplexQuasiIso _) _)
    (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C) (kFlatComplexQuasiIso _) _)).preimageIso
      (derivedRestrictTensorAssocKFlatIso hsq ha hj ha')

/-- On K-flat complexes `P`, `Q` and `M`, the associativity isomorphism in `D(A)` is the one of
complexes, under the canonical morphisms from derived tensor products to tensor products of
complexes. -/
lemma derivedRestrictTensorAssocIso_comparison_of_kFlat (ha' : a'.Flat)
    {P : CochainComplex (ModuleCat.{u} C₁) ℤ} (hP : P.KFlat)
    {Q : CochainComplex (ModuleCat.{u} C₂) ℤ} (hQ : Q.KFlat)
    {M : CochainComplex (ModuleCat.{u} C) ℤ} (hM : M.KFlat) :
    ((((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P)).app
        (DerivedCategory.Q.obj Q)).app (DerivedCategory.Q.obj M)) ≫
      (((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P).app Q).app M =
    (((derivedRestrictTensorComp₂₃Comparison a j a' j').app P).app Q).app M ≫
      DerivedCategory.Q.map (restrictTensorAssocIso hsq ha hj P Q M).hom := by
  let Φ := derivedRestrictTensorAssocKFlatIso hsq ha hj ha'
  have h₁ : ((((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P)).app
      (DerivedCategory.Q.obj Q)).app (DerivedCategory.Q.obj M)) =
        ((Φ.hom.app ⟨P, hP⟩).app ⟨Q, hQ⟩).app ⟨M, hM⟩ :=
    congrArg (fun τ ↦ ((NatTrans.app τ ⟨P, hP⟩).app ⟨Q, hQ⟩).app ⟨M, hM⟩)
      ((Functor.FullyFaithful.whiskeringLeft₃
        (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C₁) (kFlatComplexQuasiIso _) _)
        (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C₂) (kFlatComplexQuasiIso _) _)
        (Localization.fullyFaithfulWhiskeringLeft (Qᶠ C) (kFlatComplexQuasiIso _) _)).map_preimage
          Φ.hom)
  rw [h₁]
  exact derivedRestrictTensorAssocKFlatIso_hom_app_comp hsq ha hj ha' ⟨P, hP⟩ ⟨Q, hQ⟩ ⟨M, hM⟩

/-- For complexes `P`, `Q` and `M`, the associativity isomorphism in `D(A)` is the one of complexes,
under the canonical morphisms from derived tensor products to tensor products of complexes. -/
theorem derivedRestrictTensorAssocIso_comparison (ha' : a'.Flat)
    (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)
    (M : CochainComplex (ModuleCat.{u} C) ℤ) :
    ((((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P)).app
        (DerivedCategory.Q.obj Q)).app (DerivedCategory.Q.obj M)) ≫
      (((derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e).app P).app Q).app M =
    (((derivedRestrictTensorComp₂₃Comparison a j a' j').app P).app Q).app M ≫
      DerivedCategory.Q.map (restrictTensorAssocIso hsq ha hj P Q M).hom := by
  obtain ⟨P', p, hP, hp⟩ := OneSided.exists_kFlat_quasiIso (R := C₁) P
  obtain ⟨Q', q, hQ, hq⟩ := OneSided.exists_kFlat_quasiIso (R := C₂) Q
  obtain ⟨M', m, hM, hm⟩ := OneSided.exists_kFlat_quasiIso (R := C) M
  have hp' : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have hq' : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have hm' : IsIso (DerivedCategory.Q.map m) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ m).2 hm
  let W := (((Functor.whiskeringLeft₃ (DerivedCategory (ModuleCat.{u} A))).obj
    (DerivedCategory.Q (C := ModuleCat.{u} C₁))).obj
      (DerivedCategory.Q (C := ModuleCat.{u} C₂))).obj
        (DerivedCategory.Q (C := ModuleCat.{u} C))
  let T := derivedRestrictTensor a j
  let T' := derivedRestrictTensor a' j'
  have h₁ : IsIso ((T.map (DerivedCategory.Q.map p)).app
    ((T'.obj (DerivedCategory.Q.obj Q')).obj (DerivedCategory.Q.obj M'))) := inferInstance
  have h₂ : IsIso ((T.obj (DerivedCategory.Q.obj P)).map ((T'.map (DerivedCategory.Q.map q)).app
    (DerivedCategory.Q.obj M'))) := inferInstance
  have h₃ : IsIso ((T.obj (DerivedCategory.Q.obj P)).map ((T'.obj (DerivedCategory.Q.obj Q)).map
    (DerivedCategory.Q.map m))) := inferInstance
  exact Functor.trifunctor_app_eq_of_isIso (F := W.obj (bifunctorComp₂₃ T T'))
    (σ := W.map (derivedRestrictTensorAssocIso hsq ha hj ha').hom ≫
      derivedRestrictTensorComp₁₂Comparison i₁ i₂ a'' j'' e)
    (τ := derivedRestrictTensorComp₂₃Comparison a j a' j' ≫
      (Functor.postcompose₃.obj DerivedCategory.Q).map (restrictTensorAssocNatIso hsq ha hj).hom)
    (f := p) (g := q) (h := m) h₁ h₂ h₃
    (derivedRestrictTensorAssocIso_comparison_of_kFlat hsq ha hj ha' hP hQ hM)

end Assoc

end CochainComplex.ExtendScalars
