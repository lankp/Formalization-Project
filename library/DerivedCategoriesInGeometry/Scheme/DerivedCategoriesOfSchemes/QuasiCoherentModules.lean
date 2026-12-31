/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.ProjectiveSpaceDualizing.ModelTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QcqsRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackBraided
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSumsLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition

/-!
# Quasi-coherent modules as complexes with quasi-coherent cohomology

A quasi-coherent module, placed in degree zero, is an object `singleQuasiCoherentDegreeZero` of
the derived category of complexes with quasi-coherent cohomology.  This file compares the operations
on both sides.

## Main results

* `DCAG.Duality.exists_distinguished_quasiCoherentSingle`: short exact sequences give
  distinguished triangles.
* `DCAG.Duality.nonempty_iso_pushforward_quasiCoherentSingle`,
  `DCAG.Duality.nonempty_iso_pullback_quasiCoherentSingle`,
  `DCAG.Duality.nonempty_iso_tensor_quasiCoherentSingle`: direct images under closed immersions,
  and pullbacks of and tensor products with flat modules.
-/

@[expose] public noncomputable section

open DCAG CategoryTheory Limits MonoidalCategory AlgebraicGeometry Pretriangulated
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

local notation "Lp" => quasiCoherentDerivedPullback'
local notation "Rp" => qcqsRestrictedDerivedPushforward

/-- A morphism of quasi-coherent modules, in $D_{qc}(X)$. -/
def quasiCoherentSingleMap {X : Scheme.{u}} {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (f : F ⟶ G) :
    singleQuasiCoherentDegreeZero F ⟶ singleQuasiCoherentDegreeZero G :=
  ObjectProperty.homMk ((DerivedCategory.singleFunctor X.Modules 0).map f)

/-- An isomorphism of quasi-coherent modules, in $D_{qc}(X)$. -/
def quasiCoherentSingleIso {X : Scheme.{u}} {F G : X.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (e : F ≅ G) :
    singleQuasiCoherentDegreeZero F ≅ singleQuasiCoherentDegreeZero G :=
  ObjectProperty.isoMk _ ((DerivedCategory.singleFunctor X.Modules 0).mapIso e)

/-- A distinguished triangle whose vertices lie in a triangulated subcategory is distinguished
there. -/
private theorem exists_distinguished_fullSubcategory {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} [P.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : P T.obj₁) (h₂ : P T.obj₂) (h₃ : P T.obj₃) :
    ∃ (f : (⟨T.obj₁, h₁⟩ : P.FullSubcategory) ⟶ ⟨T.obj₂, h₂⟩)
      (g : (⟨T.obj₂, h₂⟩ : P.FullSubcategory) ⟶ ⟨T.obj₃, h₃⟩)
      (d : (⟨T.obj₃, h₃⟩ : P.FullSubcategory) ⟶ (⟨T.obj₁, h₁⟩ : P.FullSubcategory)⟦(1 : ℤ)⟧),
      Triangle.mk f g d ∈ distTriang P.FullSubcategory := by
  refine ⟨ObjectProperty.homMk T.mor₁, ObjectProperty.homMk T.mor₂,
    P.ι.preimage (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app ⟨T.obj₁, h₁⟩), ?_⟩
  refine (P.ι.map_distinguished_iff _).mp (isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h := P.ι.map_preimage (X := ⟨T.obj₃, h₃⟩)
      (Y := (⟨T.obj₁, h₁⟩ : P.FullSubcategory)⟦(1 : ℤ)⟧)
      (T.mor₃ ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app ⟨T.obj₁, h₁⟩)
    rw [ObjectProperty.ι_map] at h
    simp [h]

variable {X Y Z : Scheme.{u}}

/-- A short exact sequence of quasi-coherent modules gives a distinguished triangle of the derived
category of complexes with quasi-coherent cohomology. -/
theorem exists_distinguished_quasiCoherentSingle {A B C : X.Modules} [A.IsQuasicoherent]
    [B.IsQuasicoherent] [C.IsQuasicoherent] {f : A ⟶ B} {g : B ⟶ C} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ (f' : singleQuasiCoherentDegreeZero A ⟶ singleQuasiCoherentDegreeZero B)
      (g' : singleQuasiCoherentDegreeZero B ⟶ singleQuasiCoherentDegreeZero C)
      (d : singleQuasiCoherentDegreeZero C ⟶ (singleQuasiCoherentDegreeZero A)⟦(1 : ℤ)⟧),
      Triangle.mk f' g' d ∈ distTriang (quasiCoherentDerivedCategory X) :=
  exists_distinguished_fullSubcategory
    (P := DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf))
    h.singleTriangle_distinguished (singleQuasiCoherentDegreeZero A).property
    (singleQuasiCoherentDegreeZero B).property (singleQuasiCoherentDegreeZero C).property

/-- The derived direct image of a quasi-coherent module under a closed immersion is its direct
image. -/
theorem nonempty_iso_pushforward_quasiCoherentSingle (i : Z ⟶ X) [IsClosedImmersion i]
    [CompactSpace X]
    (M : Z.Modules) [M.IsQuasicoherent] [((Scheme.Modules.pushforward i).obj M).IsQuasicoherent] :
    Nonempty ((Rp i).obj (singleQuasiCoherentDegreeZero M) ≅
      singleQuasiCoherentDegreeZero ((Scheme.Modules.pushforward i).obj M)) :=
  ⟨ObjectProperty.isoMk _ (ProjectiveSpaceDualizing.derivedPushforwardSingleIsoOfIsAffineHom i M 0)⟩

/-- The derived pullback of a flat module is its pullback. -/
theorem nonempty_iso_pullback_quasiCoherentSingle (f : X ⟶ Y) (M : Y.Modules)
    [M.IsQuasicoherent] [((Scheme.Modules.pullback f).obj M).IsQuasicoherent]
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := Y.toRingedSpace.sheaf) M) :
    Nonempty ((Lp f).obj (singleQuasiCoherentDegreeZero M) ≅
      singleQuasiCoherentDegreeZero ((Scheme.Modules.pullback f).obj M)) :=
  ⟨ObjectProperty.isoMk _
    (DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPullbackSingleIsoOfFlat f M hM)⟩

/-- The derived tensor product with a flat module is the tensor product. -/
theorem nonempty_iso_tensor_quasiCoherentSingle (M L : X.Modules) [M.IsQuasicoherent]
    [L.IsQuasicoherent] (T : X.Modules) [T.IsQuasicoherent]
    (e : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.toRingedSpace.sheaf).obj
          M).obj L : X.Modules) ≅ T)
    (hL : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.toRingedSpace.sheaf) L) :
    Nonempty (singleQuasiCoherentDegreeZero M ⊗ singleQuasiCoherentDegreeZero L ≅
      singleQuasiCoherentDegreeZero T) :=
  ⟨(((quasiCoherentDerivedTensorIsoCurriedTensor X).app _).app _).symm ≪≫
    ObjectProperty.isoMk _ (derivedTensorSingleSingleIsoOfFlat M L hL 0 ≪≫
      (DerivedCategory.singleFunctor X.Modules 0).mapIso e)⟩

/-- If an exact functor maps the first (the second) term of a distinguished triangle to zero, its
value at the third term is that at the second (at the first, shifted by one). -/
theorem nonempty_obj₃_iso_of_isZero
    (F : quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y)
    [F.CommShift ℤ] [F.IsTriangulated] {A B C : quasiCoherentDerivedCategory X}
    {f : A ⟶ B} {g : B ⟶ C} {d : C ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk f g d ∈ distTriang _) :
    (IsZero (F.obj A) → Nonempty (F.obj C ≅ F.obj B)) ∧
    (IsZero (F.obj B) → Nonempty (F.obj C ≅ (F.obj A)⟦(1 : ℤ)⟧)) := by
  have hT := F.map_distinguished _ h
  constructor
  · intro hA
    have : IsIso (F.map g) := (Triangle.isZero₁_iff_isIso₂ _ hT).mp hA
    exact ⟨(asIso (F.map g)).symm⟩
  · intro hB
    have : IsIso (F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app A) :=
      (Triangle.isZero₂_iff_isIso₃ _ hT).mp hB
    exact ⟨asIso (F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app A)⟩
end DCAG.Duality
