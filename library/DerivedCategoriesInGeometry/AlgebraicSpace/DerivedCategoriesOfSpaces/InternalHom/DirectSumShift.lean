/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.DeltaMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Basic
public import Preliminaries.Categories.Adjunction.Biprod
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated

/-!
# The internal Hom of `D_qc(X)` in its first variable

For an algebraic space `X` with a coherator, the internal Hom `𝐑𝓗om(E, N)` of `D_qc(X)` takes direct
sums in `E` to direct sums, takes `E⟦n⟧` to `𝐑𝓗om(E, N)⟦-n⟧`, and `𝐑𝓗om(𝒪_X, N) ≅ N`. Each
isomorphism is obtained from the corresponding one for `- ⊗^L E` by uniqueness of right adjoints.

## Main definitions

* `DCAG.AlgebraicSpace.qcHomMapIso`: `𝐑𝓗om(E, -) ≅ 𝐑𝓗om(E', -)` for `E ≅ E'`.
* `DCAG.AlgebraicSpace.qcHomBiprodIso`:
  `𝐑𝓗om(E ⊕ E', N) ≅ 𝐑𝓗om(E, N) ⊕ 𝐑𝓗om(E', N)`.
* `DCAG.AlgebraicSpace.qcHomShiftIso`: `𝐑𝓗om(E⟦n⟧, -) ≅ 𝐑𝓗om(E, -)⟦-n⟧`.
* `DCAG.AlgebraicSpace.qcHomStructureIso`: `𝐑𝓗om(𝒪_X, -) ≅ 𝟭`.

## References

* [GL26] Lemmas 2.11 (`lem:internal_hom`), 2.13 (`lem:spacey_Lipman_Hashimoto`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.IntegralTransform DCAG.RelativelyQuasiPerfect

open DCAG.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-! ### The tensor product -/

/-- `- ⊗^L E` is additive in `E`, for `E ∈ D_qc(X)`. -/
theorem additive_flip_curriedTensor_dqc :
    letI := monoidalDqc X
    (curriedTensor (Dqc X).FullSubcategory).flip.Additive := by
  let := monoidalDqc X
  refine ⟨fun {E E' a b} ↦ ?_⟩
  ext A
  exact ((tensor X).obj A.obj).map_add

/-- `- ⊗^L 𝒪_X ≅ 𝟭` on `D_qc(X)`: the right unit law. -/
def tensorQcRightStructureIso (X : AlgebraicSpaces B S hS) :
    tensorQcRight (structureQcObj X) ≅ 𝟭 (Dqc X).FullSubcategory :=
  letI := monoidalDqc X
  rightUnitorNatIso (Dqc X).FullSubcategory

/-- `- ⊗^L E⟦n⟧ ≅ (- ⊗^L E)⟦n⟧` on `D_qc(X)`. -/
def tensorQcRightShiftIso (E : (Dqc X).FullSubcategory) (n : ℤ) :
    tensorQcRight (E⟦n⟧) ≅ tensorQcRight E ⋙ shiftFunctor (Dqc X).FullSubcategory n :=
  letI := monoidalDqc X
  letI := tensorQcCommShift₂ (X := X)
  let T := curriedTensor (Dqc X).FullSubcategory
  NatIso.ofComponents (fun A ↦ ((T.obj A).commShiftIso n).app E)
    (fun a ↦ (NatTrans.shift_app_comm (T.map a) n E).symm)

/-! ### The internal Hom -/

variable {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q)

/-- `𝐑𝓗om(E, -) ≅ 𝐑𝓗om(E', -)` for `E ≅ E'`. -/
def qcHomMapIso {E E' : (Dqc X).FullSubcategory} (e : E ≅ E') : qcHom adj E ≅ qcHom adj E' :=
  (tensorQcRightQcHomAdj adj E).rightAdjointUniq
    ((tensorQcRightQcHomAdj adj E').ofNatIsoLeft (tensorQcRightMapIso e).symm)

/-- `𝐑𝓗om(𝒪_X, -) ≅ 𝟭`. -/
def qcHomStructureIso : qcHom adj (structureQcObj X) ≅ 𝟭 (Dqc X).FullSubcategory :=
  (tensorQcRightQcHomAdj adj (structureQcObj X)).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (tensorQcRightStructureIso X).symm)

/-- `𝐑𝓗om(E⟦n⟧, -) ≅ 𝐑𝓗om(E, -)⟦-n⟧`. -/
def qcHomShiftIso (E : (Dqc X).FullSubcategory) (n : ℤ) :
    qcHom adj (E⟦n⟧) ≅ qcHom adj E ⋙ shiftFunctor (Dqc X).FullSubcategory (-n) :=
  (tensorQcRightQcHomAdj adj (E⟦n⟧)).rightAdjointUniq
    (((shiftEquiv (Dqc X).FullSubcategory n).toAdjunction.comp
      (tensorQcRightQcHomAdj adj E)).ofNatIsoLeft
        (tensorQcRightShiftIso E n ≪≫ ((tensorQcRight E).commShiftIso n).symm).symm)

/-- `- ⊗^L E` is additive on `D_qc(X)`, as a triangulated functor. -/
theorem additive_tensorQcRight (E : (Dqc X).FullSubcategory) : (tensorQcRight E).Additive :=
  Functor.IsTriangulated.instAdditive (tensorQcRight E)

/-- `𝐑𝓗om(E ⊕ E', N) ≅ 𝐑𝓗om(E, N) ⊕ 𝐑𝓗om(E', N)`. -/
def qcHomBiprodIso (E E' N : (Dqc X).FullSubcategory) :
    (qcHom adj (E ⊞ E')).obj N ≅ (qcHom adj E).obj N ⊞ (qcHom adj E').obj N :=
  letI := monoidalDqc X
  let T := (curriedTensor (Dqc X).FullSubcategory).flip
  have : T.Additive := additive_flip_curriedTensor_dqc
  have : (T.obj E).Additive := additive_tensorQcRight E
  have : (T.obj E').Additive := additive_tensorQcRight E'
  have := preservesBinaryBiproducts_of_preservesBiproducts T
  Adjunction.rightAdjointObjIsoBiprod (bF := T.mapBinaryBicone (BinaryBiproduct.bicone E E'))
    (tensorQcRightQcHomAdj adj E) (tensorQcRightQcHomAdj adj E')
    (isBinaryBilimitOfPreserves T (BinaryBiproduct.isBilimit E E'))
    (tensorQcRightQcHomAdj adj (E ⊞ E')) N

end DCAG.AlgebraicSpace
