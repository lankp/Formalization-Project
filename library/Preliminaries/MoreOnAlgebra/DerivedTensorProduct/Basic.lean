/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.LinearVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Monoidal.CurriedTensorCoproducts
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.CurriedTensorTriangulated
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLinear
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.ModuleKFlatResolutions

/-!
# The derived tensor product over a commutative ring

The derived tensor product makes the derived category `D(R)` of a commutative ring `R` a symmetric
monoidal category (Stacks 0FPT).  It is linear over `R`, triangulated and compatible with direct
sums; these properties are recorded here as instances in the scope `DerivedTensor`.  For a ring map
`φ : R → A`, a module `V` over `A` and `E ∈ D(R)`, the product `V ⊗ E` in `D(R)` is the restriction
of scalars of an object of `D(A)`.

## Main definitions

* `DerivedCategory.DerivedTensor.instMonoidalCategory`,
  `DerivedCategory.DerivedTensor.instSymmetricCategory`: the symmetric monoidal structure of `D(R)`.

## Main results

* `DerivedCategory.DerivedTensor.exists_restrictScalars_iso_tensorObj`: tensor products with modules
  over an `R`-algebra.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0FPT, 06Y6.
* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), 2.1.

## Tags

derived category, derived tensor product
-/

@[expose] public section

universe w u

open CategoryTheory Limits MonoidalCategory CochainComplex.KFlatMonoidal
  CochainComplex.DerivedTensor.OneSided CochainComplex.KFlatBifunctor

noncomputable section

namespace DerivedCategory.DerivedTensor

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

attribute [local instance] CochainComplex.Koszul.koszulSymmetric

/-- The derived tensor product as a monoidal structure on `D(R)` (Stacks 0FPT). -/
scoped instance instMonoidalCategory : MonoidalCategory (DerivedCategory (ModuleCat.{u} R)) :=
  derivedMonoidal (ModuleCat.{u} R) (exists_kFlat_quasiIso R)

/-- The derived tensor product is symmetric. -/
scoped instance instSymmetricCategory : SymmetricCategory (DerivedCategory (ModuleCat.{u} R)) :=
  derivedSymmetric (ModuleCat.{u} R) (exists_kFlat_quasiIso R)

/-- The unit of the derived tensor product is `R`, in degree zero. -/
def unitIso : 𝟙_ (DerivedCategory (ModuleCat.{u} R)) ≅ (singleFunctor _ 0).obj (ModuleCat.of R R) :=
  derivedUnitIso (ModuleCat.{u} R) (exists_kFlat_quasiIso R)

variable {R}

/-- The derived tensor product commutes with shifts in the second variable. -/
scoped instance instCommShiftTensorLeft (K : DerivedCategory (ModuleCat.{u} R)) :
    (tensorLeft K).CommShift ℤ :=
  derivedMonoidal_tensorLeft_commShift (ModuleCat.{u} R) (exists_kFlat_quasiIso R) K

/-- The derived tensor product is triangulated in the second variable. -/
scoped instance instIsTriangulatedTensorLeft (K : DerivedCategory (ModuleCat.{u} R)) :
    (tensorLeft K).IsTriangulated :=
  derivedMonoidal_tensorLeft_isTriangulated (ModuleCat.{u} R) (exists_kFlat_quasiIso R) K

/-- The derived tensor product commutes with direct sums. -/
scoped instance instPreservesColimitsOfShapeTensorLeft (K : DerivedCategory (ModuleCat.{u} R))
    (J : Type u) : PreservesColimitsOfShape (Discrete J) (tensorLeft K) :=
  have := DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (ModuleCat.{u} R) J
  preservesColimitsOfShape_discrete_derivedMonoidal_tensorLeft (ModuleCat.{u} R)
    (exists_kFlat_quasiIso R) J K

/-- The derived tensor product is additive in each variable. -/
scoped instance instMonoidalPreadditive :
    MonoidalPreadditive (DerivedCategory (ModuleCat.{u} R)) :=
  have (K : DerivedCategory (ModuleCat.{u} R)) : (tensorRight K).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight K)
  { whiskerLeft_zero := fun {K _ _} ↦ (tensorLeft K).map_zero _ _
    zero_whiskerRight := fun {K _ _} ↦ (tensorRight K).map_zero _ _
    whiskerLeft_add := fun {K _ _} f g ↦ (tensorLeft K).map_add (f := f) (g := g)
    add_whiskerRight := fun {K _ _} f g ↦ (tensorRight K).map_add (f := f) (g := g) }

/-- The derived tensor product is linear over `R` in each variable. -/
scoped instance instMonoidalLinear : MonoidalLinear R (DerivedCategory (ModuleCat.{u} R)) := by
  have h (r : R) (X Y : ModuleCat.{u} R) : (r • 𝟙 X) ▷ Y = r • 𝟙 (X ⊗ Y) := by simp
  exact .of_smul_id R (derived_whiskerLeft_smul_id _ R (exists_kFlat_quasiIso R) h)
    (derived_smul_id_whiskerRight _ R (exists_kFlat_quasiIso R) h)

/-- The derived tensor product with a K-flat second factor is the total tensor product. -/
def tensorObjIsoOfKFlat (K P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : KFlat (curriedTensor (ModuleCat.{u} R)) P) : Q.obj K ⊗ Q.obj P ≅ Q.obj (K ⊗ P) :=
  ((derivedMonoidalTensorIso (ModuleCat.{u} R) (exists_kFlat_quasiIso R)).app _).app _ ≪≫
    comparisonRight (curriedTensor (ModuleCat.{u} R)) K P hP

/-- **The projection formula for restriction of scalars** (Stacks 06Y6): let `φ : R → A` be a ring
map, `W` a complex of `A`-modules and `P` a K-flat complex of `R`-modules.  The restriction of
scalars of `W ⊗_A (A ⊗_R P)` is `W ⊗ P` in `D(R)`. -/
def restrictScalarsTensorIso {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (φ : R →+* A) (W : CochainComplex (ModuleCat.{u} A) ℤ) (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : KFlat (curriedTensor (ModuleCat.{u} R)) P) :
    (ModuleCat.restrictScalars φ).mapDerivedCategory.obj
        (Q.obj (W ⊗ (CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P)) ≅
      Q.obj (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj W) ⊗ Q.obj P :=
  (ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (CochainComplex.KFlat.ScalarBaseChange.baseChange_tensor_iso.{u, u, u} φ P W) ≪≫
      (tensorObjIsoOfKFlat _ P hP).symm

/-- **Tensor products with modules over an algebra** (Stacks 06Y6): let `φ : R → A` be a ring map,
`V` an `A`-module and `E ∈ D(R)`.  Then `V ⊗ E` is the restriction of scalars of an object of
`D(A)`. -/
theorem exists_restrictScalars_iso_tensorObj {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] (φ : R →+* A) (V : ModuleCat.{u} A)
    (E : DerivedCategory (ModuleCat.{u} R)) : ∃ L : DerivedCategory (ModuleCat.{u} A),
      Nonempty ((ModuleCat.restrictScalars φ).mapDerivedCategory.obj L ≅
        (singleFunctor _ 0).obj ((ModuleCat.restrictScalars φ).obj V) ⊗ E) := by
  obtain ⟨P, f, hP, hf⟩ := exists_kFlat_quasiIso R (Q.objPreimage E)
  let W := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V
  let e₁ : Q.obj P ≅ E := asIso (Q.map f) ≪≫ Q.objObjPreimageIso E
  let e₂ : Q.obj (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj W) ≅
      (singleFunctor _ 0).obj ((ModuleCat.restrictScalars φ).obj V) :=
    ((ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app W).symm ≪≫
      ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).app V
  exact ⟨Q.obj (W ⊗ (CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P),
    ⟨restrictScalarsTensorIso φ W P hP ≪≫ (e₂ ⊗ᵢ e₁)⟩⟩

end DerivedCategory.DerivedTensor
