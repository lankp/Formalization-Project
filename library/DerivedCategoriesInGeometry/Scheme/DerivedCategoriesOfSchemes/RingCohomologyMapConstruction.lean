/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; names,
docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMap

/-!
# Construction of the base change map on cohomology

For a commutative square of commutative rings `R → A`, `R → R'`, `A → A'`, `R' → A'`, an object `K`
of `D(A)`, an object `K'` of `D(A')` and a morphism `φ : K ⊗ᴸ_A A' ⟶ K'`, the base change map

`A' ⊗_{A ⊗_R R'} H^n(K ⊗ᴸ_R R') ⟶ H^n(K')`

is constructed without a choice ([Stacks, Tag 0DJ7]): the module structure over `A ⊗_R R'` comes
from the commuting actions of `A` and `R'`, and the map is adjoint to the map
`H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` that the comparison map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` ([Stacks, Tag 065Z]) and
`φ` induce. The derived categories are those of the standard model.

## Main definitions

* `RingTheory.TorIndependence.baseChangeCohomologyModule`: the `A ⊗_R R'`-module structure.
* `RingTheory.TorIndependence.baseChangeCohomologyCat`: the `A ⊗_R R'`-module `H^n(K ⊗ᴸ_R R')`.
* `RingTheory.TorIndependence.baseChangeTensorRingMap`: the ring map `A ⊗_R R' → A'`.
* `RingTheory.TorIndependence.squareDerivedComparison`: the comparison map `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'`.
* `RingTheory.TorIndependence.ringBaseChangeCohomologyMap`: the base change map.

## Main results

* `RingTheory.TorIndependence.baseChangeCohomologyModule_eq`: the module structure is the one
  determined by the actions of `A` and `R'`.
* `RingTheory.TorIndependence.ringBaseChangeCohomologyMap_one_tmul`: the value of the base change
  map on `1 ⊗ m`.

## References

* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open scoped ChangeOfRings

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

/-! ### The module structure over the tensor product -/

section Action

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']

/-- **The `A ⊗_R R'`-module structure on `H^n(K ⊗ᴸ_R R')`**: `R'` acts through its module structure
and `A` through scalar multiplication on `K`. -/
@[instance_reducible]
def baseChangeCohomologyModule (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    Module (A ⊗[R] R') (baseChangeCohomologyOverBase (R := R) (R' := R') K n) :=
  moduleOfTensorProductAction _ (baseChangeCohomologyAction (R := R) (R' := R') K n)
    (baseChangeCohomologyAction_algebraMap K n)

/-- The right factor acts through the `R'`-module structure. -/
theorem baseChangeCohomologyModule_includeRight_smul (K : DerivedCategory (ModuleCat.{u} A))
    (n : ℤ) (r : R') (m : baseChangeCohomologyOverBase (R := R) (R' := R') K n) :
    letI := baseChangeCohomologyModule (R := R) (R' := R') K n
    (Algebra.TensorProduct.includeRight r : A ⊗[R] R') • m = r • m :=
  moduleOfTensorProductAction_includeRight_smul _ _ (baseChangeCohomologyAction_algebraMap K n) r m

/-- The left factor acts through scalar multiplication on `K`. -/
theorem baseChangeCohomologyModule_includeLeft_smul (K : DerivedCategory (ModuleCat.{u} A))
    (n : ℤ) (a : A) (m : baseChangeCohomologyOverBase (R := R) (R' := R') K n) :
    letI := baseChangeCohomologyModule (R := R) (R' := R') K n
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') • m =
      baseChangeCohomologyAction (R := R) (R' := R') K n a m :=
  moduleOfTensorProductAction_includeLeft_smul _ _ (baseChangeCohomologyAction_algebraMap K n) a m

/-- **The `A ⊗_R R'`-module `H^n(K ⊗ᴸ_R R')`**, with the same underlying group as the
`R'`-module. -/
def baseChangeCohomologyCat (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    ModuleCat.{u} (A ⊗[R] R') :=
  letI := baseChangeCohomologyModule (R := R) (R' := R') K n
  ModuleCat.of (A ⊗[R] R') (baseChangeCohomologyOverBase (R := R) (R' := R') K n)

/-- The `A ⊗_R R'`-module structure is the unique one that restricts to the actions of `A` and
`R'`. -/
theorem baseChangeCohomologyModule_eq (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    baseChangeCohomologyModule (R := R) (R' := R') K n =
      Classical.choose
        (existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n).exists :=
  (existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n).unique
    ⟨baseChangeCohomologyModule_includeRight_smul (R := R) (R' := R') K n,
      baseChangeCohomologyModule_includeLeft_smul (R := R) (R' := R') K n⟩
    (Classical.choose_spec
      (existsUnique_module_baseChangeCohomologyOverBase (R := R) (R' := R') K n).exists)

end Action

/-! ### The base change map on cohomology -/

section Map

variable {R A R' A' : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
  [Algebra R A] [Algebra R R'] [Algebra R A']
  [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']

/-- The ring map `A ⊗_R R' → A'` of a commutative square of commutative rings. -/
def baseChangeTensorRingMap : (A ⊗[R] R') →+* A' :=
  (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R A A')
    (IsScalarTower.toAlgHom R R' A') (fun _ _ ↦ Commute.all _ _)).toRingHom

/-- The ring map `A ⊗_R R' → A'` sends `a ⊗ r` to the product of the images of `a` and `r`. -/
theorem baseChangeTensorRingMap_tmul (a : A) (r : R') :
    baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A') (a ⊗ₜ[R] r) =
      algebraMap A A' a * algebraMap R' A' r :=
  rfl

/-- The two composites `R → A'` of a commutative square of commutative rings are equal. -/
theorem baseChangeSquare :
    (algebraMap A A').comp (algebraMap R A) = (algebraMap R' A').comp (algebraMap R R') :=
  (IsScalarTower.algebraMap_eq R A A').symm.trans (IsScalarTower.algebraMap_eq R R' A')

/-- **The comparison map** `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` in `D(R')` for a commutative square of
commutative rings, natural in `K` in `D(A)` ([Stacks, Tag 065Z]). -/
def squareDerivedComparison :
    (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory ⋙
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap R R')).functor ⟶
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A A')).functor ⋙
        (ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategory :=
  (@derivedBaseChangeComparison.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
    R A R' A' _ _ _ _ _ _ _ _ (algebraMap R A) (algebraMap R R') (algebraMap A A')
    (algebraMap R' A') baseChangeSquare
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).comparison
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R R')).isLeftDerived
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).isLeftDerived).2.1

/-- The `R'`-linear map `H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` given by the comparison map
`K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` followed by `φ`. -/
def cohomologyComparisonMap
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap A A')).functor.obj K ⟶ K') (n : ℤ) :
    baseChangeCohomologyOverBase (R := R) (R' := R') K n ⟶
      (ModuleCat.restrictScalars (algebraMap R' A')).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K') :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') n).map
      ((squareDerivedComparison (R := R) (A := A) (R' := R') (A' := A')).app K ≫
        (ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategory.map φ) ≫
    ((ModuleCat.restrictScalars (algebraMap R' A')).mapDerivedCategoryHomologyIso n).hom.app K'

variable (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
  (φ : (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (algebraMap A A')).functor.obj K ⟶ K') (n : ℤ)

/-- The comparison map `H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` carries the action of the right factor to
multiplication by its image in `A'`. -/
theorem cohomologyComparisonMap_includeRight_smul (r : R')
    (m : baseChangeCohomologyOverBase (R := R) (R' := R') K n) :
    letI := baseChangeCohomologyModule (R := R) (R' := R') K n
    (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom
        ((Algebra.TensorProduct.includeRight r : A ⊗[R] R') • m) =
      algebraMap R' A' r •
        (show (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K' from
          (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom m) := by
  let := baseChangeCohomologyModule (R := R) (R' := R') K n
  exact (congrArg (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom
    (baseChangeCohomologyModule_includeRight_smul (R := R) (R' := R') K n r m)).trans
    ((cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom.map_smul r m)

/-- The comparison map `H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` carries the action of the left factor to
multiplication by its image in `A'`. -/
theorem cohomologyComparisonMap_includeLeft_smul (a : A)
    (m : baseChangeCohomologyOverBase (R := R) (R' := R') K n) :
    letI := baseChangeCohomologyModule (R := R) (R' := R') K n
    (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom
        ((Algebra.TensorProduct.includeLeft (R := R) (S := R) a : A ⊗[R] R') • m) =
      algebraMap A A' a •
        (show (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K' from
          (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom m) := by
  let := baseChangeCohomologyModule (R := R) (R' := R') K n
  exact (congrArg (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom
    (baseChangeCohomologyModule_includeLeft_smul (R := R) (R' := R') K n a m)).trans
    (congrArg (fun l ↦ l.hom m) (homologyFunctor_map_smul_id_comp (algebraMap A A')
      (algebraMap R' A') _ squareDerivedComparison K K' φ n a))

/-- The comparison map `H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` as a map of `A ⊗_R R'`-modules. -/
def cohomologyComparisonLinearMap :
    baseChangeCohomologyCat (R := R) (R' := R') K n ⟶
      (ModuleCat.restrictScalars
          (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A'))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K') :=
  letI := baseChangeCohomologyModule (R := R) (R' := R') K n
  let H' := (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K'
  let k := baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')
  let q := cohomologyComparisonMap (R := R) (R' := R') K K' φ n
  ModuleCat.ofHom (X := baseChangeCohomologyCat (R := R) (R' := R') K n)
      (Y := (ModuleCat.restrictScalars k).obj H')
    (show baseChangeCohomologyCat (R := R) (R' := R') K n →ₗ[A ⊗[R] R']
        ((ModuleCat.restrictScalars k).obj H') from
      { toFun := fun m ↦ q.hom m
        map_add' := fun x y ↦ q.hom.map_add x y
        map_smul' := map_tensorProduct_smul (H := baseChangeCohomologyOverBase (R := R) K n)
          (H' := H') k (algebraMap A A') (algebraMap R' A') baseChangeTensorRingMap_tmul
          q.hom.toAddMonoidHom (cohomologyComparisonMap_includeLeft_smul K K' φ n)
          (cohomologyComparisonMap_includeRight_smul K K' φ n) })

/-- **The base change map on cohomology** `A' ⊗_{A ⊗_R R'} H^n(K ⊗ᴸ_R R') ⟶ H^n(K')` of a morphism
`φ : K ⊗ᴸ_A A' ⟶ K'` ([Stacks, Tag 0DJ7] for rings). -/
def ringBaseChangeCohomologyMap :
    (ModuleCat.extendScalars
          (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A'))).obj
        (baseChangeCohomologyCat (R := R) (R' := R') K n) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K' :=
  ((ModuleCat.extendRestrictScalarsAdj
      (baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A'))).homEquiv
    (baseChangeCohomologyCat (R := R) (R' := R') K n)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') n).obj K')).symm
    (cohomologyComparisonLinearMap (R := R) (R' := R') K K' φ n)

/-- The base change map sends `1 ⊗ m` to the image of `m` under the comparison map
`H^n(K ⊗ᴸ_R R') ⟶ H^n(K')`. -/
theorem ringBaseChangeCohomologyMap_one_tmul
    (m : baseChangeCohomologyCat (R := R) (R' := R') K n) :
    (ringBaseChangeCohomologyMap (R := R) (R' := R') K K' φ n).hom
        ((1 : A') ⊗ₜ[A ⊗[R] R',
          baseChangeTensorRingMap (R := R) (A := A) (R' := R') (A' := A')] m) =
      (cohomologyComparisonMap (R := R) (R' := R') K K' φ n).hom
        (show baseChangeCohomologyOverBase (R := R) (R' := R') K n from m) :=
  extendRestrictScalarsAdj_homEquiv_symm_one_tmul _ (cohomologyComparisonLinearMap K K' φ n) m

end Map

end RingTheory.TorIndependence

end
