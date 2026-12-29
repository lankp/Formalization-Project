/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleStructureSheafPerfect
import Preliminaries.DerivedCategories.SingleHomology

/-!
# The structure sheaf: tensor unit, morphisms and boundedness

The structure sheaf is the unit of the derived tensor product, is perfect with bounded and
quasi-coherent cohomology, and represents the global sections.

## Main definitions

* `IntegralTransform.tensorRightUnitor`: the right unit law of `⊗^L`: `- ⊗^L 𝒪_X ≅ 𝟭`, AxiomMath's
  `DerivedTensorProduct.unitNatIso` for the small étale site of `X`.
* `IntegralTransform.tensorLeftUnitor`: the left unit law of `⊗^L`: `𝒪_X ⊗^L - ≅ 𝟭`, the symmetry of
  `⊗^L` followed by the right unit law.
* `RelativelyQuasiPerfect.leftUnitIso`: `𝒪_X ⊗^L K ≅ K`: the braiding (`tensorBraiding`, Stacks
  0FPT) followed by AxiomMath's right unit `DerivedTensorProduct.unitIso`.
* `RelativelyQuasiPerfect.tensorQcRightMapIso`: `- ⊗^L K ≅ - ⊗^L K'` on `D_qc(X)` for an isomorphism
  `K ≅ K'`.
* `Examples.Elliptic.homStructureObjAddEquiv`: `Hom(𝒪_X, F[n]) = Hⁿ(X, F)`: maps in `D(𝒪_X)` from
  the structure sheaf to the `n`-th shift of an `𝒪_X`-module `F` (in degree zero) are the `n`-th
  cohomology of `F` on the small étale site, as abelian groups.

## Main results

* `IntegralTransform.Dqc_structureObj`: `𝒪_X ∈ D_qc(X)`: its only nonzero cohomology sheaf is `𝒪_X`,
  which is quasi-coherent (Stacks 03DL(6), AxiomMath's instance
  `SheafOfModules.isQuasicoherentOnSite_unit`).
* `RelativelyQuasiPerfect.perf_structureObj`: `𝒪_X` is a perfect object of `D(𝒪_X)`.
* `Examples.Elliptic.dbCoh_structureObj`: `𝒪_X ∈ D^b_coh(X)`: in degree zero, quasi-coherent, and
  perfect hence pseudo-coherent (Stacks 08G8).
* `Examples.Elliptic.preservesFiniteLimits_globalSectionsAb`: global sections, read in abelian
  groups, are left exact.
* `Perfectness.dbqc_structureDerived`: `𝒪_X[0] ∈ D^b_qc(X)` (Stacks 03DL(6) for `𝒪_X`,
  `AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`).
* `Perfectness.dbqc_push_structureDerived_of_isAffineHom`: `Rf_*𝒪_X ∈ D^b_qc(Y)` for `f` affine:
  `R^jf_*𝒪_X = 0` for `j ≠ 0`.
* `Perfectness.dbqc_push_representative_structureDerived`: Lemma 3.1 (`lem:23`) for `E = 𝒪_{Spec
  k}`, the case GL26 uses afterwards: `Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

open scoped CategoryTheory.Prod

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (X : AlgebraicSpaces B S hS)

/-- **`𝒪_X ∈ D_qc(X)`**: its only nonzero cohomology sheaf is `𝒪_X`, which is quasi-coherent
(Stacks 03DL(6), AxiomMath's instance `SheafOfModules.isQuasicoherentOnSite_unit`). -/
theorem Dqc_structureObj : Dqc X (structureObj X) := by
  intro i
  by_cases hi : i = 0
  · subst hi
    exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
      (_root_.SheafOfModules.isQuasicoherentOnSite_unit _)
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ (Ne.symm hi))

/-- **The right unit law of `⊗^L`**: `- ⊗^L 𝒪_X ≅ 𝟭`, AxiomMath's
`DerivedTensorProduct.unitNatIso` for the small étale site of `X`. -/
def tensorRightUnitor : (tensor X).flip.obj (structureObj X) ≅ 𝟭 (D B S hS X) :=
  (smallEtaleDerivedTensorProduct B S hS X).unitNatIso

/-- **The left unit law of `⊗^L`**: `𝒪_X ⊗^L - ≅ 𝟭`, the symmetry of `⊗^L` followed by the right
unit law.  AxiomMath also has `DerivedTensorProduct.leftUnitor`, the unit law of the monoidal
structure of Stacks 0FPT.  The one here is built from `DerivedTensorProduct.unitNatIso` because
AxiomMath proves the compatibility of that unit law with derived pullback. -/
def tensorLeftUnitor : (tensor X).obj (structureObj X) ≅ 𝟭 (D B S hS X) :=
  (tensorBraiding X).app (structureObj X) ≪≫ tensorRightUnitor X

end DCAG.IntegralTransform

namespace DCAG.RelativelyQuasiPerfect

section

open Opposite DCAG.AlgebraicSpace

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {X Y : AlgebraicSpaces B S hS}

/-- `𝒪_X ⊗^L K ≅ K`: the braiding (`tensorBraiding`, Stacks 0FPT) followed by AxiomMath's right
unit `DerivedTensorProduct.unitIso`. -/
def leftUnitIso (K : D B S hS X) : tensorObj (structureDerived X) K ≅ K :=
  ((tensorBraiding X).app (structureDerived X)).app K ≪≫
    (smallEtaleDerivedTensorProduct B S hS X).unitIso K

end

section

open CategoryTheory.Functor CategoryTheory.MonoidalCategory DCAG.AlgebraicSpace
    DCAG.Mates

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- `- ⊗^L K ≅ - ⊗^L K'` on `D_qc(X)` for an isomorphism `K ≅ K'`. -/
def tensorQcRightMapIso {X : AlgebraicSpaces B S hS} {K K' : (Dqc X).FullSubcategory}
    (e : K ≅ K') : tensorQcRight K ≅ tensorQcRight K' :=
  letI := monoidalDqc X
  (curriedTensor (Dqc X).FullSubcategory).flip.mapIso e

end

section

open CategoryTheory.Functor DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **`𝒪_X` is a perfect object of `D(𝒪_X)`** (Stacks 08G5; AxiomMath's
`RingedSite.isPerfect_derivedStructureSheaf` on the small étale site of `X`). -/
theorem perf_structureObj (X : AlgebraicSpaces B S hS) : Perf X
    (IntegralTransform.structureObj X) := by
  have h := RingedSite.isPerfect_derivedStructureSheaf (smallEtaleRingedSite B S hS X.1 X.2)
  rwa [RingedSite.derivedStructureSheaf_eq_singleFunctor_obj] at h

end

end DCAG.RelativelyQuasiPerfect

namespace DCAG.Examples.Elliptic

section

open CategoryTheory.Pretriangulated DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **`𝒪_X ∈ D^b_coh(X)`**: in degree zero, quasi-coherent, and perfect hence pseudo-coherent
(Stacks 08G8). -/
theorem dbCoh_structureObj (X : AlgebraicSpaces B S hS) : DbCoh X (structureObj X) :=
  dbCoh_iff.2 ⟨(Perfectness.dbqc_iff _).2
      ⟨⟨0, 0, inferInstanceAs (DerivedCategory.IsGE (structureDerived X) 0),
        inferInstanceAs (DerivedCategory.IsLE (structureDerived X) 0)⟩,
          Dqc_structureObj X⟩,
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (RelativelyQuasiPerfect.perf_structureObj X)⟩

end

section

open DCAG.IntegralTransform

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 6000] hasInjectiveResolutions_modules

variable (X : AlgebraicSpaces B S hS)

/-- Global sections, read in abelian groups, are left exact. -/
instance preservesFiniteLimits_globalSectionsAb :
    PreservesFiniteLimits (globalSectionsAb B S hS X) := by
  have := DCAG.Cohomology.SiteModules.preservesFiniteLimits_globalSectionsFunctor_ringUniverse
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
  exact comp_preservesFiniteLimits _ _

/-- **`Hom(𝒪_X, F[n]) = Hⁿ(X, F)`**: maps in `D(𝒪_X)` from the structure sheaf to the `n`-th shift
of an `𝒪_X`-module `F` (in degree zero) are the `n`-th cohomology of `F` on the small étale site,
as abelian groups. -/
def homStructureObjAddEquiv (F : Space.Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    (structureObj X ⟶ ((DerivedCategory.singleFunctor _ 0).obj F)⟦(n : ℤ)⟧) ≃+
      (((globalSectionsAb B S hS X).rightDerived n).obj F) :=
  letI := hasExt_of_hasDerivedCategory.{u + 1} (Space.Modules.{u, u} B S hS X.1 X.2)
  (Abelian.Ext.homAddEquiv (X := SheafOfModules.unit _) (Y := F) (n := n)).symm.trans
    ((ModuleSheafCohomology.extFunctorObjIsoRightDerived (globalSectionsAb B S hS X)
      (SheafOfModules.unit _)
      (DCAG.Cohomology.SiteModules.coyonedaUnitGlobalSectionsIso _).symm n).app
        F).addCommGroupIsoToAddEquiv

end

end DCAG.Examples.Elliptic

namespace DCAG.Perfectness

section

open CategoryTheory.Pretriangulated DCAG.AlgebraicSpace

variable {X : AlgebraicSpaces B S hS}

/-- `𝒪_X[0] ∈ D^b_qc(X)` (Stacks 03DL(6) for `𝒪_X`,
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`). -/
theorem dbqc_structureDerived (Y : AlgebraicSpaces B S hS) : Dbqc Y (structureDerived Y) :=
  (dbqc_iff _).2 ⟨⟨0, 0, inferInstance, inferInstance⟩,
    Space.qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2)⟩

end

section

open CategoryTheory.Pretriangulated DCAG.AlgebraicSpace

variable {X Y : AlgebraicSpaces B S hS}

/-- **`Rf_*𝒪_X ∈ D^b_qc(Y)` for `f` affine**: `R^jf_*𝒪_X = 0` for `j ≠ 0`. -/
theorem dbqc_push_structureDerived_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) :
    Dbqc Y ((push f).obj (structureDerived X)) := by
  have hq : Dqc X (structureDerived X) :=
    Space.qcohDerived_singleFunctor_structureModule (X := X.1) (hX := X.2)
  exact (dbqc_iff _).2 ⟨⟨0, 0, isGE_push f _ 0 inferInstance,
    isLE_push_of_isAffineHom f hf hq 0 inferInstance⟩, dqc_push_of_isAffineHom f hf hq⟩

end

section

open CategoryTheory.Pretriangulated DCAG.AlgebraicSpace

variable {X : AlgebraicSpaces B S hS}

/-- **Lemma 3.1** (`lem:23`) for `E = 𝒪_{Spec k}`, the case GL26 uses afterwards:
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`. -/
theorem dbqc_push_representative_structureDerived
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) :
    Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
  dbqc_push_structureDerived_of_isAffineHom x.hom (isAffineHom_representative hXqs x)

end

end DCAG.Perfectness
