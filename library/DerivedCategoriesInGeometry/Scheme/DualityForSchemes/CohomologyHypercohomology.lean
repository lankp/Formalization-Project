/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CohomologyHypercohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverFieldDuality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic

/-!
# Sheaf cohomology is hypercohomology of the sheaf in degree zero

Let `f : X ⟶ Spec k` be a scheme over a field and `ℱ` an `𝒪_X`-module.  The derived functor
cohomology `Hⁿ(X, ℱ)`, as a vector space over `k`, is the cohomology in degree `n` of `RΓ(X, ℱ)`,
for `RΓ(X, -) : D(𝒪_X) ⥤ D(k)`, naturally in `ℱ`.

## Main definitions

* `DCAG.Duality.rightDerivedGlobalSectionsIsoDerivedCohomology`: the comparison over an arbitrary
  base ring.
* `DCAG.Duality.cohomologyOverFieldFunctorIsoDerivedCohomology`: the comparison over `k`, as an
  isomorphism of functors.
* `DCAG.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField`: its value at `ℱ`.

## Main results

* `DCAG.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField_naturality`: the comparison is
  natural in `ℱ`.
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe w₁ w₂ u

namespace DCAG.Duality

/-! ### Restriction of scalars out of a right derived functor -/

/-- An exact restriction of scalars commutes with right derived functors: if `E ⋙
ModuleCat.restrictScalars φ ≅ H`, then `Rⁿ E ⋙ ModuleCat.restrictScalars φ ≅ Rⁿ H`. -/
def rightDerivedCompRestrictScalarsIso {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
    {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]
    (E : C ⥤ ModuleCat.{u} S) [hE : E.Additive] (H : C ⥤ ModuleCat.{u} R) [hH : H.Additive]
    (e : E ⋙ ModuleCat.restrictScalars φ ≅ H) (n : ℕ) :
    E.rightDerived n ⋙ ModuleCat.restrictScalars φ ≅ H.rightDerived n :=
  DCAG.Cohomology.ModuleComparison.rightDerivedCompIso E (ModuleCat.restrictScalars φ) H e n

/-! ### The comparison over an arbitrary base ring -/

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

/-- `Rⁿ Γ(X, ℱ) ≅ Hⁿ(RΓ(X, ℱ))` over the base ring `A`, naturally in the module `ℱ`. -/
def rightDerivedGlobalSectionsIsoDerivedCohomology (f : X ⟶ Spec (.of A))
    [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] (n : ℕ) :
    (globalSectionsOver f).rightDerived n ≅
      DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} A) (n : ℤ) :=
  (DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived (globalSectionsOver f)
    (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f)
    (Scheme.Modules.exists_quasiIso_isKInjective X) n).symm

/-! ### The comparison over a field -/

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- Global sections over `k` are the sections on `X` with scalars restricted along `f.appLE ⊤ ⊤`.
-/
def evaluationCompRestrictScalarsIsoGlobalSectionsOver :
    _root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
        restrictScalarsOverBase k f ≅
      globalSectionsOver f :=
  Functor.isoWhiskerLeft _ (eqToIso (congrArg
    (fun m ↦ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ m).hom)
    (Scheme.Hom.appLE_eq_app f (U := ⊤))))

/-- `Hⁿ(X, ℱ) ≅ Hⁿ(RΓ(X, ℱ))` over a field `k`, naturally in the module `ℱ`.  See also [EGA, III
6.2.1]. -/
def cohomologyOverFieldFunctorIsoDerivedCohomology (n : ℕ) :
    cohomologyOverFieldFunctor k f n ≅
      DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} k) (n : ℤ) :=
  rightDerivedCompRestrictScalarsIso
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
      (_root_.SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)))
      (globalSectionsOver f) (evaluationCompRestrictScalarsIsoGlobalSectionsOver k f) n
      (hE := AlgebraicGeometry.evaluationAdditive X)
      (hH := AlgebraicGeometry.globalSectionsOver_additive f) ≪≫
    rightDerivedGlobalSectionsIsoDerivedCohomology f n

/-- The isomorphism `Hⁿ(X, ℱ) ≅ Hⁿ(RΓ(X, ℱ))` over a field `k`. -/
def cohomologyOverFieldIsoDerivedCohomologyOverField (F : X.Modules) (n : ℕ) :
    cohomologyOverField k f F n ≅
      derivedCohomologyOverField f ((DerivedCategory.singleFunctor X.Modules 0).obj F) (n : ℤ) :=
  (cohomologyOverFieldFunctorIsoDerivedCohomology k f n).app F

/-- The isomorphism `Hⁿ(X, ℱ) ≅ Hⁿ(RΓ(X, ℱ))` is natural in `ℱ`. -/
theorem cohomologyOverFieldIsoDerivedCohomologyOverField_naturality (n : ℕ) {F G : X.Modules}
    (φ : F ⟶ G) :
    (cohomologyOverFieldFunctor k f n).map φ ≫
        (cohomologyOverFieldIsoDerivedCohomologyOverField k f G n).hom =
      (cohomologyOverFieldIsoDerivedCohomologyOverField k f F n).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u} k) (n : ℤ)).map φ :=
  (cohomologyOverFieldFunctorIsoDerivedCohomology k f n).hom.naturality φ

/-- The isomorphism `Hⁿ(X, ℱ) ≅ Hⁿ(RΓ(X, ℱ))` is natural in `ℱ`, with the map on `Hⁿ(X, ℱ)` written
as `AlgebraicGeometry.cohomologyOverFieldMap`. -/
theorem cohomologyOverFieldIsoDerivedCohomologyOverField_cohomologyOverFieldMap (n : ℕ)
    {F G : X.Modules} (φ : F ⟶ G) :
    cohomologyOverFieldMap k f φ n ≫
        (cohomologyOverFieldIsoDerivedCohomologyOverField k f G n).hom =
      (cohomologyOverFieldIsoDerivedCohomologyOverField k f F n).hom ≫
        (DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{u} k) (n : ℤ)).map φ := by
  with_unfolding_all
  exact cohomologyOverFieldIsoDerivedCohomologyOverField_naturality k f n φ

end DCAG.Duality
