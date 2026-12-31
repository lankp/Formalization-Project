/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/CohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Hypercohomology of a module placed in degree zero, over a field

Let `f : X ⟶ Spec k` be a scheme over a field. For an `𝒪_X`-module `F` the `k`-linear
hypercohomology `H^n(RΓ(X, F[0]))` is the sheaf cohomology `H^n(X, F)`, naturally in `F`.

## Main definitions

* `AlgebraicGeometry.hypercohomologySingleIsoCohomologyOverField`: this isomorphism of functors.
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The `k`-linear global sections, as the restriction of scalars of the global sections along
`f.appLE ⊤ ⊤`. -/
def globalSectionsOverAppLEIso :
    SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
        ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom ≅
      globalSectionsOver f :=
  Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ Γ(X, ⊤) ↦
    ModuleCat.restrictScalars.{u} ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom)
      (Scheme.Hom.app_eq_appLE f (U := ⊤)).symm))

/-- The degree-`n` cohomology of the `k`-linear derived global sections of `F[0]` is the sheaf
cohomology `H^n(X, F)`, naturally in `F`. See also [EGA, III 6.2.1]. -/
def hypercohomologySingleIsoCohomologyOverField (n : ℕ) :
    DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} k) (n : ℤ) ≅
      cohomologyOverFieldFunctor k f n :=
  let G : ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))) ⥤ ModuleCat.{u} k :=
    ModuleCat.restrictScalars.{u} ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  haveI : G.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  haveI : PreservesFiniteLimits G :=
    DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits _
  haveI : PreservesFiniteColimits G :=
    DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits _
  let H : SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat.{u} k := globalSectionsOver f
  haveI : H.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived (globalSectionsOver f)
      (derivedGlobalSectionsOver f) (derivedGlobalSectionsOverUnit f)
      (Scheme.Modules.exists_quasiIso_isKInjective X) n ≪≫
    (DCAG.Cohomology.ModuleComparison.rightDerivedCompIso
      (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))) G
      H (globalSectionsOverAppLEIso f) n).symm

end AlgebraicGeometry
