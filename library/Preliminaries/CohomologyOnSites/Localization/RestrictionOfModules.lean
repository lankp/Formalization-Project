/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of sheaves of modules to a slice of a ringed site

Let `(C, O)` be a ringed site and `U` an object of `C`. The restriction of sheaves of `O`-modules to
`C/U` is exact and preserves K-injective complexes, because its left adjoint, the extension by zero,
is exact.

## Main definitions

* `DCAG.Cohomology.Localization.derivedSectionsOverObject`: the unbounded derived functor of the
  sections over `U`, with values in complexes of abelian groups.

## Main results

* `DCAG.Cohomology.Localization.isKInjective_over`: restriction to `C/U` preserves K-injective
  complexes.
* `DCAG.Cohomology.Localization.hasRightDerivedFunctorOfGrothendieck`: every functor on the homotopy
  category of a Grothendieck abelian category has a right derived functor.
* `DCAG.Cohomology.Localization.restriction_exact`: restriction to `C/U` is exact.

## References

* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

namespace DCAG.Cohomology.Localization

universe u v u₁ u₂ v₁ v₂

/-- The restriction of sheaves of modules to a slice is additive. -/
instance additive_overFunctor {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (U : C) :
    (SheafOfModules.overFunctor.{v} R U).Additive :=
  inferInstanceAs (SheafOfModules.pushforward.{v}
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).Additive

/-- The restriction of a K-injective complex of sheaves of `R`-modules to `C/U` is K-injective. This
is [Stacks, Tag 08FI]. -/
@[stacks 08FI, instance]
theorem isKInjective_over {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}) (U : C)
    (I : CochainComplex (SheafOfModules.{u} R) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((SheafOfModules.overFunctor.{u} R U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  let F := SheafOfModules.overFunctor.{u} R U
  let G := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))
  have hG := (exactFunctor_iff G).mp
    (DCAG.Sites.ExtensionByZero.extensionByZero_exact J R U)
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : PreservesFiniteLimits G := hG.1
  have : PreservesFiniteColimits G := hG.2
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact F G
    (SheafOfModules.pullbackPushforwardAdjunction (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) I

/-- Every functor on the homotopy category of a Grothendieck abelian category has an unbounded right
derived functor. -/
@[sga "4 XVII 4.1.2" "partial"]
noncomputable instance hasRightDerivedFunctorOfGrothendieck
    (A : Type u₁) [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian A]
    {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v₁, v₂,
      0, u₁, u₂, 0}
      F (fun K ↦ ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion A).app K,
        inferInstance, inferInstance⟩)).1
  infer_instance

section RingedSite

/-- The extension by zero of modules on a ringed site is additive. -/
noncomputable instance additive_extensionByZero (X : RingedSite.{u, u, u}) (U : X.C) :
    (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).over U))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The extension by zero of modules on a ringed site preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_extensionByZero
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteColimits (SheafOfModules.pullback.{u} (F := Over.forget U)
      (𝟙 (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).over U))) :=
  ((exactFunctor_iff _).mp
    (DCAG.Sites.ExtensionByZero.extensionByZero_exact X.J
      ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U)).2

/-- The restriction of sheaves of modules on a ringed site to `C/U` is exact. -/
theorem restriction_exact (X : RingedSite.{u, u, u}) (U : X.C) :
    exactFunctor _ _
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  (exactFunctor_iff _).2 ⟨SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U,
    SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U⟩

/-- The restriction of modules on a ringed site to `C/U` preserves finite limits. -/
noncomputable instance preservesFiniteLimits_restriction
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  ((exactFunctor_iff _).mp (restriction_exact X U)).1

/-- The restriction of modules on a ringed site to `C/U` preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_restriction
    (X : RingedSite.{u, u, u}) (U : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  ((exactFunctor_iff _).mp (restriction_exact X U)).2

/-- The functor of sections over `U` of sheaves of modules on a ringed site, with values in abelian
groups. -/
noncomputable abbrev sectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (Opposite.op U) ⋙
    forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj (Opposite.op U)))
      AddCommGrpCat.{u}

/-- Taking sections over an object is an additive functor. -/
instance additive_sectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C) :
    (sectionsOverObject X U).Additive where
  map_add := rfl

/-- The functor of sections over `U` on the homotopy category, with values in the derived category
of abelian groups. -/
noncomputable abbrev homotopySectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C)
    [HasDerivedCategory AddCommGrpCat.{u}] :
    HomotopyCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ) ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (sectionsOverObject X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The unbounded derived functor `RΓ(U, -)` of the sections over `U`, with values in the derived
category of abelian groups. -/
noncomputable abbrev derivedSectionsOverObject (X : RingedSite.{u, u, u}) (U : X.C)
    [HasDerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    [HasDerivedCategory AddCommGrpCat.{u}] :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (homotopySectionsOverObject X U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

end RingedSite

end DCAG.Cohomology.Localization

end
