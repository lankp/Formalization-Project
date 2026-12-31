/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/ModuleSheafSpectralSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction

/-!
# The derived functor of sections of a direct image

Let `f : X ⟶ Y` be a morphism of ringed spaces. The right derived functor of `Γ(Y, f_* -)` is
`RΓ(X, -)`, with scalars restricted along `Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`. This identifies the abutment of
the Leray spectral sequence of `f`.

## Main definitions

* `DCAG.Cohomology.LerayModules.abutmentIso`: the isomorphism.

## References

* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 01EZ](https://stacks.math.columbia.edu/tag/01EZ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedPushforwardSections

universe u

namespace DCAG.Cohomology.LerayModules

attribute [local instance] HasDerivedCategory.standard

-- Otherwise instance search tries to prove that the terms of an unknown complex are injective.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Sections over an open subset of a ringed space form an additive functor. -/
local instance evaluationAdditive (X : RingedSpace.{u, u}) (V : Opens X.carrier) :
    (SheafOfModules.evaluation (structureSheafRing X) (op V)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The right derived functor of `Γ(Y, f_* -)` is that of `Γ(f⁻¹(Y), -)`, followed by the derived
restriction of scalars along `Γ(Y, 𝒪_Y) ⟶ Γ(f⁻¹(Y), 𝒪_X)`. -/
noncomputable def abutmentIso :
    (modulePushforward f ⋙ SheafOfModules.evaluation (structureSheafRing Y)
        (op (⊤ : Opens Y.carrier))).rightDerivedFunctorPlus ≅
      (SheafOfModules.evaluation (structureSheafRing X)
          (op ((opensMap f).obj (⊤ : Opens Y.carrier)))).rightDerivedFunctorPlus ⋙
        (ModuleCat.restrictScalars
          ((structureSheafHom f).hom.app
            (op (⊤ : Opens Y.carrier))).hom).rightDerivedFunctorPlus :=
  CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic _ _
    (rightAcyclic_modulePushforward_obj f ⊤) ≪≫
    (rightDerivedSectionsRestrictionIso f ⊤).symm

end DCAG.Cohomology.LerayModules

end
