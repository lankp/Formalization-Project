/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineBasePushforwardInjectiveAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# The direct image of an injective module has no cohomology over a chart

## References

* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `Ext`-groups of abelian sheaves on the small étale site exist in the universe of its morphisms.
-/
local instance hasExt_abelianSheafSite (W : AlgebraicSpaces B S hS) :
    HasExt.{u + 1} (Sheaf (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}) :=
  hasExt_sheaf_smallEtale B S hS W.1

/-- There are enough injective abelian sheaves on the small étale site. -/
local instance enoughInjectives_abelianSheafSite (W : AlgebraicSpaces B S hS) :
    EnoughInjectives (Sheaf (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}) :=
  enoughInjectives_sheaf_smallEtale B S hS W.1

/-- `hasExt_abelianSheafSite` for the site of the small étale ringed topos. -/
local instance hasExt_abelianSheafTopos (W : AlgebraicSpaces B S hS) :
    HasExt.{u + 1} (Sheaf (smallEtaleRingedTopos B S hS W).J AddCommGrpCat.{u}) :=
  hasExt_sheaf_smallEtale B S hS W.1

/-- `enoughInjectives_abelianSheafSite` for the site of the small étale ringed topos. -/
local instance enoughInjectives_abelianSheafTopos (W : AlgebraicSpaces B S hS) :
    EnoughInjectives (Sheaf (smallEtaleRingedTopos B S hS W).J AddCommGrpCat.{u}) :=
  enoughInjectives_sheaf_smallEtale B S hS W.1

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image of an injective module, along the morphism of small étale ringed topoi, has no
cohomology in positive degrees over any chart. -/
theorem isZero_sheafH'_ringedToposPushforward_of_injective (f : X ⟶ Y)
    (Z : Modules.{u, u} B S hS X.1 X.2) (hZ : Injective Z)
    (V : SmallEtale B S hS Y.1) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H'.{u + 1} ((SheafOfModules.toSheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedTopos B S hS Y).O)).obj
        ((DCAG.Sheaves.RingedToposModules.pushforwardModules
          (smallEtaleRingedToposModulesHom B S hS f)).obj Z)) p V) :=
  DCAG.Cohomology.isZero_sheafH'_pushforwardModules_of_injective
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposModulesHom B S hS f) (I := Z) (hI := hZ) V p hp

/-- The direct image of an injective module has no derived sections in positive degrees over any
chart. -/
theorem isZero_rightDerived_evaluation_modulePushforward_of_injective (f : X ⟶ Y)
    (Z : Modules.{u, u} B S hS X.1 X.2) (hZ : Injective Z)
    (V : SmallEtale B S hS Y.1) (p : ℕ) (hp : 0 < p) :
    have := enoughInjectives_modules B S hS Y.1 Y.2
    IsZero (((SheafOfModules.evaluation
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
      (op V)).rightDerived p).obj ((modulePushforward B S hS f).obj Z)) := by
  have := enoughInjectives_modules B S hS Y.1 Y.2
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
  exact IsZero.of_iso (SmallEtale.isZero_rightDerived_moduleEvaluation_of_isZero_H'_chgUniv
      B S hS Y.1 Y.2 V q
      ((DCAG.Sheaves.RingedToposModules.pushforwardModules
        (smallEtaleRingedToposModulesHom B S hS f)).obj Z)
      (isZero_sheafH'_ringedToposPushforward_of_injective B S hS f Z hZ V (q + 1) hp))
    (((SheafOfModules.evaluation (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
      (op V)).rightDerived (q + 1)).mapIso ((modulePushforwardIso B S hS f).app Z).symm)

end AlgebraicGeometry.Space
