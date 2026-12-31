/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/SectionsOverAnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of a sheaf of modules and of its underlying abelian sheaf

Let `R` be a sheaf of rings on a topological space `X` and let `U` be an open of `X`. The cohomology
over `U` of a sheaf of `R`-modules is the right derived functor of the module-valued sections, and
also the cohomology of the underlying abelian sheaf.

## Main definitions

* `DCAG.Cohomology.ModuleComparison.rightDerivedCompIso`: an exact functor commutes with right
  derived functors.
* `DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso`: deriving the module-valued
  sections and forgetting the module structure is deriving the sections of the underlying abelian
  sheaf, as a functor of the sheaf of modules.
* `DCAG.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso`: the comparison with the
  cohomology of the underlying abelian sheaf.

## Main results

* `DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup`: the first two
  vanish together.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.ModuleComparison

/-- If `G` is exact and `F ⋙ G ≅ H`, then `RⁿF ⋙ G ≅ RⁿH`. -/
def rightDerivedCompIso {A B D : Type*} [Category A] [Category B] [Category D] [Abelian A]
    [HasInjectiveResolutions A] [Abelian B] [Abelian D] (F : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [G.PreservesHomology] (e : F ⋙ G ≅ H) (n : ℕ) :
    F.rightDerived n ⋙ G ≅ H.rightDerived n :=
  (F.rightDerivedCompIso G n).symm ≪≫ Functor.rightDerivedIsoOfNatIso e n

/-- Sections of abelian sheaves over an object of a site form an additive functor. -/
instance sheafSections_additive {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (U : C) : ((sheafSections J AddCommGrpCat.{u}).obj (op U)).Additive where
  map_add := by intros; rfl

variable {X : Type u} [TopologicalSpace X] (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (U : Opens X)

attribute [local instance] ModuleSheafCohomology.toSheaf_preservesFiniteColimits

/-- Module-valued sections over an open form an additive functor. -/
instance moduleEvaluation_additive : (SheafOfModules.evaluation R (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

/-- The abelian group underlying the module of sections over `U` is the group of sections of the
underlying abelian sheaf. -/
def evaluationCompForgetIso :
    SheafOfModules.evaluation R (op U) ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U) :=
  Iso.refl _

/-- Deriving the module-valued sections over `U` and forgetting the module structure is `Hⁿ(U, -)`,
the derived functor of the sections of the underlying abelian sheaf. -/
def rightDerivedEvaluationForgetIso (n : ℕ) :
    (SheafOfModules.evaluation R (op U)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      (SheafOfModules.toSheaf R ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op U)).rightDerived n :=
  rightDerivedCompIso _ _ _ (evaluationCompForgetIso R U) n

/-- The cohomology over `U` of a sheaf of modules, computed by module-valued sections, is the
cohomology of its underlying abelian sheaf. -/
@[stacks 01F1 "part (1)"]
def rightDerivedSectionsForgetIso (n : ℕ) :
    (SheafOfModules.evaluation R (op U)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op U)).rightDerived n :=
  rightDerivedEvaluationForgetIso R U n ≪≫
    ModuleSheafCohomology.sectionsComparisonIso (Opens.grothendieckTopology X) R U n

/-- The derived functor of the module-valued sections over `U` vanishes on `F` if and only if
`Hⁿ(U, F) = 0`. -/
theorem isZero_rightDerived_evaluation_iff_isZero_hgroup
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} R)] (n : ℕ) (F : SheafOfModules.{u} R) :
    IsZero (((SheafOfModules.evaluation R (op U)).rightDerived n).obj F) ↔
      IsZero (Hgroup R U n F) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (Functor.map_isZero (forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u})
      h).of_iso ((rightDerivedEvaluationForgetIso R U n).app F).symm
  · exact ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero
      (h.of_iso ((rightDerivedEvaluationForgetIso R U n).app F)))

end DCAG.Cohomology.ModuleComparison

end
