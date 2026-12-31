/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/ModuleSheafInjectiveVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.InjectiveModulesAcyclic
public import Preliminaries.CohomologyOnSites.HigherDirectImage.AbelianHigherDirectImageSheafification
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Higher direct images of the abelian sheaf of an injective sheaf of modules

Let `R` be a sheaf of rings on a small site `C` and `I` an injective sheaf of `R`-modules. The
abelian sheaf of `I` need not be injective, but its cohomology over every object of `C` vanishes in
positive degrees. So its higher direct images along a continuous functor vanish.

## Main results

* `DCAG.Cohomology.ModuleInjectiveHigherDirectImage.isZero_rightDerived_sections_toSheaf_succ`: the
  vanishing of the cohomology.
* `DCAG.Cohomology.ModuleInjectiveHigherDirectImage.isZero_higherDirectImage_toSheaf_succ`: the
  vanishing of the higher direct images.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SheafifiedHigherDirectImage

namespace DCAG.Cohomology.ModuleInjectiveHigherDirectImage

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
  (J : GrothendieckTopology D) (K : GrothendieckTopology C)
  (u : D ⥤ C) [u.IsContinuous J K]
  (R : Sheaf K RingCat.{u}) (I : SheafOfModules.{u} R) [Injective I]

/-- The cohomology of the abelian sheaf of an injective sheaf of modules over an object vanishes in
positive degrees, for the right derived functor on bounded below complexes. -/
theorem isZero_rightDerivedPlus_sections_toSheaf (V : C) (i : ℤ) (hi : 0 < i) :
    IsZero ((((sheafSections K AddCommGrpCat.{u}).obj (op V)).rightDerivedPlus i).obj
      ((SheafOfModules.toSheaf R).obj I)) :=
  ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    ((sheafSections K AddCommGrpCat.{u}).obj (op V))
    ((SheafOfModules.toSheaf R).obj I)).1.1
      (DCAG.Cohomology.ModuleComparison.rightAcyclic_toSheaf_obj_of_injective K V R I
        inferInstance)).2 i hi

/-- The cohomology `H^(q + 1)(V, I)` of the abelian sheaf of an injective sheaf of modules `I`
vanishes. -/
theorem isZero_rightDerived_sections_toSheaf_succ (V : C) (q : ℕ) :
    IsZero ((((sheafSections K AddCommGrpCat.{u}).obj (op V)).rightDerived (q + 1)).obj
      ((SheafOfModules.toSheaf R).obj I)) :=
  (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff
    ((sheafSections K AddCommGrpCat.{u}).obj (op V))
    (m := ((q : ℤ) + 1)) (n := q + 1) (by push_cast; ring)
    ((SheafOfModules.toSheaf R).obj I)).1
      (isZero_rightDerivedPlus_sections_toSheaf K R I V ((q : ℤ) + 1) (by positivity))

/-- The presheaf `V ↦ H^(q + 1)(u(V), I)` of the abelian sheaf of an injective sheaf of modules `I`
is zero. -/
theorem isZero_rightDerived_cohomologyPresheaf_succ (q : ℕ) :
    IsZero (((pushforwardCohomologyPresheaf (K := K) AddCommGrpCat.{u} u).rightDerived
      (q + 1)).obj ((SheafOfModules.toSheaf R).obj I)) :=
  Functor.isZero _ fun V ↦
    IsZero.of_iso (isZero_rightDerived_sections_toSheaf_succ K R I (u.obj V.unop) q)
      ((pushforwardCohomologyPresheafEvaluationIso AddCommGrpCat.{u} u (q + 1)
        V.unop).app ((SheafOfModules.toSheaf R).obj I)).symm

/-- The higher direct image `R^(q + 1) f_* I` of the abelian sheaf of an injective sheaf of modules
`I` vanishes. -/
theorem isZero_higherDirectImage_toSheaf_succ (q : ℕ) :
    IsZero (((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).rightDerived (q + 1)).obj
      ((SheafOfModules.toSheaf R).obj I)) :=
  IsZero.of_iso
    (Functor.map_isZero (presheafToSheaf J AddCommGrpCat.{u})
      (isZero_rightDerived_cohomologyPresheaf_succ K u R I q))
    ((rightDerivedPushforwardIso AddCommGrpCat.{u} u (q + 1)).app
      ((SheafOfModules.toSheaf R).obj I))

end DCAG.Cohomology.ModuleInjectiveHigherDirectImage

end
