/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/CechAffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Čech cohomology of an affine open covering

Let `X` be a scheme and let `Ui` be an open covering of an open `U` whose finite intersections are
affine.  For a quasi-coherent module the Čech cohomology of the covering is the cohomology over `U`.

## Main results

* `DCAG.Cohomology.Affine.isIso_cechCohomologyToCohomology_of_isAffineOpen`: the comparison is an
  isomorphism of `Γ(U, 𝒪_X)`-modules in every degree.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.Cohomology.Affine

open DCAG.Cohomology.CechAcyclic DCAG.Cohomology.CechDerived

section Translation

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- If the cohomology of `F` over `U`, as an abelian group, is zero in degree `n`, so is the `n`-th
right derived functor of the sections over `U` with values in modules. -/
public theorem isZero_rightDerived_evaluation_of_isZero_Hgroup
    (U : Opens X) (n : ℕ) (F : SheafOfModules.{u} R) (h : IsZero (Hgroup R U n F)) :
    IsZero (((_root_.SheafOfModules.evaluation.{u} R (op U)).rightDerived n).obj F) := by
  obtain ⟨-, -, hopen⟩ := ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying
    (Opens.grothendieckTopology X) R
  obtain ⟨eU, -⟩ := hopen U
  have hderived : IsZero ((((sheafSections (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).obj (op U)).rightDerived n).obj
      ((SheafOfModules.toSheaf R).obj F)) := IsZero.of_iso h ((eU n).app F).symm
  have hforget : IsZero ((forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u}).obj
      (((_root_.SheafOfModules.evaluation R (op U)).rightDerived n).obj F)) :=
    IsZero.of_iso hderived ((ModuleComparison.rightDerivedSectionsForgetIso R U n).app F)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact AddCommGrpCat.subsingleton_of_isZero hforget

end Translation

/-- **Stacks 01XD.** Let `Ui` be a covering of an open subset `U` of a scheme `X` all of whose
finite intersections are affine.  For a quasi-coherent module the canonical morphism from the Čech
cohomology of the covering to the cohomology over `U` is an isomorphism of `Γ(U, 𝒪_X)`-modules in
every degree. -/
@[stacks 01XD, ega "III 1.4.1", ega "III 1.4.2" "more general"]
public theorem isIso_cechCohomologyToCohomology_of_isAffineOpen
    (X : Scheme.{u}) {I : Type u} (U : X.Opens) (Ui : I → X.Opens) (hU : U = ⨆ i, Ui i)
    (haffine : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ k, Ui (s k)))
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    IsIso ((cechCohomologyToCohomology X.ringCatSheaf U Ui hU (p : ℤ)).app F) :=
  isIso_cechCohomologyToCohomology_app X.ringCatSheaf U Ui hU F
    (fun r s q hq => isZero_rightDerived_evaluation_of_isZero_Hgroup X.ringCatSheaf _ q F
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (haffine r s) q hq)) p

end DCAG.Cohomology.Affine

end
