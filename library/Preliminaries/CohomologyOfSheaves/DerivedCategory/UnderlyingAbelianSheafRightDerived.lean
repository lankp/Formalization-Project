/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/UnderlyingAbelianSheafRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyOnAnOpenSubspace
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally

public import Preliminaries.CohomologyOfSheaves.Leray.AbelianSheafSpectralSequence
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaf cohomology of a sheaf of modules, computed in abelian sheaves

Let `O` be a sheaf of rings on a topological space `T` and let `U` be an open of `T`. The group
`Hⁿ(U, M)` of a sheaf of `O`-modules `M` can be reached in several ways, and a statement about
sheaf cohomology is phrased in whichever of them its source used:

* as the degree-`n` cohomology of an unbounded derived sections functor
  `RΓ(U, -) : D(SheafOfModules O) ⥤ D(ModuleCat (O(U)))` at `M` placed in degree `0` — the form
  in which the spectral sequences of filtered complexes of sheaves are stated;
* as Mathlib's classical `ℕ`-indexed right derived functor
  `(SheafOfModules.evaluation O (op U)).rightDerived n` at `M`, an `O(U)`-module;
* as the same classical right derived functor of sections of *abelian* sheaves,
  `(sectionsFunctor T U).rightDerived n`, at the underlying abelian sheaf of `M` — the form in
  which Hodge cohomology and the pages of the Hodge-to-de Rham spectral sequence are stated.

This file identifies all three.

## Main results

* `DCAG.Cohomology.UnderlyingAbelianSheaf.homologyDerivedSectionsSingleIsoRightDerived` and
  `DCAG.Cohomology.UnderlyingAbelianSheaf.homologyDerivedSectionsSingleIsoRightDerivedAbelian`:
  for any right derived functor `RΓ(U, -)` of sections on the unbounded derived
  category, `Hⁿ(RΓ(U, M[0]))` is `Hⁿ(U, M)` in the classical module-valued form, and, after
  forgetting the module structure, `Hⁿ(U, M_ab)` in the classical abelian form.

## References

* [Stacks Project, Tag 0D5Y](https://stacks.math.columbia.edu/tag/0D5Y)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.Cohomology.Leray (AbelianSheaf sectionsFunctor)
open DCAG.Cohomology.OpenSubspace (sectionsOnOpen homotopySectionsOnOpen derivedSectionsOnOpen)

universe u

namespace DCAG.Cohomology.UnderlyingAbelianSheaf

attribute [local instance] HasDerivedCategory.standard

variable {T : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) (U : Opens T)

/-! ### The two unbounded derived sections functors exist -/

/-- Sections of sheaves of modules over an open with the module structure forgotten, read on the
unbounded homotopy category, have a pointwise right derived functor. -/
instance hasPointwiseRightDerivedFunctor_homotopySectionsOnOpen :
    (homotopySectionsOnOpen O U).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (_root_.SheafOfModules.{u} O) (ComplexShape.up ℤ)) :=
  DCAG.DerivedFunctor.hasPointwiseRightDerivedFunctor_of_exists_isKInjective
    (homotopySectionsOnOpen O U) DCAG.DerivedFunctor.exists_quasiIso_isKInjective

/-! ### From an unbounded derived sections functor to the classical derived functors -/

/-- **`Hⁿ(RΓ(U, M[0])) ≅ Hⁿ(U, M)`.** For any right derived functor `RΓ(U, -)` of the
module-valued sections over `U` on the unbounded derived category, the degree-`n` cohomology of
`RΓ(U, -)` at a sheaf of modules placed in degree `0` is Mathlib's classical `n`-th right derived
functor of sections. -/
def homologyDerivedSectionsSingleIsoRightDerived
    (RΓ : DerivedCategory (_root_.SheafOfModules.{u} O) ⥤
      DerivedCategory (ModuleCat.{u} (O.obj.obj (op U))))
    (α : (_root_.SheafOfModules.evaluation O (op U)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (_root_.SheafOfModules.{u} O) (ComplexShape.up ℤ))]
    (M : _root_.SheafOfModules.{u} O) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (O.obj.obj (op U))) (n : ℤ)).obj
        (RΓ.obj ((DerivedCategory.singleFunctor (_root_.SheafOfModules.{u} O) 0).obj M)) ≅
      ((_root_.SheafOfModules.evaluation O (op U)).rightDerived n).obj M :=
  (DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived
    (_root_.SheafOfModules.evaluation O (op U)) RΓ α
    DCAG.DerivedFunctor.exists_quasiIso_isKInjective n).app M

end DCAG.Cohomology.UnderlyingAbelianSheaf

end
