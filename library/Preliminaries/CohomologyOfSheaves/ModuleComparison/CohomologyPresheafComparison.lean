/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/CohomologyPresheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject

/-!
# Cohomology of sheaves of modules and Mathlib's sheaf cohomology

Let `R` be a sheaf of rings on a site. The cohomology of a sheaf of `R`-modules over an object, as a
derived functor of sections, is Mathlib's cohomology of the underlying abelian sheaf.

## Main definitions

* `DCAG.Cohomology.ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf`: the comparison with
  `Sheaf.H'` over an object of the site.
* `DCAG.Cohomology.ModuleComparison.hgroupTopIsoSheafH`: the comparison with `Sheaf.H` over a whole
  topological space.

## Main results

* `DCAG.Cohomology.ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf`,
  `isZero_hgroupTop_iff_subsingleton_sheafH`: the compared groups vanish together.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.ModuleComparison

section Site

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]
  [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u})]

/-- The cohomology of a sheaf of modules over `U`, as a derived functor of sections, is Mathlib's
cohomology over `U` of the underlying abelian sheaf. -/
def rightDerivedSectionsIsoCohomologyPresheaf (U : C) (n : ℕ) (F : SheafOfModules.{u} R) :
    ((SheafOfModules.toSheaf.{u} R ⋙
        (sheafSections J AddCommGrpCat.{u}).obj (op U)).rightDerived n).obj F ≅
      Sheaf.H'.{u, u, u} ((SheafOfModules.toSheaf.{u} R).obj F) n U :=
  (ModuleSheafCohomology.sectionsComparisonIso J R U n).app F ≪≫
    (SiteSections.cohomologyIsoRightDerivedSections J
      ((SheafOfModules.toSheaf.{u} R).obj F) n U).symm

/-- The two cohomology groups over `U` vanish together. -/
theorem isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
    (U : C) (n : ℕ) (F : SheafOfModules.{u} R) :
    IsZero (((SheafOfModules.toSheaf.{u} R ⋙
        (sheafSections J AddCommGrpCat.{u}).obj (op U)).rightDerived n).obj F) ↔
      IsZero (Sheaf.H'.{u, u, u} ((SheafOfModules.toSheaf.{u} R).obj F) n U) :=
  ⟨fun h ↦ h.of_iso (rightDerivedSectionsIsoCohomologyPresheaf J R U n F).symm,
    fun h ↦ h.of_iso (rightDerivedSectionsIsoCohomologyPresheaf J R U n F)⟩

end Site

section Space

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasInjectiveResolutions (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The cohomology of a sheaf of modules over `X` is Mathlib's cohomology of the underlying abelian
sheaf. -/
def hgroupTopIsoSheafH (n : ℕ) (F : SheafOfModules.{u} R) :
    Hgroup R ⊤ n F ≅
      AddCommGrpCat.of (Sheaf.H.{u} ((SheafOfModules.toSheaf.{u} R).obj F) n) :=
  rightDerivedSectionsIsoCohomologyPresheaf (Opens.grothendieckTopology X) R (⊤ : Opens X) n F ≪≫
    TerminalCohomology.h'IsoH (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf.{u} R).obj F) n (⊤ : Opens X) CategoryTheory.Limits.isTerminalTop

/-- The two cohomology groups of a sheaf of modules over `X` vanish together. -/
theorem isZero_hgroupTop_iff_subsingleton_sheafH (n : ℕ) (F : SheafOfModules.{u} R) :
    IsZero (Hgroup R ⊤ n F) ↔
      Subsingleton (Sheaf.H.{u} ((SheafOfModules.toSheaf.{u} R).obj F) n) :=
  (hgroupTopIsoSheafH R n F).isZero_iff.trans AddCommGrpCat.isZero_iff_subsingleton

end Space

end DCAG.Cohomology.ModuleComparison

end
