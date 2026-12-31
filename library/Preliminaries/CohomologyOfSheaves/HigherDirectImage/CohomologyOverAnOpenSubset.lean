/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/ColimitsHigherDirect/CohomologyOfOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# Cohomology over an open subset

Let $U$ be an open subset of a ringed space $X$ and $\mathcal F$ an $\mathcal O_X$-module.  Then
$H^p(U, \mathcal F) \cong H^p(U, \mathcal F|_U)$: the cohomology over $U$ is that of the ringed
space $U$.

## Main definitions

* `AlgebraicGeometry.SheafedSpace.sectionsIsoRestriction`: the case $p = 0$.
* `AlgebraicGeometry.SheafedSpace.cohomologyIsoRestriction`: the isomorphism of groups, natural in
  $\mathcal F$.

## References

* [Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SheafedSpace

variable (X : SheafedSpace RingCat.{u}) (U : Opens X.carrier)

/-- $\mathcal F(U) \cong (\mathcal F|_U)(U)$, as abelian groups and naturally in $\mathcal F$. -/
def sectionsIsoRestriction :
    (SheafOfModules.evaluation (OXSh X) (op U) ⋙
      forget₂ (ModuleCat.{u} ((OXSh X).obj.obj (op U))) AddCommGrpCat.{u}) ≅
    restMod X U ⋙
      (SheafOfModules.evaluation (OUSh X U) (op (⊤ : Opens U)) ⋙
        forget₂ (ModuleCat.{u} ((OUSh X U).obj.obj (op (⊤ : Opens U)))) AddCommGrpCat.{u}) :=
  NatIso.ofComponents
    (fun M ↦ M.val.presheaf.mapIso (eqToIso (congrArg op U.isOpenEmbedding_obj_top.symm)))
    fun f ↦ (((PresheafOfModules.toPresheaf _).map f.val).naturality _).symm

/-- $H^p(U, \mathcal F) \cong H^p(U, \mathcal F|_U)$, as abelian groups and naturally in $\mathcal
F$. -/
@[stacks 01E1 "cohomology_of_open"]
def cohomologyIsoRestriction (p : ℕ) :
    ((SheafOfModules.evaluation (OXSh X) (op U) ⋙
        forget₂ (ModuleCat.{u} ((OXSh X).obj.obj (op U))) AddCommGrpCat.{u}).rightDerived p) ≅
      restMod X U ⋙
        ((SheafOfModules.evaluation (OUSh X U) (op (⊤ : Opens U)) ⋙
          forget₂ (ModuleCat.{u} ((OUSh X U).obj.obj (op (⊤ : Opens U))))
            AddCommGrpCat.{u}).rightDerived p) :=
  let L := restMod X U
  letI : L.IsLeftAdjoint := (ExtensionByZeroModules.jStarAdjunction U (OXSh X)).isLeftAdjoint
  letI : PreservesLimitsOfSize L := (jShriekAdjunction X U).rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits L := inferInstance
  letI : PreservesFiniteColimits L := inferInstance
  letI : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBinaryProducts L
  letI : L.Additive := Functor.additive_of_preservesBinaryBiproducts L
  letI : L.PreservesInjectiveObjects :=
    ExtensionByZeroModules.preservesInjectiveObjects_jStar U (OXSh X)
  DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso (sectionsIsoRestriction X U) p ≪≫
    DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso L _ p

end AlgebraicGeometry.SheafedSpace

end
