/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentImageLocalBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.RingTheory.Flat.LocallyFree
import SchemeTheory.Schemes.QcohLimits.Basic
import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.SheavesOfModules.SheafRankOne.Basic
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Differentials
import Mathlib.AlgebraicGeometry.Noetherian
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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal

/-!
# Coherence of a higher direct image is local on the base

Let $f : X \to S$ be a morphism of schemes and $\mathcal F$ an $\mathcal O_X$-module.  If $S$ is
covered by open subsets $V$ such that $R^p (f|_{f^{-1}(V)})_* (\mathcal F|_{f^{-1}(V)})$ is
coherent, then $R^p f_* \mathcal F$ is coherent.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isCoherent_restrict_rightDerived_pushforward`: the statement for
  one open subset.
* `AlgebraicGeometry.Scheme.Modules.isCoherent_rightDerived_pushforward_of_iSup_eq_top`: the
  statement for a covering.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (p : ℕ)

/-- If $R^p (f|_{f^{-1}(V)})_* (\mathcal F|_{f^{-1}(V)})$ is coherent, then so is
$(R^p f_* \mathcal F)|_V$. -/
theorem isCoherent_restrict_rightDerived_pushforward (V : S.Opens)
    (h : (((pushforward (f ∣_ V)).rightDerived p).obj
      ((restrictFunctor (f ⁻¹ᵁ V).ι).obj F)).IsCoherent) :
    ((restrictFunctor V.ι).obj (((pushforward f).rightDerived p).obj F)).IsCoherent :=
  ObjectProperty.prop_of_iso
    (P := fun M : SheafOfModules.{u} V.toScheme.ringCatSheaf ↦ M.IsCoherent)
    ((higherDirectImageRestrictIso f V p).app F) h

/-- If $S = \bigcup_i V_i$ and $R^p (f|_{f^{-1}(V_i)})_* (\mathcal F|_{f^{-1}(V_i)})$ is coherent
for every $i$, then $R^p f_* \mathcal F$ is coherent. -/
theorem isCoherent_rightDerived_pushforward_of_iSup_eq_top {I : Type u} (V : I → S.Opens)
    (hV : iSup V = ⊤)
    (h : ∀ i, (((pushforward (f ∣_ V i)).rightDerived p).obj
      ((restrictFunctor (f ⁻¹ᵁ V i).ι).obj F)).IsCoherent) :
    (((pushforward f).rightDerived p).obj F).IsCoherent :=
  AlgebraicGeometry.Modules.isCoherent_of_restrict _ V hV
    fun i ↦ isCoherent_restrict_rightDerived_pushforward f F p (V i) (h i)

end AlgebraicGeometry.Scheme.Modules

end
