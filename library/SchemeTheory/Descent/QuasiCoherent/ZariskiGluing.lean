/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/ZariskiGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.ZariskiHomAmalgamation
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Chebyshev
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# Zariski descent of morphisms of quasi-coherent modules

For a family of open immersions whose images cover the target, the descent functor on sheaves of
modules and the canonical descent functor on quasi-coherent modules are fully faithful.

## References

* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe v u

namespace DCAG.Descent

variable {S : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

/-- For a family of open immersions whose images cover the target, the descent functor on sheaves of
modules is fully faithful. -/
noncomputable def fullyFaithfulToDescentData (hf : ⨆ i, (f i).opensRange = ⊤) :
    (modulePullbackPseudofunctor.toDescentData f).FullyFaithful :=
  ((Pseudofunctor.isPrestackFor_ofArrows_iff _ f).1 (isPrestackFor_zariski S _
    ((Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨fun x ↦ Opens.mem_iSup.1 (hf ▸ trivial : x ∈ ⨆ i, (f i).opensRange), inferInstance⟩))).some

/-- For a family of open immersions whose images cover the target, the canonical descent functor on
quasi-coherent modules is fully faithful. -/
@[stacks 023E "full faithfulness"]
theorem nonempty_fullyFaithful_canonicalDescentFunctor_zariski
    (hf : ⨆ i, (f i).opensRange = ⊤) :
    Nonempty (canonicalDescentFunctor f).FullyFaithful :=
  nonempty_fullyFaithful_canonicalDescentFunctor_of_fullyFaithful
    (fullyFaithfulToDescentData hf)

end DCAG.Descent
