/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Crystalline/BigSite/TrivialDividedPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import Preliminaries.ModulesOnSites.IdealSubsheaf

/-!
# The trivial divided power structure on a scheme

Every scheme `X` carries a divided power structure in a trivial way: take the zero ideal sheaf,
which has a unique divided power structure.  The resulting divided power scheme is the one used to
regard an ordinary scheme as an object of a crystalline category, where it plays the role of the
divided power thickening `(U, U, ∅)` of `U` by itself.

Making this precise needs two facts about the zero submodule of a sheaf of modules that are not in
Mathlib: that the bottom element of the lattice of subsheaves has all of its ideals of sections
equal to `⊥` (`SheafOfModules.Submodule.bot_obj`, from the separatedness of the ambient sheaf), and
that a zero sheaf of modules is quasi-coherent, which is
`DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero` (via the free sheaf on an
empty index type, which is locally free).  Together they give
`Crystalline.isQuasicoherent_bot_toSheafOfModules`, the quasi-coherence of the zero ideal sheaf of
a scheme.

The divided power compatibility that the trivial structure needs is always the same statement: a
ring homomorphism into a ring whose divided power ideal is zero is a divided power morphism as
soon as it kills the source ideal (`DividedPowers.IsDPMorphism.of_eq_bot`).  Only the divided
power axioms `dpow_zero` and `dpow_mem` are used, never the formula for
`DividedPowers.dividedPowersBot`.

## Main results

* `SheafOfModules.Submodule.bot_obj` — the zero subsheaf has zero ideal of sections over every
  object of the site.

## References

* [Stacks Project, Tag 07I3](https://stacks.math.columbia.edu/tag/07I3)
* [Stacks Project, Tag 07I8](https://stacks.math.columbia.edu/tag/07I8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v v₁ u₁ u

namespace SheafOfModules

section Free

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free sheaf of modules on an empty index type is a zero object: morphisms out of it are
families of sections indexed by the empty type, so its identity is its zero endomorphism. -/
theorem isZero_free_of_isEmpty (I : Type u) [IsEmpty I] : IsZero (free (R := R) I) := by
  rw [IsZero.iff_id_eq_zero]
  exact (free (R := R) I).freeHomEquiv.injective (funext fun i ↦ (IsEmpty.false i).elim)

end Free

end SheafOfModules

end
