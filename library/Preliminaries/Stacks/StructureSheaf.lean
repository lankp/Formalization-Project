/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.RingTheory.FreeRing
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality

/-!
# The structure sheaf of a category fibred in groupoids (Stacks 06TV)

Let `p : 𝒳 ⥤ (Sch/S)` be a category fibred in groupoids over the big fppf category of a scheme
`S`, and let `τ` be a topology on the underlying category of schemes which is coarser than the
site's own fppf topology. The structure sheaf of the associated site of Tag 06TP is the inverse
image along `p` of the structure sheaf of the site of schemes.

The inverse image along the structure functor is restriction of the base sheaf: its presheaf
evaluates at an object of the fibred category as the ring of global functions on the underlying
scheme. The base sheaf is the fppf structure sheaf of Tag 03DU restricted to `τ`, which is a
sheaf because `τ` is coarser. Restriction along `p` preserves the sheaf condition because `p` is
a 1-morphism of fibred categories to the identity fibred category, hence continuous for the
inherited topologies (Tag 06NW). The construction exposes the restricted presheaf directly, so
its values and restriction maps are available without sheafification.

## Implementation notes

The source states this for each of the five standard topologies — Zariski, étale, smooth, syntomic,
fppf. Here `τ` is an arbitrary topology on the underlying category of schemes with
`hτ : τ ≤ B.topology`, the only property of the five that the construction uses, as in
`AlgebraicGeometry.Stack.associatedTopology` (Tag 06TP). Each standard topology is an instance:
`AlgebraicGeometry.Stack.etaleTopology_le_topology` proves the inequality for the étale topology,
and each of the other four is a `CategoryTheory.Precoverage` of selected families cut out of the
site's own by a condition on the morphisms, for which the inequality is proved the same way.

## References

* [Stacks Project, Tag 06TV](https://stacks.math.columbia.edu/tag/06TV)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u v w r

namespace AlgebraicGeometry.Stack

/-- The forgetful functor of rings is represented by the free ring on one generator. -/
noncomputable def ringForgetIsoCoyoneda :
    coyoneda.obj (Opposite.op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅ forget RingCat.{u} :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun := fun f => f.hom (FreeRing.of PUnit.unit)
      invFun := fun x => RingCat.ofHom (FreeRing.lift (fun _ => x))
      left_inv := fun _ => RingCat.hom_ext <| FreeRing.hom_ext fun _ => FreeRing.lift_of _ _
      right_inv := fun x => FreeRing.lift_of _ _ })
    (by intro R T f; ext x; rfl)

end AlgebraicGeometry.Stack

end
