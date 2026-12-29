/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LongExactSequence/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Preliminaries.MoreOnAlgebra.LocalCohomology.LocalizationTriangle.CechExact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# The long exact sequence of local cohomology, with its maps

Let `I` be a finitely generated ideal of a commutative ring `A`, let `Y = V(I)` and let
`0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of `A`-modules. This file provides the map
`H^i_Y(M) ⟶ H^i_Y(N)` induced by a map of modules, the exactness of

`H^i_Y(M₁) → H^i_Y(M₂) → H^i_Y(M₃)`

at the middle term, and the two surjectivity criteria that exactness one step further out gives:
`H^i_Y(M₁) → H^i_Y(M₂)` is surjective as soon as `H^i_Y(M₃) = 0`, and `H^i_Y(M₂) → H^i_Y(M₃)` is
surjective as soon as `H^{i+1}_Y(M₁) = 0`.

The route is the triangulated one. `RΓ_Y` is the right adjoint of the inclusion of the derived
objects with `I`-power-torsion cohomology (Stacks 0A6R), that subcategory is triangulated, and a
right adjoint of a triangulated functor between triangulated categories is triangulated; so the
distinguished triangle attached to a short exact sequence of complexes is carried to a
distinguished triangle, and Mathlib's homology sequence of a distinguished triangle
(`CategoryTheory.DerivedCategory.HomologySequence`) gives both exactness statements, the second
through the connecting map `δ`.

## Main results

* `DCAG.LocalCohomology.derivedPowerTorsionProperty_isTriangulated` and
  `DCAG.LocalCohomology.localCohomologyFunctor_isTriangulated` — the triangulated structure
  that makes the sequence available with its maps.

## Implementation notes

`StacksFrontier.RingTheory.LocalCohomology.LongExactSequence` provides the same long exact sequence
in map-free form, from the Čech model. That route needs no triangulated structure and it is what
the descending induction of Stacks 0DX7 consumes, so it is still the one to use for the statements
it proves; this file is the complement, giving the maps.

The map on local cohomology modules, the two `ObjectProperty` instances and the middle exactness
below are the single copies in the library.
`SchemeTheory.AlgebraicAndFormalGeometry.LocalCohomology.ArtinianOverLocalRing` once carried private
duplicates of
all four; it imports this file and uses these instead.

**What this gives for Stacks 0EB3, and what is still missing.** Tag 0EB3 says that for a
Noetherian ring `A` of dimension `d`, an element `f` outside every minimal prime `p` with
`dim A/p = d` acts surjectively on `H^d_Y(M)` for every finite module `M`. The source's argument
is exactly the two criteria below, applied to

* `0 → fM → M → M/fM → 0`, whose third term has `dim Supp(M/fM) < d`, and
* `0 → ker(M ↠ fM) → M → fM → 0`, whose first term has `dim Supp ≤ dim A = d < d + 1`,

composed along `M ↠ fM ↪ M`, which is multiplication by `f`. The dimension drop in the first
bullet is proved, as `Module.supportDim_quotSMulTop_lt_of_avoidsTopMinimalPrimes` in
`StacksFrontier.RingTheory.KrullDimension.AvoidTopMinimalPrimes`. The *vanishing* of local
cohomology above the dimension of the support is Stacks 0DXC, and that is the single input 0EB3
is still waiting on. It is not available: the reductions in
`StacksFrontier.RingTheory.LocalCohomology.DimensionVanishing.SupportReduction` carry the bound
`cd(B, J) ≤ dim B` as a hypothesis, and that bound's own missing inputs are recorded there —
clause (3) ⟹ (1) of Stacks 0DX7 and clause (1) of Stacks 0A3G. With 0DXC in hand, 0EB3 is a
short argument from the two criteria below.

## References

* [Stacks Project, Tag 0DX7](https://stacks.math.columbia.edu/tag/0DX7)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
* [Stacks Project, Tag 0EB3](https://stacks.math.columbia.edu/tag/0EB3)
* [Stacks Project, Tag 0DXC](https://stacks.math.columbia.edu/tag/0DXC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

universe w u

namespace DCAG.LocalCohomology

/-- Having `I`-power-torsion cohomology is invariant under isomorphism in the derived category. -/
theorem derivedPowerTorsionProperty_isClosedUnderIsomorphisms
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, w} A I hI).IsClosedUnderIsomorphisms where
  of_iso e h i := (Dualizing.powerTorsionModuleProperty A I hI).prop_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e) (h i)

attribute [local instance] derivedPowerTorsionProperty_isClosedUnderIsomorphisms

/-- **The objects with `I`-power-torsion cohomology form a triangulated subcategory of `D(A)`.**
It contains zero, is stable under the shift because the shift permutes the homology functors, and
is closed under the middle object of a distinguished triangle because `I`-power torsion is a
Serre class. -/
theorem derivedPowerTorsionProperty_isTriangulated
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (Dualizing.derivedPowerTorsionProperty.{u, w} A I hI).IsTriangulated := by
  let P := Dualizing.derivedPowerTorsionProperty.{u, w} A I hI
  let S := Dualizing.powerTorsionModuleProperty.{u, w} A I hI
  have : P.ContainsZero := ⟨⟨0, isZero_zero _, fun i =>
    S.prop_of_isZero ((DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _))⟩⟩
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X h i =>
    S.prop_of_iso (((DerivedCategory.homologyFunctor (ModuleCat.{w} A) 0).shiftIso
      n i (n + i) rfl).app X).symm (h (n + i))⟩⟩
  have : P.IsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ i =>
    S.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₂ T hT i) (h₁ i) (h₃ i))
  exact {}

end DCAG.LocalCohomology
