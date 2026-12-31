/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FieldSituation/FlatPullbackVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import Preliminaries.CommutativeAlgebra.Length.FlatLocalHom
public import SchemeTheory.Varieties.Defs.Fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Flat pullback of cycles on varieties

Chapter 43 of the Stacks Project specialises the Chow homology of chapter 42 to varieties over a
field `k`, that is to the base situation `Spec k` with the zero dimension function
(`DCAG.Chow.fieldChowSituation`), where the delta-dimension of an integral closed subscheme is
its dimension. For a flat morphism `f : X ⟶ Y` of varieties over `k` the fibres all have
dimension `r = dim X - dim Y`, so `f` has relative dimension `r` in the sense of Stacks 02NJ and
flat pullback raises degrees by `r`. Stacks 0AZF is then the cycle identity of Stacks 02RE read
in this situation:

`f^*[F]_k = [f^*F]_{k+r}` for `F` coherent on `Y` with `dim Supp(F) ≤ k`.

Stacks 0B0P is the functoriality of Stacks 02RD read in the same situation: for flat morphisms
`f : X ⟶ Y` and `g : Y ⟶ Z` of varieties over `k` the composite is flat and

`f^* ∘ g^* = (g ∘ f)^*`   as maps `Z_j(Z) ⟶ Z_{j + dim X - dim Z}(X)`,

the degree shift being `(dim X - dim Y) + (dim Y - dim Z)`.

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isVariety` — the dimension of a
  variety is a natural number.

## Implementation notes

`r = dim X - dim Y` is spelled as a natural number `r` together with the hypothesis
`dim X = dim Y + r`; no extended-integer subtraction and no truncated natural subtraction occurs.
The dimensions themselves are `WithBot ℕ∞`-valued, as `TopologicalSpace.topologicalKrullDim` is,
and the equality says exactly that `r` is the difference. The degree `k + r` of the conclusion is
ordinary addition in `ℤ`, the degree type of `DCAG.Chow.CycleGroup`; the extended integers
`EInt` occur only in the dimension hypothesis on the support, where they are needed because the
delta-dimension of a possibly empty scheme is `⊥`.

The hypothesis "the dimension of the support of `F` is at most `k`" is stated as the
delta-dimension bound `DCAG.Chow.schemeDeltaDimension ... ≤ k`, which over `Spec k` *is* the
dimension of the support and is the form the cycle `[F]_k` is formed from. The primed version
below states it as `topologicalKrullDim (Supp F) ≤ n` for a natural number `n`, the two being
related by `DCAG.Chow.schemeDeltaDimension_reducedSupport_le_of_topologicalKrullDim_le`.

That `f` is locally of finite type is not assumed: it follows from the two variety structures and
from `f` being a morphism over `k`, and is installed in the statement by
`AlgebraicGeometry.locallyOfFiniteType_of_isVariety_comp`. Likewise the relative dimension of `f`
and the coherence of `f^*F` are supplied, not assumed.

The relative dimension is computed from Stacks 02JS. Since `Spec k` has one point, the fibre of
the structure morphism of a variety through a point is the variety itself, so the local dimension
of the fibre at that point is the local dimension of the variety, which by Stacks 0A21 is the
dimension of the variety because a variety is irreducible. Flatness turns the inequality of
Stacks 02JS for the composition `X ⟶ Y ⟶ Spec k` into an equality, which reads
`dim X = dim_x(f^{-1}(f x)) + dim Y`; cancelling the finite `dim Y` leaves `r`. Constancy of the
local dimension of the fibres then gives both halves of `AlgebraicGeometry.RelativeDimension`.

The degree shift of the composite is the natural number `r + s`, whereas pulling back first along
`g` and then along `f` lands in degree `(j + s) + r`; the two are equal and the final statement of
Stacks 0B0P transports along that equality, exactly as `DCAG.Chow.flatPullback_comp` does. The
coefficientwise form needs no transport, both sides being integers.

## References

* [Stacks Project, Tag 0AZF](https://stacks.math.columbia.edu/tag/0AZF)
* [Stacks Project, Tag 0B0P](https://stacks.math.columbia.edu/tag/0B0P)
* [Stacks Project, Tag 02RD](https://stacks.math.columbia.edu/tag/02RD)
* [Stacks Project, Tag 02RE](https://stacks.math.columbia.edu/tag/02RE)
* [Stacks Project, Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)
* [Stacks Project, Tag 02NJ](https://stacks.math.columbia.edu/tag/02NJ)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The dimension of a variety -/

/-- **The dimension of a variety is a natural number.** It is not `⊥` because a variety is
nonempty, being integral, and not `⊤` because a scheme quasi-compact and locally of finite type
over a field has finite dimension. -/
theorem exists_topologicalKrullDim_eq_natCast_of_isVariety (k : Type u) [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsVariety k sX] :
    ∃ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hne : topologicalKrullDim X ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  have hnn : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    have : Nonempty (IrreducibleCloseds X) :=
      ⟨⟨closure {Classical.arbitrary X}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    Order.krullDim_nonneg
  have hbot : topologicalKrullDim X ≠ ⊥ := fun hb => by simp [hb] at hnn
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hytop : y ≠ ⊤ := by
    intro ht
    apply hne
    rw [← hy, ht]
    rfl
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hytop
  refine ⟨n, ?_⟩
  rw [← hy, ← hn]
  rfl

end AlgebraicGeometry

end
