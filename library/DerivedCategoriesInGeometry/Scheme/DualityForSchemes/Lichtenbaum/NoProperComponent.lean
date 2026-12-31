/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Lichtenbaum/NoProperComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedDelta
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.SubobjectChains
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Preliminaries.MoreOnAlgebra.DerivedLinear
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.NumericalIntersectionLeadingTerm

/-!
# Top cohomology vanishes when no top-dimensional component is proper

Let `X` be a separated scheme of finite type over a field `k` with `dim X = d`. This file proves
the implication (3) ⇒ (1) of [Stacks, Tag 0G5F] — if no irreducible component of `X` of dimension
`d` is proper over `k`, then `H^d(X, F) = 0` for every coherent `F` — from
[Stacks, Tag 0G5E], taken here as a hypothesis and discharged where the theorem is assembled.

The argument is the source's. By the dévissage of
`DCAG.Duality.Lichtenbaum.isZero_rightDerived_of_forall_integral_ideal` it suffices to show
`H^d(Z, 𝓘) = 0` for an integral closed subscheme `i : Z ⟶ X` and a nonzero coherent ideal
`𝓘 ⊆ 𝒪_Z`. `Z` is a variety over `k`; were `H^d(Z, 𝓘)` nonzero, [Stacks, Tag 0G5E] would give
`dim Z ≥ d`, hence `dim Z = d` since `dim Z ≤ dim X`, and `Z` proper over `k`. An integral closed
subset of `X` of the full dimension `d` is an irreducible component, and `Z` is the reduced
induced closed subscheme on it, so that component would be proper over `k`.

## Main results

* `DCAG.Duality.Lichtenbaum.exists_topologicalKrullDim_eq_natCast`: a nonempty scheme of
  finite type over a field has a natural number as its dimension.

## Implementation notes

An irreducible component `X' ⊆ X` is viewed, as in the source, as an integral closed subscheme
through its reduced induced structure `(Scheme.IdealSheafData.vanishingIdeal X').subscheme`.

## References

* [Stacks Project, Tag 0G5F](https://stacks.math.columbia.edu/tag/0G5F)
* [Stacks Project, Tag 0G5E](https://stacks.math.columbia.edu/tag/0G5E)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.Duality.Lichtenbaum

/-- **The dimension of a nonempty scheme of finite type over a field is a natural number.** -/
theorem exists_topologicalKrullDim_eq_natCast (k : Type u) [Field k] {X : Scheme.{u}}
    [Nonempty X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ d : ℕ, topologicalKrullDim X = d := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have htop := topologicalKrullDim_ne_top_of_locallyOfFiniteType k f
  obtain ⟨x⟩ := ‹Nonempty X›
  have : Nonempty (IrreducibleCloseds X) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hbot : topologicalKrullDim X ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr inferInstance
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp
    (show e ≠ ⊤ by rintro rfl; exact htop he.symm)
  exact ⟨d, he.symm⟩

end DCAG.Duality.Lichtenbaum
