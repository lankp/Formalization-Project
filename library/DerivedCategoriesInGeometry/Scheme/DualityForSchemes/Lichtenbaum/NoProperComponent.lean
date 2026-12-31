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
# The dimension of a scheme of finite type over a field

## Main results

* `DCAG.Duality.Lichtenbaum.exists_topologicalKrullDim_eq_natCast`: the dimension of a nonempty
  scheme of finite type over a field is a natural number.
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
