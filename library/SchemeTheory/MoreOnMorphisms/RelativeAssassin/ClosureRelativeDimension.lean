/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/ClosureRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FlatFibreSpecialization
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Bounded

/-!
# Local dimension of schemes over a field

## Main results

* `DCAG.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt`: the local dimension of a scheme
  locally of finite type over a field is a natural number.

## References

* [Stacks Project, Tag 0GSJ](0GSJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.RelativeAssassin

/-- The local dimension at a point of a scheme locally of finite type over a field is a natural
number. -/
public theorem exists_nat_eq_topologicalKrullDimAt
    (Z : Scheme.{u}) (k : Type u) [Field k]
    (g : Z ⟶ Spec (.of k)) [LocallyOfFiniteType g] (z : Z) :
    ∃ n : ℕ, topologicalKrullDimAt Z z = (n : WithBot ℕ∞) := by
  obtain ⟨n, hn⟩ := exists_topologicalKrullDimAt_le Z k g z
  have hne := topologicalKrullDimAt_ne_bot z
  generalize hd : topologicalKrullDimAt Z z = d at hne hn
  cases d with
  | bot => exact (hne rfl).elim
  | coe d =>
    have hle : d ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp (by simpa [hd] using hn)
    lift d to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle
    exact ⟨d, rfl⟩

add_to_stacks 0GSJ "part (1)"
  DCAG.RelativeAssassin.mem_relativeAssassin_of_isGenericPoint_fibre_closure

end DCAG.RelativeAssassin
