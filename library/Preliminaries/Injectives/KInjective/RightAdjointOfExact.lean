/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/RightAdjointOfExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.FlatPushforwardPreservesKInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# A right adjoint of an exact functor preserves K-injective complexes

[Stacks, Tag 070G] says that if `v ⊣ u` with `v` exact, then `u`, applied degreewise, carries
K-injective complexes to K-injective complexes. The repository has that statement, as
`rightAdjoint_preserves_isKInjective`, in the module
`Preliminaries.CohomologyOnSites.DerivedSections.FlatPushforwardPreservesKInjectives`
but phrased with the local predicate `IsKInjectiveHomotopyCategory` -- every morphism *in the
homotopy category* out of an acyclic complex is zero -- rather than with Mathlib's class
`CochainComplex.IsKInjective`, which asks that every *chain map* out of an acyclic complex be
null-homotopic. This file identifies the two and restates the tag as an instance-friendly
statement about the class, and specialises it to an exact equivalence.

The identification is formal: `HomotopyCategory.quotient` is full, so every morphism of the
homotopy category is the image of a chain map, and `HomotopyCategory.quotient_map_eq_zero_iff`
says that image vanishes exactly when the chain map is null-homotopic.

The specialisation to an equivalence is what makes the statement usable for transporting the
cohomology theory of a ringed site to abelian sheaves along
`DCAG.Cohomology.ZModSheaf.toSheaf_isEquivalence`: an equivalence is a right adjoint of its own
inverse, and the inverse of an exact equivalence is exact.

## Main results

* `DCAG.Injectives.isKInjectiveHomotopyCategory_iff_isKInjective`: the two formulations of
  K-injectivity agree.

## Implementation notes

The two abelian categories share their universes in the first two statements, as they do in
`rightAdjoint_preserves_isKInjective`, which those statements go through. The specialisation to
an equivalence does not go through it -- it appeals to the adjoint criterion
`CochainComplex.isKInjective_mapHomologicalComplex_of_exact` directly -- and is therefore stated
at independent universes, which is what a transport along an equivalence of categories built on
different universes needs.

## References

* [Stacks Project, Tag 070G](https://stacks.math.columbia.edu/tag/070G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u v₁ v₂ u₁ u₂

namespace DCAG.Injectives

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u} [Category.{v} B] [Abelian B]

/-- The `Hom`-vanishing formulation of K-injectivity agrees with Mathlib's class: the quotient
onto the homotopy category is full, and a chain map becomes zero there exactly when it is
null-homotopic. -/
public lemma isKInjectiveHomotopyCategory_iff_isKInjective (I : CochainComplex A ℤ) :
    IsKInjectiveHomotopyCategory I ↔ I.IsKInjective := by
  refine ⟨fun h ↦ ⟨fun {M} f hM ↦ (HomotopyCategory.quotient_map_eq_zero_iff f).1
    (h M hM ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f))⟩, fun h M hM f ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective f
  exact (HomotopyCategory.quotient_map_eq_zero_iff g).2 (h.nonempty_homotopy_zero g hM)

end DCAG.Injectives

end
