/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero

/-!
# Isomorphisms, natural isomorphisms and adjunctions

## Main results

* `DCAG.AffineProjectionFormula.isIso_functor_map_of_natIso`: isomorphic functors send the same
  morphisms to isomorphisms.
* `DCAG.AffineProjectionFormula.isIso_map_unit_of_isIso_counit`: the left adjoint sends the unit to
  an isomorphism where the counit is an isomorphism.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.AffineProjectionFormula

universe u

/-- If two functors are isomorphic and one of them sends `k` to an isomorphism, then so does the
other. -/
theorem isIso_functor_map_of_natIso {C D : Type*} [Category C] [Category D] {P Q : C ⥤ D}
    (θ : P ≅ Q) {H H' : C} (k : H ⟶ H') (h : IsIso (Q.map k)) : IsIso (P.map k) :=
  (NatIso.isIso_map_iff θ k).2 h

/-- If the counit of an adjunction `L ⊣ R` is an isomorphism at `L A`, then `L` sends the unit at
`A` to an isomorphism. -/
theorem isIso_map_unit_of_isIso_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    (h : IsIso (adj.counit.app (L.obj A))) : IsIso (L.map (adj.unit.app A)) := by
  have h₀ : IsIso (L.map (adj.unit.app A) ≫ adj.counit.app (L.obj A)) := by
    rw [adj.left_triangle_components A]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h h₀

end DCAG.AffineProjectionFormula

end
