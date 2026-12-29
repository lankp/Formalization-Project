/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.AffineClosedUnion.TwistedUnit
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange

/-!
# The projection formula when the module on the target is finite locally free

For a morphism of schemes `f : Z ⟶ X`, a module `𝒢` on `Z` and a module `ℋ` on `X`, the
projection-formula map

`DCAG.AffineProjectionFormula.projectionFormulaMap f 𝒢 ℋ : f_*𝒢 ⊗_{𝒪_X} ℋ ⟶ f_*(𝒢 ⊗_{𝒪_Z} f^*ℋ)`

is an isomorphism as soon as `ℋ` is free of finite rank on each member of an open covering of
`X`, with no hypothesis on `𝒢` and none on `f`. This is the case `q = 0` of [Stacks, Tag 01E8].
Finite local freeness is stated as pointwise data: an isomorphism of `ℋ|_V` with the restriction
of `𝒪_X^{⊕ J}` for a finite `J : Type`.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

universe u

/-! ### Three facts about functors and natural transformations -/

/-- **Naturally isomorphic functors carry the same morphisms to isomorphisms.** -/
theorem isIso_functor_map_of_natIso {C D : Type*} [Category C] [Category D] {P Q : C ⥤ D}
    (θ : P ≅ Q) {H H' : C} (k : H ⟶ H') (h : IsIso (Q.map k)) : IsIso (P.map k) :=
  (NatIso.isIso_map_iff θ k).2 h

/-- **The unit of an adjunction whose counit is invertible becomes invertible under the left
adjoint.** -/
theorem isIso_map_unit_of_isIso_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    (h : IsIso (adj.counit.app (L.obj A))) : IsIso (L.map (adj.unit.app A)) := by
  have h₀ : IsIso (L.map (adj.unit.app A) ≫ adj.counit.app (L.obj A)) := by
    rw [adj.left_triangle_components A]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h h₀

end DCAG.AffineProjectionFormula

end
