/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/ImmersionIntoQuotientStackSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces

/-!
# The range of a monomorphism from an algebraic space

Let `p : F ⟶ G` be a monomorphism of presheaves on the big fppf site of a scheme, with `F` an
algebraic space.  Its range is an algebraic space, and the inclusion of the range has every property
of representable morphisms that `p` has.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_range_of_mono`: the range is an algebraic space.
* `AlgebraicGeometry.Space.prop_range_ι_of_mono`: the inclusion of the range has the properties of
  `p`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The range of a monomorphism from an algebraic space to a presheaf is an algebraic space. -/
theorem isAlgebraicSpace_range_of_mono (p : F ⟶ G) [Mono p]
    (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B S hS (Subfunctor.range p).toFunctor :=
  isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange p)) hF

/-- The inclusion of the range of a monomorphism `p` of presheaves has every property of
representable morphisms that `p` has. -/
theorem prop_range_ι_of_mono (Pr : MorphismProperty Scheme.{u}) (p : F ⟶ G) [Mono p]
    (hp : (MorphismProperty.presheaf (MorphismProperty.inverseImage Pr
      (BigFppfOver.toScheme B S hS))) p) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage Pr
      (BigFppfOver.toScheme B S hS))) (Subfunctor.range p).ι := by
  have h : (asIso (Subfunctor.toRange p)).inv ≫ p = (Subfunctor.range p).ι :=
    (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι p).symm
  exact h ▸ MorphismProperty.RespectsIso.precomp _ (asIso (Subfunctor.toRange p)).inv p hp

end AlgebraicGeometry.Space

end
