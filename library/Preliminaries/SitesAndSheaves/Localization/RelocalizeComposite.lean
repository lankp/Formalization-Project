/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict

/-!
# Relocalizing twice (Stacks 03EH)

Let `b : A' ⟶ A` and `a : A ⟶ X` be morphisms of a category `C`. Stacks 03EH records that the
localization functors compose, `j_{A'!} = j_{A!} ∘ j_!`; at the level of presheaves the two
functors `CategoryTheory.OverShriek.relocalizePresheafFunctor` attached to `b` and to `a`
compose to the one attached to `b ≫ a`, because a section of `Λ_a (Λ_b F)` over `W` is a
factorization `χ : W.left ⟶ A` of the structure morphism of `W` together with a factorization
`ψ : W.left ⟶ A'` of `χ` and a section of `F` over `(W.left, ψ)` — and `χ` is determined by `ψ`.

The same computation identifies `Λ_a` of the representable presheaf of `(A' ⟶ A)` with the
representable presheaf of `(A' ⟶ X)`, and under both identifications the two structural
morphisms `CategoryTheory.OverShriek.relocalizeToYoneda` agree.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeCompIso`: relocalizing along `b` and then along `a` is
  relocalizing along `b ≫ a`.

## Implementation notes

Both comparisons are built from the explicit description of a section of a relocalization as a
`CategoryTheory.OverShriek.relocalizeMk`, so that the two structural morphisms agree by `rfl`
once the comparisons are in place.

The two round trips need the factorization carried by a section to be substituted for the
factorization recorded one level up. That substitution is not available by `subst`: the
factorization occurs in the *type* of the section it is read off, so the occurs check fails. The
sections of a relocalization are a subtype of a sigma type whose ambient type does not depend on
the factorization, so `Sigma.subtype_ext` performs the substitution instead; for the
representable comparison, where the second component is a morphism of a slice rather than a
subtype, `CategoryTheory.OverShriek.overSlice_sigma_ext` does it with the factorization
generalized first.

## References

* [Stacks Project, Tag 03EH](https://stacks.math.columbia.edu/tag/03EH)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X A A' : C} (b : A' ⟶ A) (a : A ⟶ X)

/-- **Relocalizing along `b` and then along `a` is relocalizing along `b ≫ a`.** A section of
`Λ_a (Λ_b F)` over `W` carries a factorization of the structure morphism of `W` through `A` and a
factorization of *that* through `A'`; the first is the second followed by `b`, so the section is
determined by the factorization through `A'` and the section of `F` it carries. -/
def relocalizeCompIso (F : (Over A')ᵒᵖ ⥤ Type v) :
    (relocalizePresheafFunctor a).obj ((relocalizePresheafFunctor b).obj F) ≅
      (relocalizePresheafFunctor (b ≫ a)).obj F :=
  NatIso.ofComponents (fun W => Equiv.toIso
    { toFun := fun x =>
        relocalizeMk (W := W) (b ≫ a) F x.1.2.1.1 x.1.2.1.2 (by
          have hy : x.1.2.1.1 ≫ b = x.1.1 := relocalizeFactors b F x.1.2
          have hz : x.1.1 ≫ a = (unop W).hom :=
            relocalizeFactors a ((relocalizePresheafFunctor b).obj F) x
          rw [← Category.assoc, hy]
          exact hz)
      invFun := fun y =>
        relocalizeMk (W := W) a ((relocalizePresheafFunctor b).obj F) (y.1.1 ≫ b)
          (relocalizeMk (W := op (Over.mk (y.1.1 ≫ b))) b F y.1.1 y.1.2 rfl) (by
            have hy : y.1.1 ≫ b ≫ a = (unop W).hom := relocalizeFactors (b ≫ a) F y
            rw [Category.assoc]
            exact hy)
      left_inv := by
        intro x
        have hw : x.1.2.1.1 ≫ b = x.1.1 := relocalizeFactors b F x.1.2
        apply Subtype.ext
        refine Sigma.subtype_ext (x₀ := ⟨x.1.2.1.1 ≫ b, ⟨x.1.2.1, rfl⟩⟩) (x₁ := x.1) hw ?_
        rfl
      right_inv := fun _ => rfl })
    (by intro W W' f; ext x; rfl)

end CategoryTheory.OverShriek

end
