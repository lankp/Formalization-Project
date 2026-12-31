/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/UniversallyBoundedFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Universally bounded fibres of a morphism to an algebraic space

A morphism from a scheme to a presheaf on the big fppf site of `S` has *universally bounded fibres*
when one integer bounds the degrees of all its fibres over field-valued points.

## Main definitions

* `AlgebraicGeometry.Space.HasUniversallyBoundedFibers`: the fibres over field-valued points are
  finite schemes of bounded degree

## Main results

* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_baseChange`: the condition is stable under
  relatively representable base change

## Implementation notes

A fibre is a cartesian square of presheaves with representable upper left corner; its degree is the
rank of the finite locally free morphism to the spectrum of the field.

## References

* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 03JN](https://stacks.math.columbia.edu/tag/03JN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism `h_U ⟶ X` has universally bounded fibres if its base change to the spectrum of every
field is represented by a finite scheme and one integer bounds all their degrees ([Stacks, Tag
03JL]). -/
@[stacks 03JL]
abbrev HasUniversallyBoundedFibers (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : BigFppfOver B S hS)
    (f : yoneda.obj U ⟶ X) : Prop :=
  ∃ n : ℤ, ∀ (k : Type u) [Field k] (T : BigFppfOver B S hS),
    ((BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) →
      ∀ ξ : yoneda.obj T ⟶ X,
        ∃ (V : BigFppfOver B S hS) (p : V ⟶ T) (i : yoneda.obj V ⟶ yoneda.obj U) (r : ℕ),
          (r : ℤ) ≤ n ∧
            DCAG.Morphisms.IsFiniteLocallyFreeOfRank
              ((BigFppfOver.toScheme B S hS).map p) r ∧
            IsPullback i (yoneda.map p) f ξ

/-- A relatively representable base change of a morphism `h_U ⟶ X` with universally bounded fibres
is represented by a scheme and has universally bounded fibres ([Stacks, Tag 03JN]). -/
@[stacks 03JN]
theorem hasUniversallyBoundedFibers_baseChange
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : Y ⟶ X) (hg : yoneda.relativelyRepresentable g)
    (U : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X)
    (hf : HasUniversallyBoundedFibers B S hS U f) :
    ∃ (V : BigFppfOver B S hS)
      (i : yoneda.obj V ⟶ yoneda.obj U) (p : yoneda.obj V ⟶ Y),
      IsPullback i p f g ∧ HasUniversallyBoundedFibers B S hS V p := by
  obtain ⟨V, i, p, hp⟩ := hg f
  rcases hf with ⟨n, hf⟩
  refine ⟨V, yoneda.map i, p, hp.flip, n, ?_⟩
  intro k hk T hT ξ
  obtain ⟨W, q, j, r, hbound, ⟨hrank, hq⟩⟩ := hf k T hT (ξ ≫ g)
  refine ⟨W, q, hp.flip.lift j (yoneda.map q ≫ ξ) (by
    simpa [Category.assoc] using hq.w), r, hbound, hrank, ?_⟩
  simpa using hq.of_right' hp.flip

end AlgebraicGeometry.Space

end
