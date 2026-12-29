/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/QuotientPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# Limit preservation for the quotient presheaf of a pre-relation

The quotient presheaf of a pre-relation is limit preserving as soon as the functors of points
of the two schemes carrying the relation are. The quotient presheaf is their objectwise
coequalizer, and a coequalizer of presheaves of sets sends a cone to a colimit cocone as soon
as its two constituents do.

## Main results

* `DCAG.Groupoids.limitPreserving_of_isColimit_cofork`: a presheaf which is objectwise a
  coequalizer of two limit-preserving presheaves is limit preserving.

## Implementation notes

The argument is the universal property of a coequalizer of presheaves of sets, which is
computed objectwise; neither filteredness nor affineness of the tested system is used, only
the two colimit descriptions supplied by the hypotheses.

## References

* [Stacks Project, Tag 049J](https://stacks.math.columbia.edu/tag/049J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v v' w w'

namespace DCAG.Groupoids

/-- A presheaf of sets which is objectwise a coequalizer of two presheaves sends the opposite of
a cone to a colimit cocone as soon as both of those presheaves do. -/
private theorem nonempty_isColimit_mapCocone_of_isColimit_cofork
    {C : Type v} [Category.{v'} C] {A B P : Cᵒᵖ ⥤ Type u}
    (s t : A ⟶ B) (p : B ⟶ P)
    (hw : ∀ X : Cᵒᵖ, s.app X ≫ p.app X = t.app X ≫ p.app X)
    (hp : ∀ X : Cᵒᵖ, Nonempty (IsColimit (Cofork.ofπ (p.app X) (hw X))))
    {I : Type w} [Category.{w'} I] (D : I ⥤ C) (c : Cone D)
    (hA : IsColimit (A.mapCocone c.op)) (hB : IsColimit (B.mapCocone c.op)) :
    Nonempty (IsColimit (P.mapCocone c.op)) := by
  refine ⟨IsColimit.ofExistsUnique fun E => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : B.obj c.op.pt ⟶ E.pt,
      ∀ i, B.map (c.op.ι.app i) ≫ k = p.app (D.op.obj i) ≫ E.ι.app i :=
    ⟨hB.desc ((Cocone.precompose (D.op.whiskerLeft p)).obj E),
      fun i => hB.fac ((Cocone.precompose (D.op.whiskerLeft p)).obj E) i⟩
  have hst : s.app c.op.pt ≫ k = t.app c.op.pt ≫ k := by
    refine hA.hom_ext fun i => ?_
    have key : ∀ α : A ⟶ B, (A.mapCocone c.op).ι.app i ≫ α.app c.op.pt ≫ k =
        (α.app (D.op.obj i) ≫ p.app (D.op.obj i)) ≫ E.ι.app i := by
      intro α
      dsimp only [Functor.mapCocone_ι_app]
      rw [← Category.assoc, α.naturality, Category.assoc, hk i, ← Category.assoc]
    rw [key s, key t, hw]
  have hl : p.app c.op.pt ≫ Cofork.IsColimit.desc (hp c.op.pt).some k hst = k :=
    Cofork.IsColimit.π_desc' _ k hst
  refine ⟨Cofork.IsColimit.desc (hp c.op.pt).some k hst, fun i => ?_, fun m hm => ?_⟩
  · refine Cofork.IsColimit.hom_ext (hp (D.op.obj i)).some ?_
    dsimp only [Cofork.π_ofπ, Functor.mapCocone_ι_app]
    rw [← Category.assoc, ← p.naturality, Category.assoc, hl, hk i]
  · have hm' : ∀ i, P.map (c.op.ι.app i) ≫ m = E.ι.app i := hm
    refine Cofork.IsColimit.hom_ext (hp c.op.pt).some ?_
    dsimp only [Cofork.π_ofπ]
    rw [hl]
    refine hB.hom_ext fun i => ?_
    dsimp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, p.naturality, Category.assoc, hm' i, hk i]

/-- A presheaf of sets which is objectwise a coequalizer of two limit-preserving presheaves is
itself limit preserving. -/
theorem limitPreserving_of_isColimit_cofork {C : Type v} [Category.{v'} C] (T : C ⥤ Scheme.{u})
    {A A' P : Cᵒᵖ ⥤ Type u} (s t : A ⟶ A') (p : A' ⟶ P)
    (hw : ∀ X : Cᵒᵖ, s.app X ≫ p.app X = t.app X ≫ p.app X)
    (hp : ∀ X : Cᵒᵖ, Nonempty (IsColimit (Cofork.ofπ (p.app X) (hw X))))
    (hA : LimitPreserving.{u, u, w, w', v} T A)
    (hA' : LimitPreserving.{u, u, w, w', v} T A') :
    LimitPreserving.{u, u, w, w', v} T P := fun I _ _ D c hc hD hC =>
  nonempty_isColimit_mapCocone_of_isColimit_cofork s t p hw hp D c
    (hA I D c hc hD hC).some (hA' I D c hc hD hC).some

end DCAG.Groupoids

end
