/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafEquality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf

/-!
# Equality in the quotient presheaf of a pre-equivalence relation

Two `T`-valued points of `U` have the same image in the quotient presheaf of a pre-equivalence
relation `j : R ⟶ U ×_S U` exactly when they are the target and the source of a point of `R`.

## Main results

* `DCAG.Groupoids.toQuotientPresheaf_apply_eq_iff_related`: this statement.

## References

* [Stacks Project, Tag 045Y](https://stacks.math.columbia.edu/tag/045Y)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C] (F : C ⥤ Over S) {R U : Over S}
  (j : PreRelation R U)

/-- The presheaf of `T`-valued points of `U` modulo the relation of a pre-equivalence relation. -/
private def relQuotientPresheaf (hj : IsPreEquivalenceRelation j) : Cᵒᵖ ⥤ Type u where
  obj T := Quotient ⟨j.Rel (T := F.obj T.unop), hj _⟩
  map g := ↾Quotient.map (F.map g.unop ≫ ·) fun _ _ ⟨r, hr₁, hr₂⟩ ↦
    ⟨F.map g.unop ≫ r, by rw [Category.assoc, hr₁], by rw [Category.assoc, hr₂]⟩
  map_id T := by
    ext x
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (by simp)
  map_comp g h := by
    ext x
    induction x using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (by simp)

/-- The projection of the functor of points onto its quotient by the relation. -/
private def toRelQuotientPresheaf (hj : IsPreEquivalenceRelation j) :
    points F U ⟶ relQuotientPresheaf F j hj where
  app _ := ↾Quotient.mk _

/-- Equality in the quotient presheaf of a pre-equivalence relation is the induced relation
on points, with no further equivalence closure. -/
@[sga "3 IV 3.1.2" "partial"]
theorem toQuotientPresheaf_apply_eq_iff_related (hj : IsPreEquivalenceRelation j)
    (T : C) (a b : F.obj T ⟶ U) :
    (toQuotientPresheaf F j).app (op T) a = (toQuotientPresheaf F j).app (op T) b ↔
      j.Rel a b := by
  constructor
  · intro h
    have hdesc : sourceMap F j ≫ toRelQuotientPresheaf F j hj =
        targetMap F j ≫ toRelQuotientPresheaf F j hj := by
      ext X r
      exact Quotient.sound ((hj _).symm ⟨r, rfl, rfl⟩)
    have hfac (x : F.obj T ⟶ U) : (coequalizer.desc _ hdesc).app (op T)
        ((toQuotientPresheaf F j).app (op T) x) = Quotient.mk _ x :=
      congrArg (fun k ↦ k.app (op T) x) (coequalizer.π_desc _ hdesc)
    exact Quotient.exact ((hfac a).symm.trans ((congrArg _ h).trans (hfac b)))
  · rintro ⟨q, rfl, rfl⟩
    exact (congrArg (fun k ↦ k.app (op T) q)
      (coequalizer.condition (sourceMap F j) (targetMap F j))).symm

end DCAG.Groupoids

end
