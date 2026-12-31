/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/KernelPair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.QuotientSheaf.PullbackSquare

/-!
# The relation is the kernel pair of the projection onto its quotient

Let `j : R ⟶ U ×_S U` be an equivalence relation of schemes over `S` and let `F : C ⥤ Over S`
present a site of `S`-schemes.  Then `R` is the kernel pair of the projection of `U` onto the
quotient: the square formed by the target and the source of `j` and by two copies of that
projection is Cartesian, both for the quotient presheaf and — as soon as the functors of points
of `R` and of `U` are sheaves — for the quotient sheaf.

## Main results

* `DCAG.Groupoids.isPullback_toQuotientPresheaf_self` for the quotient presheaf, with no
  sheaf hypothesis.
* `DCAG.Groupoids.isPullback_toQuotientSheaf_self` for the quotient sheaf.

## References

* [Stacks Project, Tag 03C5](https://stacks.math.columbia.edu/tag/03C5)
* [Stacks Project, Tag 07S3](https://stacks.math.columbia.edu/tag/07S3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- The relation is the kernel pair of the projection onto the quotient presheaf. For an
equivalence relation `j : R ⟶ U ×_S U` over `S`, the square formed by the target and the source
of `j` and by two copies of the projection of the functor of points of `U` onto the quotient
presheaf is Cartesian.  No sheaf hypothesis is needed. -/
@[sga "3 IV 4.4.9" "special case"]
theorem isPullback_toQuotientPresheaf_self (F : C ⥤ Over S) {R U : Over S}
    (j : PreRelation R U) [IsEquivalenceRelation j.target j.source] :
    IsPullback (targetMap F j) (sourceMap F j) (toQuotientPresheaf F j)
      (toQuotientPresheaf F j) := by
  obtain ⟨_, hj⟩ := (isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).1 inferInstance
  refine IsPullback.of_forall_isPullback_app fun X ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨congr_app (coequalizer.condition (sourceMap F j) (targetMap F j)).symm X,
      fun x y ⟨h₁, h₂⟩ ↦ ?_, fun a b hab ↦
        (toQuotientPresheaf_apply_eq_iff_related F j hj X.unop a b).1 hab⟩
  refine (cancel_mono j).1 (prod.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc]
    exact h₁
  · rw [Category.assoc, Category.assoc]
    exact h₂

/-- The relation is the kernel pair of the projection onto the quotient sheaf. For an
equivalence relation `j : R ⟶ U ×_S U` over `S` whose functors of points of `R` and of `U` are
sheaves, the square formed by the target and the source of `j` and by two copies of the
projection of the functor of points of `U` onto the quotient sheaf is Cartesian. -/
@[sga "3 IV 4.4.9" "partial"]
theorem isPullback_toQuotientSheaf_self (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) {R U : Over S} (j : PreRelation R U)
    [IsEquivalenceRelation j.target j.source] (hR : Presheaf.IsSheaf J (points F R))
    (hU : Presheaf.IsSheaf J (points F U)) :
    IsPullback (targetMap F j) (sourceMap F j) (toQuotientSheaf J F j)
      (toQuotientSheaf J F j) := by
  have := isIso_toSheafify J hU
  refine (isPullback_comp_toSheafify J (isPullback_toQuotientPresheaf_self F j) hR hU).of_iso
    (Iso.refl _) (asIso (toSheafify J (points F U))).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← toSheafify_naturality_assoc]
  · simp
  · exact (Iso.eq_inv_comp (asIso (toSheafify J (points F U)))).2
      (by simp)
  · simp

end DCAG.Groupoids

end
