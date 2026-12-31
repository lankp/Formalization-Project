/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/PullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafEquality

/-!
# Cartesian squares of quotient sheaves of equivalence relations

Let `j : R ⟶ U ×_S U` and `j' : R' ⟶ U' ×_S U'` be equivalence relations over `S` and let
`(r, f)` be a morphism from `j` to `j'` whose square on source maps is cartesian. Then the
square formed by the two projections onto the quotients and by `f` is again cartesian: `U` is
the fibre product of `U'` and `U/R` over `U'/R'`.

## Main results

* `DCAG.Groupoids.isPullback_toQuotientPresheaf` is the statement for quotient presheaves.
* `DCAG.Groupoids.isPullback_comp_toSheafify`: sheafifying a cartesian square with two sheaves.
* `DCAG.Groupoids.isPullback_toQuotientSheaf` is the statement for quotient sheaves.

## References

* [Stacks Project, Tag 07S3](https://stacks.math.columbia.edu/tag/07S3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

/-- Over a cartesian square on the source maps of two equivalence relations, two related
`T`-valued points of `U` with the same image in `U'` are equal. -/
private theorem eq_of_rel_of_map_eq {S : Scheme.{u}} {R U R' U' : Over S} (j : PreRelation R U)
    (j' : PreRelation R' U') [IsEquivalenceRelation j.target j.source]
    [IsEquivalenceRelation j'.target j'.source] (r : R ⟶ R') (f : U ⟶ U')
    (hs : r ≫ j'.source = j.source ≫ f) (ht : r ≫ j'.target = j.target ≫ f)
    (hcart : IsPullback r j.source j'.source f) {T : Over S} {a b : T ⟶ U}
    (hrel : j.Rel b a) (hmap : a ≫ f = b ≫ f) : a = b := by
  obtain ⟨q, rfl, rfl⟩ := hrel
  obtain ⟨⟨e⟩⟩ := ‹IsEquivalenceRelation j.target j.source›
  obtain ⟨⟨e'⟩⟩ := ‹IsEquivalenceRelation j'.target j'.source›
  have hq : q = (q ≫ j.source) ≫ e.r := by
    refine hcart.hom_ext (e'.right_cancellation _ _ ?_ ?_) ?_
    · simp only [Category.assoc, ht, reassoc_of% e.reflexivity₁] at hmap ⊢
      exact hmap.symm
    · simp only [Category.assoc, hs, reassoc_of% e.reflexivity₂]
    · simp only [Category.assoc, e.reflexivity₂, Category.comp_id]
  conv_rhs => rw [hq, Category.assoc, e.reflexivity₁, Category.comp_id]

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- A cartesian square on the source maps of two equivalence relations induces a cartesian
square on their quotient presheaves. -/
theorem isPullback_toQuotientPresheaf (F : C ⥤ Over S) {R U R' U' : Over S}
    (j : PreRelation R U) (j' : PreRelation R' U')
    [IsEquivalenceRelation j.target j.source] [IsEquivalenceRelation j'.target j'.source]
    (r : R ⟶ R') (f : U ⟶ U')
    (hs : r ≫ j'.source = j.source ≫ f) (ht : r ≫ j'.target = j.target ≫ f)
    (hcart : IsPullback r j.source j'.source f) :
    IsPullback (toQuotientPresheaf F j) (F.op.whiskerLeft (yoneda.map f))
      (quotientPresheafMap F j j' r f hs ht) (toQuotientPresheaf F j') := by
  have hj : IsPreEquivalenceRelation j :=
    ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp inferInstance).2
  have hj' : IsPreEquivalenceRelation j' :=
    ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j').mp inferInstance).2
  have hcomm := toQuotientPresheaf_comp_quotientPresheafMap F j j' r f hs ht
  refine IsPullback.of_forall_isPullback_app fun X ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨congr_app hcomm X, fun x y ⟨h₁, h₂⟩ ↦ ?_, fun z y hzy ↦ ?_⟩
  · exact eq_of_rel_of_map_eq j j' r f hs ht hcart ((hj _).symm
      ((toQuotientPresheaf_apply_eq_iff_related F j hj X.unop x y).1 h₁)) h₂
  · obtain ⟨b, rfl⟩ := quotientProjection_surjective F j X z
    obtain ⟨r', rfl, hr'⟩ := (hj' _).symm
      ((toQuotientPresheaf_apply_eq_iff_related F j' hj' X.unop (b ≫ f) y).1
        ((congrArg (fun k ↦ k.app X b) hcomm).symm.trans hzy))
    refine ⟨hcart.lift r' b hr' ≫ j.target,
      (toQuotientPresheaf_apply_eq_iff_related F j hj X.unop _ b).2
        ⟨hcart.lift r' b hr', rfl, hcart.lift_snd _ _ _⟩, ?_⟩
    change (hcart.lift r' b hr' ≫ j.target) ≫ f = r' ≫ j'.target
    rw [Category.assoc, ← ht, hcart.lift_fst_assoc]

/-- Sheafification turns a cartesian square of presheaves whose upper left and lower left corners
are sheaves into a cartesian square with these two corners. -/
theorem isPullback_comp_toSheafify (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    {P X Y Z : Cᵒᵖ ⥤ Type u} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (hP : Presheaf.IsSheaf J P) (hY : Presheaf.IsSheaf J Y) :
    IsPullback (fst ≫ toSheafify J X) snd (sheafifyMap J f) (g ≫ toSheafify J Z) := by
  have := isIso_toSheafify J hP
  have := isIso_toSheafify J hY
  refine ((h.map (presheafToSheaf J (Type u))).map (sheafToPresheaf J (Type u))).of_iso
    (asIso (toSheafify J P)).symm (Iso.refl _) (asIso (toSheafify J Y)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact (Iso.eq_inv_comp (asIso (toSheafify J P))).2
      (by simp)
  · exact (Iso.comp_inv_eq (asIso (toSheafify J Y))).2 ((Category.assoc _ _ _).trans
      ((Iso.inv_comp_eq (asIso (toSheafify J P))).2 (toSheafify_naturality J snd))).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Iso.eq_inv_comp (asIso (toSheafify J Y))).2
      (by simp)

/-- A cartesian square on the source maps of two equivalence relations stays cartesian after
passing to quotient sheaves, provided the two functors of points occurring in it are sheaves. -/
theorem isPullback_toQuotientSheaf (J : GrothendieckTopology C) [HasSheafify J (Type u)]
    (F : C ⥤ Over S) {R U R' U' : Over S} (j : PreRelation R U) (j' : PreRelation R' U')
    [IsEquivalenceRelation j.target j.source] [IsEquivalenceRelation j'.target j'.source]
    (r : R ⟶ R') (f : U ⟶ U')
    (hs : r ≫ j'.source = j.source ≫ f) (ht : r ≫ j'.target = j.target ≫ f)
    (hcart : IsPullback r j.source j'.source f)
    (hU : Presheaf.IsSheaf J (points F U)) (hU' : Presheaf.IsSheaf J (points F U')) :
    IsPullback (toQuotientSheaf J F j) (F.op.whiskerLeft (yoneda.map f))
      (quotientSheafMap J F j j' r f hs ht).hom (toQuotientSheaf J F j') :=
  isPullback_comp_toSheafify J (isPullback_toQuotientPresheaf F j j' r f hs ht hcart) hU hU'

end DCAG.Groupoids

end
