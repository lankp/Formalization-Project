/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafEquality

/-!
# Quotient sheaves of a restricted pre-equivalence relation

Let `j : R ⟶ U ×_S U` be a pre-equivalence relation over `S` and `g : U' ⟶ U` a morphism of
`S`-schemes, and let `j'` be the restriction of `j` along `g`. The second projection of the
pullback defining the restriction is a morphism of pre-relations from `j'` to `j` over `g`,
so it induces a map `U'/R' ⟶ U/R` of quotient sheaves. That map is always injective, and it
is an isomorphism as soon as `g` induces a local surjection on functors of points.

## Main definitions

* `DCAG.Groupoids.restrictQuotientSheafMap` is the induced map `U'/R' ⟶ U/R`.

## Main results

* `DCAG.Groupoids.restrictQuotientSheafMap_mono` is injectivity.
* `DCAG.Groupoids.restrictQuotientSheafMap_isIso` is bijectivity under local
  surjectivity of `g` on functors of points.

## References

* [Stacks Project, Tag 045Z](https://stacks.math.columbia.edu/tag/045Z)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.Groupoids

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]
variable (J : GrothendieckTopology C) [HasSheafify J (Type u)]
variable (F : C ⥤ Over S) {R U U' : Over S}
variable (j : PreRelation R U) (g : U' ⟶ U)

/-- The map of quotient sheaves induced by restricting a pre-relation along `g`. -/
noncomputable def restrictQuotientSheafMap :
    quotientSheaf J F (AlgebraicGeometry.PreRelation.restrict j g) ⟶ quotientSheaf J F j :=
  quotientSheafMap J F (AlgebraicGeometry.PreRelation.restrict j g) j
    (pullback.snd (prod.map g g) j) g (restrict_pullback_snd_source j g)
    (restrict_pullback_snd_target j g)

/-- **Stacks 045Z, injectivity.** Restricting a pre-equivalence relation induces an injective
map `U'/R' ⟶ U/R` of quotient sheaves. -/
@[stacks 045Z "injectivity", sga "3 IV 4.4.10" "Monomorphism clause"]
theorem restrictQuotientSheafMap_mono (hj : IsPreEquivalenceRelation j) :
    Mono (restrictQuotientSheafMap J F j g) := by
  let m := quotientPresheafMap F (AlgebraicGeometry.PreRelation.restrict j g) j _ g
    (restrict_pullback_snd_source j g) (restrict_pullback_snd_target j g)
  have hm (X : Cᵒᵖ) : Mono (m.app X) := by
    refine (mono_iff_injective _).2 fun x y hxy ↦ ?_
    obtain ⟨a, rfl⟩ := quotientProjection_surjective F _ X x
    obtain ⟨b, rfl⟩ := quotientProjection_surjective F _ X y
    have hfac (c : F.obj X.unop ⟶ U') : m.app X ((toQuotientPresheaf F _).app X c) =
        (toQuotientPresheaf F j).app X (c ≫ g) :=
      congrArg (fun k ↦ k.app X c) (toQuotientPresheaf_comp_quotientPresheafMap F _ j _ g _ _)
    obtain ⟨r, ht, hs⟩ := (toQuotientPresheaf_apply_eq_iff_related F j hj X.unop _ _).1
      ((hfac a).symm.trans (hxy.trans (hfac b)))
    refine (toQuotientPresheaf_apply_eq_iff_related F _
      (AlgebraicGeometry.PreRelation.isPreEquivalenceRelation_restrict j g hj) X.unop a b).2
      ⟨pullback.lift (prod.lift a b) r (prod.hom_ext ?_ ?_), ?_, ?_⟩
    · simpa using ht.symm
    · simpa using hs.symm
    · rw [← Category.assoc, pullback.lift_fst, prod.lift_fst]
    · rw [← Category.assoc, pullback.lift_fst, prod.lift_snd]
  have : Mono m := NatTrans.mono_of_mono_app m
  exact inferInstanceAs (Mono ((presheafToSheaf J (Type u)).map m))

/-- **Stacks 045Z, bijectivity.** If `g` induces a local surjection on restricted functors of
points, then the induced map `U'/R' ⟶ U/R` of quotient sheaves is an isomorphism. -/
@[stacks 045Z "isomorphism under surjectivity"]
theorem restrictQuotientSheafMap_isIso (hj : IsPreEquivalenceRelation j)
    (hg : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map g))) :
    IsIso (restrictQuotientSheafMap J F j g) := by
  have := isLocallySurjective_toQuotientSheaf J F j
  have : Presheaf.IsLocallySurjective J (restrictQuotientSheafMap J F j g).hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (toQuotientSheaf_comp_quotientSheafMap J F _ j _ g (restrict_pullback_snd_source j g)
        (restrict_pullback_snd_target j g))
  have : Epi (restrictQuotientSheafMap J F j g) := (Sheaf.isLocallySurjective_iff_epi _).1 this
  have := restrictQuotientSheafMap_mono J F j g hj
  exact isIso_of_mono_of_epi _

end DCAG.Groupoids

end
