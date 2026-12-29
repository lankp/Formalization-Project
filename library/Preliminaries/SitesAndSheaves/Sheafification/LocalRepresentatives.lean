/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Sheafification/LocalRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local representatives for sections of a sheafification

Let `(C, J)` be a site. The unit `P ⟶ P^#` of sheafification is locally surjective: every
section of `P^#` over `U` is, locally on `U`, the image of a section of `P`. Mathlib knows this
when the target category satisfies `J.WEqualsLocallyBijective`, or — for set-valued presheaves —
when the sections live in the universe `max u v` fixed by the site. Neither hypothesis is
available when the carrier universe is unrelated to the site, which is the situation in which
constant sheaves on a large site are used, so the two instances are reproved here with
`HasWeakSheafify` as the only hypothesis.

The argument is the usual one, run inside the presheaf category rather than through
sheafification in `Type`: the sections which are locally in the image of `φ : P ⟶ Q` form a
subpresheaf `R ⊆ Q` (a subgroup in each degree, in the abelian case), `R` is a sheaf as soon as
`Q` is, and `P ⟶ R` extends over the sheafification by the universal property. That extension
splits the inclusion `R ⟶ Q`, so `R` is all of `Q` — which says exactly that every section of
`Q` is locally in the image.

From local surjectivity one gets simultaneous representatives for a *finite* tuple of sections:
a finite intersection of covering sieves is covering, so finitely many sections can be
represented over one covering family, and the family may be shrunk to its members that are not
sheaf-theoretically empty without losing the covering property.

## Main results

* `DCAG.Sheafification.isLocallySurjective_toSheafify_addCommGrp` and
  `DCAG.Sheafification.isLocallySurjective_toSheafify_type`: the sheafification unit is
  locally surjective, for abelian-group-valued and set-valued presheaves respectively, with no
  relation assumed between the carrier universe and the site.

## Implementation notes

"Sheaf-theoretically empty" is spelled `(⊥ : Sieve V) ∈ J V`, the empty sieve being a covering
sieve. This avoids assuming the site small, which a characterisation through the localized topos
being trivial would require.

The conclusion is a covering *family* `V i ⟶ U` rather than a covering sieve: a sieve on an
object that is not sheaf-theoretically empty may still contain arrows whose source is, so the
emptiness condition cannot be imposed on a sieve.

`DCAG.Sheafification.exists_cover_representatives` is stated for an arbitrary concrete
category whose carrier universe is independent of the site, so that it applies to both of the
instances above.

## References

* [Stacks Project, Tag 00WK](https://stacks.math.columbia.edu/tag/00WK)
* [Stacks Project, Tag 093S](https://stacks.math.columbia.edu/tag/093S)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.GrothendieckTopology hiding sheafify toSheafify
open Opposite

namespace DCAG.Sheafification

universe v u w v' u' t

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- A finite intersection of covering sieves is a covering sieve. -/
@[sga "4 II 1.1.1"]
lemma finsetInf_covering {U : C} {ι : Type*}
    (t : Finset ι) (S : ι → Sieve U) (hS : ∀ i, S i ∈ J U) :
    (t.inf S) ∈ J U := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      rw [Finset.inf_insert]
      exact J.intersection_covering (hS i) ih

section LocallySurjective

/-- Images of sections of `P` under `φ : P ⟶ Q` are covered by the top sieve. -/
private lemma imageSieve_app_mem {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) {X : Cᵒᵖ} (a : P.obj X) :
    Presheaf.imageSieve φ (φ.app X a) ∈ J X.unop := by
  rw [Presheaf.imageSieve_app]
  exact J.top_mem _

/-- The sections of `Q` which are locally in the image of `φ : P ⟶ Q` form a subgroup in each
degree. -/
private def localImageSubgroup {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) (X : Cᵒᵖ) :
    AddSubgroup (Q.obj X) where
  carrier := {s | Presheaf.imageSieve φ s ∈ J X.unop}
  zero_mem' := by
    simpa using imageSieve_app_mem J φ (0 : P.obj X)
  add_mem' := by
    intro s t hs ht
    apply J.superset_covering _ (J.intersection_covering hs ht)
    rintro Y f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a + b, by simp only [map_add, ha, hb]⟩
  neg_mem' := by
    intro s hs
    apply J.superset_covering _ hs
    rintro Y f ⟨a, ha⟩
    exact ⟨-a, by simp only [map_neg, ha]⟩

/-- The subpresheaf of sections locally in the image of `φ : P ⟶ Q`. -/
private def localImage {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) : Cᵒᵖ ⥤ Ab.{w} where
  obj X := AddCommGrpCat.of (localImageSubgroup J φ X)
  map {X Y} f := AddCommGrpCat.ofHom
    ((Q.map f).hom.restrict (by
      intro s hs
      change Presheaf.imageSieve φ (Q.map f s) ∈ J Y.unop
      rw [← Presheaf.pullback_imageSieve]
      exact J.pullback_stable f.unop hs))
  map_id X := by
    ext x
    change Q.map (𝟙 X) x.val = x.val
    simp
  map_comp f g := by
    ext x
    change Q.map (f ≫ g) x.val = Q.map g (Q.map f x.val)
    simp

/-- The inclusion of the subpresheaf of sections locally in the image. -/
private def localImageι {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) : localImage J φ ⟶ Q where
  app X := AddCommGrpCat.ofHom (localImageSubgroup J φ X).subtype

/-- The factorization of `φ` through the sections locally in its image. -/
private def toLocalImage {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) : P ⟶ localImage J φ where
  app X := AddCommGrpCat.ofHom
    ((φ.app X).hom.codRestrict (localImageSubgroup J φ X) (imageSieve_app_mem J φ))
  naturality X Y f := by
    ext s
    exact Subtype.ext (NatTrans.naturality_apply φ f s)

private lemma localImage_isSheaf {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q)
    (hQ : Presheaf.IsSheaf J Q) : Presheaf.IsSheaf J (localImage J φ) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget Ab)
  change Presheaf.IsSheaf J
    (((Subfunctor.range (Functor.whiskerRight φ (forget Ab))).sheafify J).toFunctor)
  rw [isSheaf_iff_isSheaf_of_type]
  apply Subfunctor.sheafify_isSheaf
  rw [← isSheaf_iff_isSheaf_of_type]
  exact HasSheafCompose.isSheaf (F := forget Ab) Q hQ

/-- Sheafification of abelian presheaves is locally surjective, independently of the
universe of the underlying groups. No set-valued sheafification is needed. -/
instance isLocallySurjective_toSheafify_addCommGrp [HasWeakSheafify J Ab.{w}]
    (P : Cᵒᵖ ⥤ Ab.{w}) : Presheaf.IsLocallySurjective J (toSheafify J P) where
  imageSieve_mem {U} s := by
    let φ := toSheafify J P
    have hR : Presheaf.IsSheaf J (localImage J φ) :=
      localImage_isSheaf J φ ((presheafToSheaf J Ab).obj P).property
    let l := CategoryTheory.sheafifyLift J (toLocalImage J φ) hR
    have hl : l ≫ localImageι J φ = 𝟙 _ := by
      refine CategoryTheory.sheafify_hom_ext J _ _ ((presheafToSheaf J Ab).obj P).property ?_
      rw [← Category.assoc, CategoryTheory.toSheafify_sheafifyLift]
      ext X x
      rfl
    have he : (l.app (op U) s).val = s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl (op U)) s
    rw [← he]
    exact (l.app (op U) s).property

/-- Set-valued sheafification is locally surjective in any carrier universe in which
weak sheafification exists. -/
instance isLocallySurjective_toSheafify_type [HasWeakSheafify J (Type w)]
    (P : Cᵒᵖ ⥤ Type w) : Presheaf.IsLocallySurjective J (toSheafify J P) where
  imageSieve_mem {U} s := by
    let φ := toSheafify J P
    let R := (Subfunctor.range φ).sheafify J
    have hR : Presheaf.IsSheaf J R.toFunctor := by
      rw [isSheaf_iff_isSheaf_of_type]
      exact Subfunctor.sheafify_isSheaf _
        ((isSheaf_iff_isSheaf_of_type J _).mp ((presheafToSheaf J (Type w)).obj P).property)
    let l := CategoryTheory.sheafifyLift J (Subfunctor.toRangeSheafify J φ) hR
    have hl : l ≫ R.ι = 𝟙 _ := by
      refine CategoryTheory.sheafify_hom_ext J _ _ ((presheafToSheaf J (Type w)).obj P).property ?_
      rw [← Category.assoc, CategoryTheory.toSheafify_sheafifyLift]
      ext X x
      rfl
    have he : (l.app (op U) s).val = s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl (op U)) s
    rw [← he]
    exact (l.app (op U) s).property

end LocallySurjective

end DCAG.Sheafification
