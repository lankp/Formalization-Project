/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Sheafification/LocalRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheafification is locally surjective in every universe

Let `P ⟶ P^#` be the sheafification of a presheaf of sets or of abelian groups on a site. Every
section of `P^#` is, on a covering, the image of a section of `P`. The universe of the values is
independent of the site, and only `HasWeakSheafify` is assumed.

## Main results

* `DCAG.Sheafification.exists_localImage`: the sections of a sheaf of abelian groups that are
  locally in the image of `φ : P ⟶ Q` form a subsheaf through which `φ` factors.
* `DCAG.Sheafification.isLocallySurjective_toSheafify_addCommGrp` and
  `DCAG.Sheafification.isLocallySurjective_toSheafify_type`: `P ⟶ P^#` is locally surjective, for
  presheaves of abelian groups and of sets.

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

/-- The intersection of finitely many covering sieves is a covering sieve. -/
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

/-- A section in the image of `φ` is locally in the image of `φ`. -/
private lemma imageSieve_app_mem {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) {X : Cᵒᵖ} (a : P.obj X) :
    Presheaf.imageSieve φ (φ.app X a) ∈ J X.unop := by
  rw [Presheaf.imageSieve_app]
  exact J.top_mem _

/-- The subgroup of the sections of `Q` over `X` that are locally in the image of `φ : P ⟶ Q`. -/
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

/-- The presheaf of the sections of `Q` that are locally in the image of `φ : P ⟶ Q`. -/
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

/-- The inclusion of `localImage J φ` into `Q`. -/
private def localImageι {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) : localImage J φ ⟶ Q where
  app X := AddCommGrpCat.ofHom (localImageSubgroup J φ X).subtype

/-- The factorization of `φ` through `localImage J φ`. -/
private def toLocalImage {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) : P ⟶ localImage J φ where
  app X := AddCommGrpCat.ofHom
    ((φ.app X).hom.codRestrict (localImageSubgroup J φ X) (imageSieve_app_mem J φ))
  naturality X Y f := by
    ext s
    exact Subtype.ext (NatTrans.naturality_apply φ f s)

/-- The presheaf `localImage J φ` is a sheaf if `Q` is. -/
private lemma localImage_isSheaf {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q)
    (hQ : Presheaf.IsSheaf J Q) : Presheaf.IsSheaf J (localImage J φ) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget Ab)
  change Presheaf.IsSheaf J
    (((Subfunctor.range (Functor.whiskerRight φ (forget Ab))).sheafify J).toFunctor)
  rw [isSheaf_iff_isSheaf_of_type]
  apply Subfunctor.sheafify_isSheaf
  rw [← isSheaf_iff_isSheaf_of_type]
  exact HasSheafCompose.isSheaf (F := forget Ab) Q hQ

/-- For a morphism `φ : P ⟶ Q` to a sheaf of abelian groups there is a subsheaf `R` of `Q` through
which `φ` factors and all of whose sections are locally in the image of `φ`. -/
lemma exists_localImage {P Q : Cᵒᵖ ⥤ Ab.{w}} (φ : P ⟶ Q) (hQ : Presheaf.IsSheaf J Q) :
    ∃ (R : Cᵒᵖ ⥤ Ab.{w}) (_ : Presheaf.IsSheaf J R) (ι : R ⟶ Q) (π : P ⟶ R), Mono ι ∧ π ≫ ι = φ ∧
      ∀ (X : Cᵒᵖ) (s : R.obj X), Presheaf.imageSieve φ (ι.app X s) ∈ J X.unop :=
  have (X : Cᵒᵖ) : Mono ((localImageι J φ).app X) :=
    ConcreteCategory.mono_of_injective _ Subtype.val_injective
  ⟨localImage J φ, localImage_isSheaf J φ hQ, localImageι J φ, toLocalImage J φ,
    NatTrans.mono_of_mono_app _, rfl, fun _ s ↦ s.2⟩

/-- The map from a presheaf of abelian groups to its sheafification is locally surjective. -/
instance isLocallySurjective_toSheafify_addCommGrp [HasWeakSheafify J Ab.{w}]
    (P : Cᵒᵖ ⥤ Ab.{w}) : Presheaf.IsLocallySurjective J (toSheafify J P) where
  imageSieve_mem {U} s := by
    let φ := toSheafify J P
    have hR : Presheaf.IsSheaf J (localImage J φ) :=
      localImage_isSheaf J φ ((presheafToSheaf J Ab).obj P).property
    let l := CategoryTheory.sheafifyLift J (toLocalImage J φ) hR
    have hl : l ≫ localImageι J φ = 𝟙 _ :=
      CategoryTheory.sheafify_hom_ext J _ _ ((presheafToSheaf J Ab).obj P).property
        (congrArg (· ≫ localImageι J φ) (CategoryTheory.toSheafify_sheafifyLift J _ hR))
    have he : (l.app (op U) s).val = s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl (op U)) s
    rw [← he]
    exact (l.app (op U) s).property

/-- The map from a presheaf of sets to its sheafification is locally surjective. -/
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
    have hl : l ≫ R.ι = 𝟙 _ :=
      CategoryTheory.sheafify_hom_ext J _ _ ((presheafToSheaf J (Type w)).obj P).property
        (congrArg (· ≫ R.ι) (CategoryTheory.toSheafify_sheafifyLift J _ hR))
    have he : (l.app (op U) s).val = s :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl (op U)) s
    rw [← he]
    exact (l.app (op U) s).property

end DCAG.Sheafification
