/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/GlobalCohomologyOnALargeSite.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/SmallSiteAbelianInstances.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; reduced to the
declarations that this library needs; general lemmas of other files instead of repeated ones;
docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Colimits, derived functors and equivalences of categories

The canonical morphism `colim (G ∘ F) ⟶ G (colim F)` is an isomorphism for a right derived functor
`G` if it is one after equivalences of the source and of the target. So the statement that
cohomology commutes with a colimit passes from a site to a dense subsite.

## Main results

* `DCAG.Cohomology.ColimitsOfCohomology.isIso_colimit_post_rightDerived_of_equivalences`: the
  statement for equivalences.
* `isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite` in the same namespace: the
  statement for a dense subsite.

## References

* [Stacks Project, Tag 0GN3](https://stacks.math.columbia.edu/tag/0GN3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.ColimitsOfCohomology

/-! ### Abelian sheaves on a small site -/

section Small

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The category of abelian sheaves on a small site has enough injectives. -/
@[sga "4 I 7.13" "special case", sga "4½ Arcata 1.6.3" "special case"]
theorem enoughInjectives_sheaf_ab : EnoughInjectives (Sheaf J Ab.{u}) :=
  IsGrothendieckAbelian.enoughInjectives

/-- The global sections of abelian sheaves on a small site are an additive functor. -/
theorem additive_globalSections_ab : (Sheaf.Γ J Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

end Small

/-! ### The canonical morphism of a colimit -/

/-- The canonical morphism of a colimit for a composition `H ⋙ G` is an isomorphism if those for `H`
and `G` are. -/
lemma isIso_colimit_post_of_equivalence_comp {I A B D : Type*} [Category* I] [Category* A]
    [Category* B] [Category* D] (F : I ⥤ A) (e : A ≌ B) (G : B ⥤ D) [HasColimitsOfShape I B]
    [HasColimitsOfShape I D] [HasColimit F] [HasColimit (F ⋙ e.functor)]
    [HasColimit ((F ⋙ e.functor) ⋙ G)] [IsIso (colimit.post F e.functor)]
    [IsIso (colimit.post (F ⋙ e.functor) G)] :
    IsIso (colimit.post F (e.functor ⋙ G)) := by
  rw [← colimit.post_post F e.functor G]
  infer_instance

/-- The canonical morphism of a colimit is an isomorphism if it is one after an equivalence of the
index categories. -/
lemma isIso_colimit_post_of_equivalence_reindex {I J A D : Type*} [Category* I] [Category* J]
    [Category* A] [Category* D] (e : I ≌ J) (F : J ⥤ A) (G : A ⥤ D) [HasColimit F]
    [HasColimit (e.functor ⋙ F)] [HasColimit (F ⋙ G)] [HasColimit ((e.functor ⋙ F) ⋙ G)]
    [IsIso (colimit.post (e.functor ⋙ F) G)] :
    IsIso (colimit.post F G) := by
  have h : colimit.post F G = inv (colimit.pre (F ⋙ G) e.functor) ≫
      colimit.post (e.functor ⋙ F) G ≫ G.map (colimit.pre F e.functor) := by
    rw [colimit.pre_post, IsIso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- Let `G : A ⥤ D` and `G' : A' ⥤ D'` be functors that agree under equivalences `A ≌ A'` and
`D ≌ D'`. If the canonical morphism of a colimit is an isomorphism for a right derived functor of
`G`, then it is one for that of `G'`. -/
lemma isIso_colimit_post_rightDerived_of_equivalences {I A A' D D' : Type*} [Category* I]
    [Category* A] [Category* A'] [Category* D] [Category* D'] [Abelian A] [Abelian A'] [Abelian D]
    [Abelian D'] [HasInjectiveResolutions A] [HasInjectiveResolutions A'] [HasColimitsOfShape I A]
    [HasColimitsOfShape I A'] [HasColimitsOfShape I D] [HasColimitsOfShape I D'] (eA : A ≌ A')
    (eD : D ≌ D') (G : A ⥤ D) (G' : A' ⥤ D') [G.Additive] [G'.Additive]
    (α : eA.functor ⋙ G' ≅ G ⋙ eD.functor) (p : ℕ) (F : I ⥤ A')
    (hF : IsIso (colimit.post (F ⋙ eA.symm.functor) (G.rightDerived p))) :
    IsIso (colimit.post F (G'.rightDerived p)) := by
  have : eD.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : eA.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  let β : G' ≅ eA.symm.functor ⋙ G ⋙ eD.functor :=
    (Functor.leftUnitor G').symm ≪≫ Functor.isoWhiskerRight eA.counitIso.symm G' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eA.symm.functor α
  let γ : G'.rightDerived p ≅ eA.symm.functor ⋙ G.rightDerived p ⋙ eD.functor :=
    DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso β p ≪≫
      DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso eA.symm.functor
        (G ⋙ eD.functor) p ≪≫
      Functor.isoWhiskerLeft eA.symm.functor (G.rightDerivedCompIso eD.functor p)
  have : IsIso (colimit.post (F ⋙ eA.symm.functor) (G.rightDerived p ⋙ eD.functor)) := by
    rw [← colimit.post_post]
    infer_instance
  have := isIso_colimit_post_of_equivalence_comp F eA.symm (G.rightDerived p ⋙ eD.functor)
  exact Limits.isIso_colimit_post_of_natIso F γ

/-! ### Dense subsites -/

section DenseSubsite

variable {C D : Type*} [Category* C] [Category* D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) (A : Type*) [Category* A] [G.IsDenseSubsite J K]
  [∀ X, HasLimitsOfShape (StructuredArrow X G.op) A]

/-- The restriction of sheaves to a dense subsite commutes with global sections. -/
def denseSubsiteGlobalSectionsIso [HasWeakSheafify J A] [HasWeakSheafify K A]
    [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A] :
    G.sheafPushforwardContinuous A J K ⋙ Sheaf.Γ J A ≅ Sheaf.Γ K A := by
  let R := G.sheafPushforwardContinuous A J K
  let e := R.asEquivalence
  let W := (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj G.op
  let c : Functor.const Dᵒᵖ ⋙ W ≅ Functor.const Cᵒᵖ := Iso.refl _
  let a : constantSheaf K A ⋙ R ≅ constantSheaf J A :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Functor.const Dᵒᵖ)
        (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility J K G A).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight c _
  let b : Sheaf.Γ J A ≅ e.inverse ⋙ Sheaf.Γ K A :=
    (constantSheafΓAdj J A).rightAdjointUniq
      (((constantSheafΓAdj K A).comp e.toAdjunction).ofNatIsoLeft a)
  exact Functor.isoWhiskerLeft R b ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm _ ≪≫ Functor.leftUnitor _

/-- If the cohomology of a site commutes with a colimit of sheaves, then so does the cohomology of a
dense subsite with the colimit of the restricted sheaves. -/
lemma isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite [Abelian A]
    [HasSheafify J A] [HasSheafify K A] [HasGlobalSectionsFunctor J A]
    [HasGlobalSectionsFunctor K A] [HasInjectiveResolutions (Sheaf J A)]
    [HasInjectiveResolutions (Sheaf K A)] [(Sheaf.Γ J A).Additive] [(Sheaf.Γ K A).Additive]
    {I : Type*} [Category* I] [HasColimitsOfShape I A] [HasColimitsOfShape I (Sheaf J A)]
    [HasColimitsOfShape I (Sheaf K A)] (p : ℕ) (F : I ⥤ Sheaf J A)
    (hF : IsIso (colimit.post
      (F ⋙ (G.sheafPushforwardContinuous A J K).asEquivalence.symm.functor)
      ((Sheaf.Γ K A).rightDerived p))) :
    IsIso (colimit.post F ((Sheaf.Γ J A).rightDerived p)) :=
  isIso_colimit_post_rightDerived_of_equivalences
    (G.sheafPushforwardContinuous A J K).asEquivalence CategoryTheory.Equivalence.refl
    (Sheaf.Γ K A) (Sheaf.Γ J A)
    (denseSubsiteGlobalSectionsIso J K G A ≪≫ (Functor.rightUnitor _).symm) p F hF

end DenseSubsite

end DCAG.Cohomology.ColimitsOfCohomology

end
