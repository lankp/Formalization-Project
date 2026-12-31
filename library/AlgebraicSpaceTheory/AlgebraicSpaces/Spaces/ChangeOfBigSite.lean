/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.ObjectProperty.Comma
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Algebraic spaces on a larger big fppf site

Let a big fppf site containing `S` be contained in a larger one.  The inverse image of
sheaves of sets takes the sheaf represented by `U` to the sheaf represented by `U`, and algebraic
spaces over `S` to algebraic spaces over `S`.

## Main definitions

* `CategoryTheory.yonedaSheafPullbackIso`: the inverse image of `h_U` along a
  continuous functor `i` of subcanonical sites is `h_{i U}`.

## Main results

* `AlgebraicGeometry.inclusionOver_sheafPushforwardContinuous_isRightAdjoint`: the inverse image
  exists.
* `AlgebraicGeometry.isAlgebraicSpace_sheafPullback`: it preserves algebraic spaces.

## References

* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory

/-- On a subcanonical site, the sheafification of the Yoneda embedding is the Yoneda embedding into
sheaves.  See also [SGA 4, II 4.4.0]. -/
def sheafifyYonedaIso {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
    [J.Subcanonical] [HasWeakSheafify J (Type v₁)] :
    yoneda ⋙ presheafToSheaf J (Type v₁) ≅ J.yoneda :=
  NatIso.ofComponents (fun X ↦
    asIso ((sheafificationAdjunction J (Type v₁)).counit.app (J.yoneda.obj X)))
    (fun f ↦ (sheafificationAdjunction J (Type v₁)).counit.naturality (J.yoneda.map f))

/-- The inverse image along a continuous functor `i` of subcanonical sites takes `h_U` to `h_{i U}`,
naturally in `U`.  See [Stacks, Tag 03FP]. -/
def yonedaSheafPullbackIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₁} D]
    (i : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [i.IsContinuous J K] [J.Subcanonical] [K.Subcanonical]
    [HasWeakSheafify J (Type v₁)] [HasWeakSheafify K (Type v₁)]
    [(i.sheafPushforwardContinuous (Type v₁) J K).IsRightAdjoint] :
    J.yoneda ⋙ i.sheafPullback (Type v₁) J K ≅ i ⋙ K.yoneda :=
  Functor.isoWhiskerRight (sheafifyYonedaIso J).symm _ ≪≫
    i.sheafPullbackYonedaIso J K ≪≫ Functor.isoWhiskerLeft i (sheafifyYonedaIso K)

/-- Let `e : Y ⋙ L ≅ Z`.  If `F` is the coequalizer of `Y s` and `Y t`, `G` that of `Z s` and `Z t`,
and `L` preserves the first, then `L F ≅ G`. -/
def coequalizerIsoOfNatIso {C : Type u₁} [Category.{v₁} C] {A : Type*} {B : Type*}
    [Category A] [Category B] (Y : C ⥤ A) (Z : C ⥤ B) (L : A ⥤ B) (e : Y ⋙ L ≅ Z)
    {R U : C} (s t : R ⟶ U) {F : A} {G : B}
    (q : Y.obj U ⟶ F) (wq : Y.map s ≫ q = Y.map t ≫ q)
    (q' : Z.obj U ⟶ G) (wq' : Z.map s ≫ q' = Z.map t ≫ q')
    (hq : IsColimit (Cofork.ofπ q wq)) (hq' : IsColimit (Cofork.ofπ q' wq'))
    [PreservesColimit (parallelPair (Y.map s) (Y.map t)) L] :
    L.obj F ≅ G := by
  let c : Cofork (Z.map s) (Z.map t) := Cofork.ofπ ((e.app U).inv ≫ L.map q) (by
    have hs := e.inv.naturality_assoc s (L.map q)
    have ht := e.inv.naturality_assoc t (L.map q)
    dsimp at hs ht ⊢
    rw [hs, ht, ← L.map_comp, ← L.map_comp, wq])
  have hc : IsColimit c := Cofork.isColimitOfIsos
    (Cofork.ofπ (L.map q) (by simp only [← L.map_comp, wq]))
    (isColimitCoforkMapOfIsColimit L wq hq) c
    (e.app R) (e.app U) (Iso.refl _) (e.hom.naturality s).symm
    (e.hom.naturality t).symm (by simp [c])
  exact hc.coconePointUniqueUpToIso hq'

/-- If `φ : h_X ⟶ F` is locally surjective and `e : F ≅ h_Y`, then the morphism `X ⟶ Y` that
represents `φ ≫ e` induces a locally surjective morphism of presheaves. -/
theorem Presheaf.isLocallySurjective_yoneda_map_preimage_comp_iso {C : Type u₁}
    [Category.{v₁} C] (J : GrothendieckTopology C) {X Y : C} {F : Cᵒᵖ ⥤ Type v₁}
    (φ : yoneda.obj X ⟶ F) (hφ : Presheaf.IsLocallySurjective J φ) (e : F ≅ yoneda.obj Y) :
    Presheaf.IsLocallySurjective J (yoneda.map (yoneda.preimage (φ ≫ e.hom))) := by
  rw [yoneda.map_preimage]
  infer_instance

/-- If `wU ≫ f = wV ≫ q` for morphisms from `h_W`, then `(w ≫ wU) ≫ f = (w ≫ wV) ≫ q` for every
`w : T ⟶ W`. -/
theorem yoneda_map_comp_fac {C : Type u₁} [Category.{v₁} C] {F : Cᵒᵖ ⥤ Type v₁}
    {U V W T : C} {f : yoneda.obj U ⟶ F} {q : yoneda.obj V ⟶ F} {wU : W ⟶ U} {wV : W ⟶ V}
    (hW : yoneda.map wU ≫ f = yoneda.map wV ≫ q) {w : T ⟶ W} {t : T ⟶ V}
    (hwt : w ≫ wV = t) : yoneda.map (w ≫ wU) ≫ f = yoneda.map t ≫ q := by
  rw [yoneda.map_comp, Category.assoc, hW, ← Category.assoc, ← yoneda.map_comp, hwt]

end CategoryTheory

namespace AlgebraicGeometry

open Space DCAG.Groupoids

section

variable (B : BigFppfSite.{u}) (S : Scheme.{u})

/-- The big fppf site of `S` is essentially small. -/
instance essentiallySmall_overTopologySite (hS : B.Contains S) :
    EssentiallySmall.{u} (Over (base (τ := .fppf) B S hS)) :=
  essentiallySmall_bigFppfOver B S hS

/-- Presheaves of sets on the big fppf site of `S` have a sheafification. -/
instance hasSheafify_overTopology (hS : B.Contains S) :
    HasSheafify (overTopology .fppf B S hS) (Type u) :=
  inferInstanceAs (HasSheafify (BigFppfOver.topology B S hS) (Type u))

/-- The big fppf site of `S` is subcanonical. -/
instance subcanonical_overTopology (hS : B.Contains S) :
    (overTopology .fppf B S hS).Subcanonical :=
  .of_isSheaf_yoneda_obj _ fun X ↦
    (isSheaf_iff_isSheaf_of_type _ _).mp (isAlgebraicSpace_yoneda B S hS X).isSheaf

/-- The form of `essentiallySmall_overTopologySite` that applies to a larger site. -/
instance essentiallySmall_overTopologySite_of_size_lt (hS : S.size < cutoff (τ := .fppf) B) :
    EssentiallySmall.{u} (Over (base (τ := .fppf) B S hS)) :=
  essentiallySmall_overTopologySite B S hS

/-- The form of `hasSheafify_overTopology` that applies to a larger site. -/
instance hasSheafify_overTopology_of_size_lt (hS : S.size < cutoff (τ := .fppf) B) :
    HasSheafify (overTopology .fppf B S hS) (Type u) :=
  hasSheafify_overTopology B S hS

/-- The form of `subcanonical_overTopology` that applies to a larger site. -/
instance subcanonical_overTopology_of_size_lt (hS : S.size < cutoff (τ := .fppf) B) :
    (overTopology .fppf B S hS).Subcanonical :=
  subcanonical_overTopology B S hS

end

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The inclusion of a big fppf site of `S` into a larger one is continuous. -/
instance inclusionOver_isContinuous_overTopology :
    (inclusionOver h S hS).IsContinuous (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS)) :=
  (inclusionOver_isMorphismOfSites (τ := .fppf) B B' h S hS).toIsContinuous

/-- The direct image of sheaves of sets along the inclusion of a big fppf site of `S` into a larger
one has a left adjoint, the inverse image.  See [Stacks, Tag 03FP]. -/
instance inclusionOver_sheafPushforwardContinuous_isRightAdjoint :
    ((inclusionOver h S hS).sheafPushforwardContinuous (Type u) (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS))).IsRightAdjoint := by
  have : ∀ P : (Over (base (τ := .fppf) B S hS))ᵒᵖ ⥤ Type u,
      (inclusionOver h S hS).op.HasPointwiseLeftKanExtension P := fun P X ↦ by
    have : HasColimitsOfShape (CostructuredArrow (inclusionOver h S hS).op X) (Type u) :=
      hasColimitsOfShape_of_essentiallySmall.{u} _ _
    infer_instance
  infer_instance

variable {B B' h S hS} in
/-- Let the algebraic spaces `F` and `G` over `S`, on a big fppf site and on a larger one, have
surjective étale charts by the same scheme `U` of the smaller site with the same kernel pair.  Then
the inverse image of `F` is `G`. -/
theorem nonempty_iso_sheafPullback_of_isPullback
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {G : (BigFppfOver B' S (largerContains h hS))ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B' S (largerContains h hS) G)
    {U R : BigFppfOver B S hS} (s t : R ⟶ U) (q : yoneda.obj U ⟶ F)
    (q' : yoneda.obj ((inclusionOver h S hS).obj U) ⟶ G)
    (hR : IsPullback (yoneda.map s) (yoneda.map t) q q)
    (hR' : IsPullback (yoneda.map ((inclusionOver h S hS).map s))
      (yoneda.map ((inclusionOver h S hS).map t)) q' q')
    (hqs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hqe : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) q)
    (hqs' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS)))) q')
    (hqe' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS)))) q') :
    Nonempty (((inclusionOver h S hS).sheafPullback (Type u)
      (overTopology .fppf B S hS) (overTopology .fppf B' S (largerContains h hS))).obj
        ⟨F, hF.isSheaf⟩ ≅ ⟨G, hG.isSheaf⟩) := by
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let i := inclusionOver h S hS
  obtain ⟨_, _, ⟨hq⟩⟩ := isCoequalizer_of_surjectiveEtale B S hS q s t hR hF hqs hqe
  obtain ⟨_, _, ⟨hq'⟩⟩ := isCoequalizer_of_surjectiveEtale B' S (largerContains h hS) q'
    (i.map s) (i.map t) hR' hG hqs' hqe'
  have : PreservesColimits (i.sheafPullback (Type u) J K) :=
    (i.sheafAdjunctionContinuous (Type u) J K).leftAdjoint_preservesColimits
  exact ⟨coequalizerIsoOfNatIso J.yoneda (i ⋙ K.yoneda) (i.sheafPullback (Type u) J K)
    (yonedaSheafPullbackIso i J K) s t
    (show J.yoneda.obj U ⟶ (⟨F, hF.isSheaf⟩ : Sheaf J (Type u)) from ⟨q⟩) (Sheaf.hom_ext hR.w)
    (show K.yoneda.obj (i.obj U) ⟶ (⟨G, hG.isSheaf⟩ : Sheaf K (Type u)) from ⟨q'⟩)
    (Sheaf.hom_ext hR'.w) hq hq'⟩

/-- The inverse image of an algebraic space over `S` on a larger big fppf site is an algebraic space
over `S`. -/
@[stacks 03FP "part (2)"]
theorem isAlgebraicSpace_sheafPullback (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B' S (largerContains h hS)
      (((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS))).obj ⟨F, hF.isSheaf⟩).obj := by
  let hS' : B'.Contains S := largerContains h hS
  let i := inclusionOver h S hS
  obtain ⟨U, q, hqs, hqe⟩ := hF.exists_atlas
  let s := hqe.rep.fst' q
  let t := hqe.rep.snd q
  have hR : IsPullback (yoneda.map s) (yoneda.map t) q q := hqe.rep.isPullback' q
  have : IsEtaleEquivalenceRelation (relation B S hS t s) :=
    isEtaleEquivalenceRelation_relation B S hS t s
      (isEquivalenceRelation_of_isPullback B S hS q s t hR) (hqe.property q _ t hR)
      (hqe.property q _ s hR.flip)
  have : IsEtaleEquivalenceRelation (relation B' S hS' (i.map t) (i.map s)) :=
    inferInstanceAs (IsEtaleEquivalenceRelation (relation B S hS t s))
  have hQ := isAlgebraicSpace_quotient B' S hS' (i.map t) (i.map s)
  obtain ⟨e⟩ := nonempty_iso_sheafPullback_of_isPullback hF hQ s t q
    (quotientMap B' S hS' (i.map t) (i.map s)) hR
    (quotientMap_isPullback B' S hS' (i.map t) (i.map s)) hqs hqe
    (quotientMap_surjective B' S hS' (i.map t) (i.map s))
    (quotientMap_etale B' S hS' (i.map t) (i.map s))
  exact isAlgebraicSpace_of_iso B' S hS' ((sheafToPresheaf _ (Type u)).mapIso e) hQ

end AlgebraicGeometry
