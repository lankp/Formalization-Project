/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteAtlas.lean,
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSitePullback.lean and
StacksFrontier/AlgebraicGeometry/Spaces/ChangeOfBigSiteSmallEtale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSiteFullyFaithful
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Charts of an algebraic space on a larger big fppf site

Let a big fppf site containing `S` be contained in a larger one, and let `q : h_U ⟶ F` be a
surjective étale chart of an algebraic space over `S`.  The inverse image of `q` is a surjective
étale chart of the inverse image of `F`, by the same scheme `U` and with the same kernel pair.

## Main definitions

* `AlgebraicGeometry.sheafPullbackChart`: the inverse image of a morphism `h_U ⟶ F`.

## Main results

* `AlgebraicGeometry.inclusionOver_preservesFiniteLimits_sheafPullback`: the inverse image is left
  exact.
* `AlgebraicGeometry.isPullback_sheafPullbackChart`: the kernel pair stays the same.
* `AlgebraicGeometry.presheaf_surjective_and_etale_sheafPullbackChart`: surjective étale charts are
  preserved.
* `AlgebraicGeometry.exists_sheafPullbackChart_eq`: every morphism from a scheme of the smaller site
  to the inverse image of `F` comes from one to `F`.

## References

* [Stacks Project, Tag 00X5](https://stacks.math.columbia.edu/tag/00X5)
* [Stacks Project, Tag 03FP](https://stacks.math.columbia.edu/tag/03FP)
* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u u₁ u₂

namespace CategoryTheory

/-- Let `i : C ⥤ D` be a continuous and representably flat functor between essentially small sites.
Then the inverse image of sheaves of sets along `i` is left exact.  See [Stacks, Tag 00X5]. -/
theorem Functor.preservesFiniteLimits_sheafPullback_of_essentiallySmall {C : Type u₁}
    [Category.{u} C] {D : Type u₂} [Category.{u} D] [EssentiallySmall.{u} C]
    [EssentiallySmall.{u} D] (i : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [i.IsContinuous J K] [RepresentablyFlat i]
    [(i.sheafPushforwardContinuous (Type u) J K).IsRightAdjoint] :
    PreservesFiniteLimits (i.sheafPullback (Type u) J K) := by
  let eC := equivSmallModel.{u} C
  let eD := equivSmallModel.{u} D
  let J₀ := eC.inverse.inducedTopology J
  let K₀ := eD.inverse.inducedTopology K
  let i₀ := eC.inverse ⋙ i ⋙ eD.functor
  have : (i ⋙ eD.functor).IsContinuous J K₀ := Functor.isContinuous_comp _ _ _ K _
  have : i₀.IsContinuous J₀ K₀ := Functor.isContinuous_comp _ _ _ J _
  have : ∀ W : Cᵒᵖ, HasLimitsOfShape (StructuredArrow W eC.inverse.op) (Type u) := fun _ ↦
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  have : ∀ W : (SmallModel.{u} D)ᵒᵖ,
      HasLimitsOfShape (StructuredArrow W eD.functor.op) (Type u) := fun _ ↦
    hasLimitsOfShape_of_essentiallySmall.{u} _ _
  exact Adjunction.preservesFiniteLimits_of_conjugate
    (V := eC.inverse.sheafPushforwardContinuous (Type u) J₀ J)
    (W := eD.functor.sheafPushforwardContinuous (Type u) K K₀)
    (R := i.sheafPushforwardContinuous (Type u) J K) (P₀ := i₀.sheafPullback (Type u) J₀ K₀)
    (Functor.preservesFiniteLimits_sheafPullback i₀ J₀ K₀)
    (i₀.sheafAdjunctionContinuous (Type u) J₀ K₀) (i.sheafAdjunctionContinuous (Type u) J K)

end CategoryTheory

namespace AlgebraicGeometry

variable (B B' : BigFppfSite.{u}) (h : IsContained (τ := .fppf) B B') (S : Scheme.{u})
  (hS : B.Contains S)

/-- The inverse image of sheaves of sets on a larger big fppf site of `S` is left exact. -/
instance inclusionOver_preservesFiniteLimits_sheafPullback :
    PreservesFiniteLimits ((inclusionOver h S hS).sheafPullback (Type u)
      (overTopology .fppf B S hS) (overTopology .fppf B' S (largerContains h hS))) := by
  have : PreservesFiniteLimits (inclusionOver h S hS) :=
    inclusionOver_preservesFiniteLimits (τ := .fppf) B B' h S hS
  have : HasFiniteLimits (siteCategory (τ := .fppf) B) :=
    hasFiniteLimits_siteCategory (τ := .fppf) B
  have : HasFiniteLimits (Over (base (τ := .fppf) B S hS)) := inferInstance
  have : RepresentablyFlat (inclusionOver h S hS) := flat_of_preservesFiniteLimits _
  exact Functor.preservesFiniteLimits_sheafPullback_of_essentiallySmall _ _ _

namespace Space

/-- Let `c : h_U ⟶ X` be a representable and locally surjective morphism of presheaves on the big
fppf site of `S` whose kernel pair is `s, t : R ⟶ U`.  If `t` has a property `P` of morphisms of
schemes that is stable under base change, Zariski local on the target and satisfies fppf descent,
then `c` has `P`. -/
theorem presheaf_of_isLocallySurjective_of_kernelPair {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U R : BigFppfOver B S hS}
    {c : yoneda.obj U ⟶ X} {s t : R ⟶ U}
    (hc : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) c)
    (hrep : yoneda.relativelyRepresentable c)
    (hker : IsPullback (yoneda.map s) (yoneda.map t) c c)
    (hP : P ((BigFppfOver.toScheme B S hS).map t)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf c := by
  have : (P.inverseImage (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine (MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ _).2 fun a g ↦ ?_
  refine presheaf_of_coveringSieve_of_descendsAlong g
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback _ g) hrep)
    (T := Presheaf.imageSieve c (yonedaEquiv g)) (Presheaf.imageSieve_mem _ _ _) ?_
  rintro b p ⟨x, hx⟩
  have hfac : yoneda.map p ≫ g = yoneda.map x ≫ c := yonedaEquiv.injective <| by
    rw [← yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hx.symm
  have hsq := IsPullback.of_hasPullback t x
  exact presheaf_pullback_snd_of_isPullback (hfac ▸ (hsq.map yoneda).paste_horiz hker)
    (MorphismProperty.of_isPullback (hsq.map (BigFppfOver.toScheme B S hS)) hP)

end Space

variable {B B' h S hS}

/-- Let `F` be an algebraic space over `S` and `q : h_U ⟶ F` with `U` in the smaller site.  The
inverse image of `q`, as a morphism from `h_U` on the larger site to the inverse image of `F`. -/
def sheafPullbackChart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {U : BigFppfOver B S hS} (q : yoneda.obj U ⟶ F) :
    yoneda.obj ((inclusionOver h S hS).obj U) ⟶
      (((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS))).obj ⟨F, hF.isSheaf⟩).obj :=
  ((yonedaSheafPullbackIso (inclusionOver h S hS) (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS))).inv.app U ≫
    ((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
      (overTopology .fppf B' S (largerContains h hS))).map
        (⟨q⟩ : (overTopology .fppf B S hS).yoneda.obj U ⟶ ⟨F, hF.isSheaf⟩)).hom

section Chart

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
  (hG : IsAlgebraicSpace B S hS G) {U V R : BigFppfOver B S hS}

/-- The inverse image of a composite with a morphism `f : F ⟶ G`. -/
theorem sheafPullbackChart_comp (p : yoneda.obj U ⟶ F) (f : F ⟶ G) :
    sheafPullbackChart (h := h) hG (p ≫ f) = sheafPullbackChart (h := h) hF p ≫
      (((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS))).map
          (⟨f⟩ : (⟨F, hF.isSheaf⟩ : Sheaf (overTopology .fppf B S hS) (Type u)) ⟶
            ⟨G, hG.isSheaf⟩)).hom := by
  let L := (inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
    (overTopology .fppf B' S (largerContains h hS))
  let e := yonedaSheafPullbackIso (inclusionOver h S hS) (overTopology .fppf B S hS)
    (overTopology .fppf B' S (largerContains h hS))
  let p' : (overTopology .fppf B S hS).yoneda.obj U ⟶ ⟨F, hF.isSheaf⟩ := ⟨p⟩
  let f' : (⟨F, hF.isSheaf⟩ : Sheaf (overTopology .fppf B S hS) (Type u)) ⟶ ⟨G, hG.isSheaf⟩ := ⟨f⟩
  exact congrArg (·.hom) ((congrArg (e.inv.app U ≫ ·) (L.map_comp p' f')).trans
    (Category.assoc _ _ _).symm)

/-- The inverse image of a composite with a morphism of schemes `a : U ⟶ V`. -/
theorem sheafPullbackChart_map_comp (a : U ⟶ V) (q : yoneda.obj V ⟶ F) :
    sheafPullbackChart (h := h) hF (yoneda.map a ≫ q) =
      yoneda.map ((inclusionOver h S hS).map a) ≫ sheafPullbackChart (h := h) hF q := by
  let J := overTopology .fppf B S hS
  let L := (inclusionOver h S hS).sheafPullback (Type u) J
    (overTopology .fppf B' S (largerContains h hS))
  let e := yonedaSheafPullbackIso (inclusionOver h S hS) J
    (overTopology .fppf B' S (largerContains h hS))
  let q' : J.yoneda.obj V ⟶ ⟨F, hF.isSheaf⟩ := ⟨q⟩
  exact congrArg (·.hom) ((congrArg (e.inv.app U ≫ ·) (L.map_comp (J.yoneda.map a) q')).trans
    (e.inv.naturality_assoc a (L.map q')).symm)

/-- Every morphism from a scheme of the smaller site to the inverse image of `F` is the inverse
image of a morphism to `F`. -/
theorem exists_sheafPullbackChart_eq
    (b : yoneda.obj ((inclusionOver h S hS).obj U) ⟶
      (((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS))).obj ⟨F, hF.isSheaf⟩).obj) :
    ∃ q : yoneda.obj U ⟶ F, sheafPullbackChart (h := h) hF q = b := by
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let L := (inclusionOver h S hS).sheafPullback (Type u) J K
  let e := yonedaSheafPullbackIso (inclusionOver h S hS) J K
  have : L.Full := (inclusionOver_full_and_faithful_sheafPullback B B' h S hS).1
  let b' : K.yoneda.obj ((inclusionOver h S hS).obj U) ⟶ L.obj ⟨F, hF.isSheaf⟩ := ⟨b⟩
  obtain ⟨q, hq⟩ := L.map_surjective (X := J.yoneda.obj U) (e.hom.app U ≫ b')
  exact ⟨q.hom, congrArg (·.hom) ((congrArg (e.inv.app U ≫ ·) hq).trans
    (e.inv_hom_id_app_assoc U b'))⟩

/-- If `h_P` is the fibre product of `F` and `h_V` over `G`, then it is that of the inverse images.
-/
theorem isPullback_sheafPullbackChart_map {f : F ⟶ G} {p : yoneda.obj U ⟶ F} {a : U ⟶ V}
    {q : yoneda.obj V ⟶ G} (hpb : IsPullback p (yoneda.map a) f q) :
    IsPullback (sheafPullbackChart (h := h) hF p) (yoneda.map ((inclusionOver h S hS).map a))
      (((inclusionOver h S hS).sheafPullback (Type u) (overTopology .fppf B S hS)
        (overTopology .fppf B' S (largerContains h hS))).map
          (⟨f⟩ : (⟨F, hF.isSheaf⟩ : Sheaf (overTopology .fppf B S hS) (Type u)) ⟶
            ⟨G, hG.isSheaf⟩)).hom (sheafPullbackChart (h := h) hG q) := by
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let e := yonedaSheafPullbackIso (inclusionOver h S hS) J K
  let f' : (⟨F, hF.isSheaf⟩ : Sheaf J (Type u)) ⟶ ⟨G, hG.isSheaf⟩ := ⟨f⟩
  let p' : J.yoneda.obj U ⟶ ⟨F, hF.isSheaf⟩ := ⟨p⟩
  let q' : J.yoneda.obj V ⟶ ⟨G, hG.isSheaf⟩ := ⟨q⟩
  have hq : IsPullback p' (J.yoneda.map a) f' q' :=
    IsPullback.of_map_of_faithful (F := sheafToPresheaf J (Type u)) hpb
  exact ((hq.map _).of_iso (e.app U) (Iso.refl _) (e.app V) (Iso.refl _)
    ((Category.comp_id _).trans (e.hom_inv_id_app_assoc U _).symm) (e.hom.naturality a)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (e.hom_inv_id_app_assoc V _).symm)).map (sheafToPresheaf K (Type u))

/-- The kernel pair of `sheafPullbackChart q` is that of `q`. -/
theorem isPullback_sheafPullbackChart {q : yoneda.obj U ⟶ F} {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) q q) :
    IsPullback (yoneda.map ((inclusionOver h S hS).map s))
      (yoneda.map ((inclusionOver h S hS).map t)) (sheafPullbackChart (h := h) hF q)
      (sheafPullbackChart (h := h) hF q) := by
  let J := overTopology .fppf B S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  let e := yonedaSheafPullbackIso (inclusionOver h S hS) J K
  let q' : J.yoneda.obj U ⟶ (⟨F, hF.isSheaf⟩ : Sheaf J (Type u)) := ⟨q⟩
  have hq : IsPullback (J.yoneda.map s) (J.yoneda.map t) q' q' :=
    IsPullback.of_map_of_faithful (F := sheafToPresheaf J (Type u)) hR
  have he := (Category.comp_id _).trans (e.hom_inv_id_app_assoc U
    (((inclusionOver h S hS).sheafPullback (Type u) J K).map q')).symm
  exact ((hq.map _).of_iso (e.app R) (e.app U) (e.app U) (Iso.refl _) (e.hom.naturality s)
    (e.hom.naturality t) he he).map (sheafToPresheaf K (Type u))

/-- If `q : h_U ⟶ F` is surjective and étale, then `sheafPullbackChart q` is locally surjective. -/
theorem isLocallySurjective_sheafPullbackChart {q : yoneda.obj U ⟶ F}
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B' S (largerContains h hS))
      (sheafPullbackChart (h := h) hF q) := by
  let J := overTopology .fppf B S hS
  let i := inclusionOver h S hS
  let K := overTopology .fppf B' S (largerContains h hS)
  have : PreservesColimits (i.sheafPullback (Type u) J K) :=
    (i.sheafAdjunctionContinuous (Type u) J K).leftAdjoint_preservesColimits
  have hq : Presheaf.IsLocallySurjective J q :=
    isLocallySurjective_of_surjective_etale B S hS q hqs hqe
  let q' : J.yoneda.obj U ⟶ (⟨F, hF.isSheaf⟩ : Sheaf J (Type u)) := ⟨q⟩
  have : Epi q' := (Sheaf.isLocallySurjective_iff_epi q').mp hq
  have : Epi ((i.sheafPullback (Type u) J K).map q') := inferInstance
  have : Epi (((yonedaSheafPullbackIso i J K).app U).inv ≫ (i.sheafPullback (Type u) J K).map q') :=
    inferInstance
  exact (Sheaf.isLocallySurjective_iff_epi
    (((yonedaSheafPullbackIso i J K).app U).inv ≫ (i.sheafPullback (Type u) J K).map q')).mpr this

/-- If `q : h_U ⟶ F` is surjective and étale, then so is `sheafPullbackChart q`. -/
theorem presheaf_surjective_and_etale_sheafPullbackChart {q : yoneda.obj U ⟶ F}
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) :
    (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf
        (sheafPullbackChart (h := h) hF q) ∧
    (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B' S (largerContains h hS))).presheaf
        (sheafPullbackChart (h := h) hF q) := by
  have := Space.etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have := Space.surjective_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  have : IsZariskiLocalAtTarget (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := RingHom.Etale)
  have : HasBinaryProducts (BigFppfOver B' S (largerContains h hS)) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hR := hqe.rep.isPullback' q
  have hls := isLocallySurjective_sheafPullbackChart (h := h) hF hqs hqe
  have hrep := (isAlgebraicSpace_sheafPullback B B' h S hS F hF).diagonal_representable.of_diag
    (sheafPullbackChart (h := h) hF q)
  exact ⟨Space.presheaf_of_isLocallySurjective_of_kernelPair _ hls hrep
      (isPullback_sheafPullbackChart hF hR) (hqs.property q _ _ hR),
    Space.presheaf_of_isLocallySurjective_of_kernelPair _ hls hrep
      (isPullback_sheafPullbackChart hF hR) (hqe.property q _ _ hR)⟩

end Chart

end AlgebraicGeometry
