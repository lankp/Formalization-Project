/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FiniteDescentFromAffine
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import Preliminaries.Categories.Pullback
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget

/-!
# The separation axioms of a morphism of algebraic spaces, tested after base change

Separatedness and quasi-separatedness of a morphism are properties of its relative diagonal. The
common part is stated for `DiagonalProp P`, a property `P` of morphisms of schemes asked of the
relative diagonal.

## Main definitions

* `DCAG.SeparationLocal.diagonalObjMap`: the morphism `(X ×[Y] Z) ×[Z] (X ×[Y] Z) ⟶ X ×[Y] X`.
* `DCAG.SeparationLocal.openObj`, `DCAG.SeparationLocal.openObjHom`: an open subscheme of an object
  of the site, as an object of the site.
* `DCAG.SeparationLocal.DiagonalProp`: the relative diagonal has `P` after every represented base
  change.

## Main results

* `DCAG.Descent.isImmersion_descendsAlong_fppf`: immersions of schemes satisfy fppf descent.
* `DCAG.SeparationLocal.isPullback_diagonal_pullbackSnd`: the relative diagonal of a base change is
  a base change of the relative diagonal.
* `DCAG.SeparationLocal.diagonalProp_iff_affine`, `DCAG.SeparationLocal.DiagonalProp.of_etaleChart`,
  `DCAG.SeparationLocal.DiagonalProp.of_zariskiCover`: `DiagonalProp P` is tested on affine objects,
  on a surjective étale chart, on a Zariski covering of the target.
* `DCAG.SeparationLocal.diagonalProp_pullbackSnd_iff_viewOverIntegers`: over an affine object,
  `DiagonalProp P` is `P` for the absolute diagonal.
* `AlgebraicGeometry.Space.isSeparated_comp`: a composite of separated morphisms is separated.
* `AlgebraicGeometry.Space.isQuasiSeparated_iff_forall_pullback`: quasi-separatedness is tested on
  the objects of the site.

## References

* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
* [Stacks Project, Tag 03KM](https://stacks.math.columbia.edu/tag/03KM)
* [Stacks Project, Tag 03KQ](https://stacks.math.columbia.edu/tag/03KQ)
* [Stacks Project, Tag 04ZI](https://stacks.math.columbia.edu/tag/04ZI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Covering sieves of the big fppf site are jointly surjective on points -/

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type u}

/-- The image in `F` of a section of the coproduct of a family of subfunctors lies in one of them.
-/
private theorem exists_mem_obj_of_sigmaDesc {I : Type*} (U : I → Subfunctor F)
    [Limits.HasCoproduct fun i ↦ (U i).toFunctor] (c : Cᵒᵖ)
    (t : (∐ fun i ↦ (U i).toFunctor).obj c) :
    ∃ i, (Limits.Sigma.desc fun i ↦ (U i).ι).app c t ∈ (U i).obj c := by
  have hfac : (Limits.Sigma.desc fun i ↦ homOfLe (le_iSup U i)) ≫ (⨆ i, U i).ι =
      Limits.Sigma.desc fun i ↦ (U i).ι :=
    Limits.Sigma.hom_ext _ _ fun i ↦ by
      rw [Limits.Sigma.ι_comp_desc_assoc, homOfLe_ι, Limits.Sigma.ι_comp_desc]
  have hmem : (Limits.Sigma.desc fun i ↦ (U i).ι).app c t ∈ (⨆ i, U i).obj c := by
    rw [← hfac]
    exact ((Limits.Sigma.desc fun i ↦ homOfLe (le_iSup U i)).app c t).property
  rw [iSup_obj] at hmem
  simpa using hmem

/-- A section of a subfunctor `G` over `c` gives a morphism `h_c ⟶ F` through `G`. -/
private theorem exists_comp_ι_eq (G : Subfunctor F) {c : C} (s : F.obj (Opposite.op c))
    (hs : s ∈ G.obj (Opposite.op c)) :
    ∃ m : yoneda.obj c ⟶ G.toFunctor, m ≫ G.ι = yonedaEquiv.symm s :=
  ⟨yonedaEquiv.symm ⟨s, hs⟩, yonedaEquiv_symm_naturality_right c G.ι _⟩

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry

open Opposite

/-- The base changes to `h_a` of a Zariski covering of `Y` cover the scheme underlying `a`. -/
private theorem Space.exists_mem_range_of_isZariskiCover (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    {U : I → Subfunctor Y} (hU : Space.IsZariskiCover B S hS I U)
    (hg : ∀ i, yoneda.relativelyRepresentable (U i).ι)
    (a : BigFppfOver B S hS) (g₀ : yoneda.obj a ⟶ Y)
    (x : (BigFppfOver.toScheme B S hS).obj a) :
    ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map ((hg i).snd g₀)) := by
  have hls : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Limits.Sigma.desc fun i ↦ (U i).ι) := hU.2
  have hR := Presheaf.imageSieve_mem (BigFppfOver.topology B S hS)
    (Limits.Sigma.desc fun i ↦ (U i).ι) (U := op a) (yonedaEquiv g₀)
  obtain ⟨c, h, ⟨t, ht⟩, y, hy⟩ := BigFppfOver.exists_mem_arrows_mem_range B S hS hR x
  obtain ⟨i, hi⟩ := Subfunctor.exists_mem_obj_of_sigmaDesc U (op c) t
  rw [ht] at hi
  obtain ⟨m, hm⟩ := Subfunctor.exists_comp_ι_eq (U i) _ hi
  have hsq : m ≫ (U i).ι = yoneda.map h ≫ g₀ := by
    rw [hm, yonedaEquiv_naturality]
    exact yonedaEquiv.symm_apply_apply _
  refine ⟨i, (BigFppfOver.toScheme B S hS).map ((hg i).lift m h hsq) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp,
    Functor.relativelyRepresentable.lift_snd]
  exact hy

end AlgebraicGeometry

/-! ### Immersions of schemes are fppf local on the base -/

namespace DCAG.Descent

open AlgebraicGeometry CategoryTheory.MorphismProperty

/-- Closed immersions of schemes satisfy fppf descent. See also [SGA, 1 VIII 5.5], [SGA, 3 IV 4.7].
-/
theorem isClosedImmersion_descendsAlong_fppf :
    MorphismProperty.DescendsAlong (@IsClosedImmersion : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
  AlgebraicGeometry.descendsAlong_fppf_of_descendsAlong_fpqc _

/-- For an open morphism `c`, the coborder of the image of `pullback.fst c g` is the inverse image
of the coborder of the image of `g`. -/
private theorem coborder_range_pullback_fst {X Y Z : Scheme.{u}} (c : X ⟶ Z) (g : Y ⟶ Z)
    (hc : IsOpenMap c.base) :
    coborder (Set.range (pullback.fst c g).base) = c.base ⁻¹' coborder (Set.range g.base) := by
  rw [Scheme.Pullback.range_fst c g, coborder_preimage hc c.continuous]

/-- Let the base change of `U.ι ∘ g` along an fppf covering `c` be an immersion whose coborder is
the inverse image of `U`. Then `g` is a closed immersion. -/
private theorem isClosedImmersion_of_coborderRange_eq {X Y Z : Scheme.{u}} {c : X ⟶ Z} {U : Z.Opens}
    {g : Y ⟶ U.toScheme}
    (hc : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) c)
    [IsImmersion (pullback.fst c (g ≫ U.ι))]
    (hU : c ⁻¹ᵁ U = (pullback.fst c (g ≫ U.ι)).coborderRange) : IsClosedImmersion g := by
  have := isClosedImmersion_descendsAlong_fppf.{u}
  have key : ∀ V : X.Opens, V = (pullback.fst c (g ≫ U.ι)).coborderRange →
      ∀ m : pullback c (g ≫ U.ι) ⟶ V.toScheme, m ≫ V.ι = pullback.fst c (g ≫ U.ι) →
        IsClosedImmersion m := by
    rintro V rfl m hm
    obtain rfl : m = (pullback.fst c (g ≫ U.ι)).liftCoborder := by
      rw [← cancel_mono (pullback.fst c (g ≫ U.ι)).coborderRange.ι, hm,
        Scheme.Hom.liftCoborder_ι]
    infer_instance
  have t : IsPullback (c ⁻¹ᵁ U).ι (c ∣_ U) c U.ι := (isPullback_morphismRestrict c U).flip
  exact of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (IsPullback.of_right' (IsPullback.of_hasPullback c (g ≫ U.ι)) t)
    ⟨⟨MorphismProperty.of_isPullback t hc.1.1, MorphismProperty.of_isPullback t hc.1.2⟩,
      MorphismProperty.of_isPullback t hc.2⟩ (key _ hU _ (t.lift_fst _ _ _))

/-- Immersions of schemes satisfy fppf descent: if the base change of `g` along a surjective flat
morphism locally of finite presentation is an immersion, then so is `g`. -/
@[ega "II 3.8.1" "Immersion clause"]
theorem isImmersion_descendsAlong_fppf :
    MorphismProperty.DescendsAlong (@IsImmersion : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
  have : MorphismProperty.RespectsIso (@IsImmersion : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine MorphismProperty.DescendsAlong.mk' ?_
  intro X Y Z c g _ hc (_ : IsImmersion (pullback.fst c g))
  have : Surjective c := hc.1.1
  have : Flat c := hc.1.2
  have : LocallyOfFinitePresentation c := hc.2
  have : UniversallyOpen c := UniversallyOpen.of_flat c
  have hcob := coborder_range_pullback_fst c g c.isOpenMap
  have hopen : IsOpen (coborder (Set.range g.base)) := by
    rw [← Set.image_preimage_eq (coborder (Set.range g.base)) c.surjective, ← hcob]
    exact c.isOpenMap _ (pullback.fst c g).isLocallyClosed_range.isOpen_coborder
  obtain ⟨U, hU⟩ : ∃ U : Z.Opens, (U : Set Z) = coborder (Set.range g.base) := ⟨⟨_, hopen⟩, rfl⟩
  obtain ⟨g', rfl⟩ : ∃ g' : Y ⟶ U.toScheme, g' ≫ U.ι = g :=
    ⟨IsOpenImmersion.lift U.ι g (by rw [Scheme.Opens.range_ι, hU]; exact subset_coborder),
      IsOpenImmersion.lift_fac _ _ _⟩
  have := isClosedImmersion_of_coborderRange_eq hc
    (TopologicalSpace.Opens.ext ((congrArg (c.base ⁻¹' ·) hU).trans hcob.symm))
  infer_instance

end DCAG.Descent

namespace DCAG.SeparationLocal

variable {C : Type*} [Category C] [HasPullbacks C]

/-- The canonical map `(X ×[Y] Z) ×[Z] (X ×[Y] Z) ⟶ X ×[Y] X`. -/
noncomputable def diagonalObjMap {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) :
    pullback (pullback.snd f g) (pullback.snd f g) ⟶ pullback f f :=
  pullback.lift
    (pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.fst f g)
    (pullback.snd (pullback.snd f g) (pullback.snd f g) ≫ pullback.fst f g)
    (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, pullback.condition])

/-- `diagonalObjMap f g` followed by the first projection. -/
@[simp]
theorem diagonalObjMap_fst {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) :
    diagonalObjMap f g ≫ pullback.fst f f =
      pullback.fst (pullback.snd f g) (pullback.snd f g) ≫ pullback.fst f g :=
  pullback.lift_fst _ _ _

/-- `diagonalObjMap f g` followed by the second projection. -/
@[simp]
theorem diagonalObjMap_snd {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) :
    diagonalObjMap f g ≫ pullback.snd f f =
      pullback.snd (pullback.snd f g) (pullback.snd f g) ≫ pullback.fst f g :=
  pullback.lift_snd _ _ _

/-- The relative diagonal of `X ×[Y] Z ⟶ Z` is the base change of that of `f` along `diagonalObjMap
f g`. -/
theorem isPullback_diagonal_pullbackSnd {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y) :
    IsPullback (pullback.fst f g) (pullback.diagonal (pullback.snd f g))
      (pullback.diagonal f) (diagonalObjMap f g) := by
  have outer : IsPullback
      (pullback.snd (pullback.snd f g) (pullback.snd f g) ≫ pullback.fst f g)
      (pullback.fst (pullback.snd f g) (pullback.snd f g)) f (pullback.fst f g ≫ f) := by
    rw [pullback.condition]
    exact (IsPullback.of_hasPullback _ _).flip.paste_horiz (IsPullback.of_hasPullback f g)
  have bot : IsPullback (diagonalObjMap f g)
      (pullback.fst (pullback.snd f g) (pullback.snd f g)) (pullback.fst f f)
      (pullback.fst f g) :=
    .of_right (by rwa [diagonalObjMap_snd]) (diagonalObjMap_fst f g)
      (IsPullback.of_hasPullback f f).flip
  refine IsPullback.of_bot ?_ ?_ bot
  · rw [pullback.diagonal_fst, pullback.diagonal_fst]
    exact .of_vert_isIso ⟨by simp⟩
  · ext <;> simp

/-- A morphism `h : T ⟶ X ×[Y] X` whose composite to `Y` factors through `g` factors through
`diagonalObjMap f g`. -/
theorem exists_lift_diagonalObjMap {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : T ⟶ pullback f f) (k : T ⟶ Z) (w : h ≫ pullback.fst f f ≫ f = k ≫ g) :
    ∃ h' : T ⟶ pullback (pullback.snd f g) (pullback.snd f g),
      h' ≫ diagonalObjMap f g = h := by
  have w1 : (h ≫ pullback.fst f f) ≫ f = k ≫ g := (Category.assoc _ _ _).trans w
  have w2 : (h ≫ pullback.snd f f) ≫ f = k ≫ g := by
    rw [Category.assoc, ← pullback.condition]; exact w
  have w3 : pullback.lift (h ≫ pullback.fst f f) k w1 ≫ pullback.snd f g =
      pullback.lift (h ≫ pullback.snd f f) k w2 ≫ pullback.snd f g := by
    rw [pullback.lift_snd, pullback.lift_snd]
  refine ⟨pullback.lift _ _ w3, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, diagonalObjMap_fst, pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, diagonalObjMap_snd, pullback.lift_snd_assoc, pullback.lift_fst]

/-- If `h = h' ≫ diagonalObjMap f g`, then the fibre product of `h` with the relative diagonal of
`f` is that of `h'` with the relative diagonal of `X ×[Y] Z ⟶ Z`. -/
theorem isPullback_of_lift_diagonalObjMap {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ Y)
    {h : T ⟶ pullback f f} {h' : T ⟶ pullback (pullback.snd f g) (pullback.snd f g)}
    (hfac : h' ≫ diagonalObjMap f g = h) :
    IsPullback (pullback.fst h' (pullback.diagonal (pullback.snd f g)))
      (pullback.snd h' (pullback.diagonal (pullback.snd f g)) ≫ pullback.fst f g)
      h (pullback.diagonal f) := by
  subst hfac
  exact ((IsPullback.of_hasPullback h' (pullback.diagonal (pullback.snd f g))).flip.paste_horiz
    (isPullback_diagonal_pullbackSnd f g)).flip

section Site

open AlgebraicGeometry

/-- A base change `f'` of `f` along `iY` has the same properties as `pullback.snd f iY`. -/
private theorem prop_pullback_snd {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {X Y UX UY : Scheme.{u}} {f : X ⟶ Y} {iY : UY ⟶ Y}
    {iX : UX ⟶ X} {f' : UX ⟶ UY} (sq : IsPullback iX f' f iY) (h : P f') :
    P (pullback.snd f iY) :=
  (P.arrow_mk_iso_iff (Arrow.isoMk (sq.isoIsPullback X UY (IsPullback.of_hasPullback f iY))
    (Iso.refl UY) (by simp))).mp h

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subscheme of an object of the big fppf site, as an object of the site. -/
def openObj (a : BigFppfOver B S hS) {U : Scheme.{u}}
    (p : U ⟶ (BigFppfOver.toScheme B S hS).obj a)
    [AlgebraicGeometry.IsOpenImmersion p] : BigFppfOver B S hS :=
  Over.mk (ObjectProperty.homMk (p ≫ a.hom.hom) :
    (⟨U, Scheme.size_lt_of_isOpenImmersion p a.left.property⟩ : B.Schemes) ⟶ B.obj hS)

/-- The inclusion of `openObj`. -/
def openObjHom (a : BigFppfOver B S hS) {U : Scheme.{u}}
    (p : U ⟶ (BigFppfOver.toScheme B S hS).obj a)
    [AlgebraicGeometry.IsOpenImmersion p] : openObj B S hS a p ⟶ a :=
  Over.homMk (ObjectProperty.homMk p) rfl

/-- If the represented base change of `u` along `yoneda.map φ ≫ g` has `P`, then so does the base
change of `hu.snd g` along `φ`. -/
private theorem pullback_snd_of_snd_yoneda_map {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {u : F ⟶ G}
    (hu : yoneda.relativelyRepresentable u) {a' a : BigFppfOver B S hS} (φ : a' ⟶ a)
    (g : yoneda.obj a ⟶ G)
    (h : P ((BigFppfOver.toScheme B S hS).map (hu.snd (yoneda.map φ ≫ g)))) :
    P (pullback.snd ((BigFppfOver.toScheme B S hS).map (hu.snd g))
      ((BigFppfOver.toScheme B S hS).map φ)) := by
  have sq := IsPullback.of_right' (hu.isPullback (yoneda.map φ ≫ g)) (hu.isPullback g)
  obtain ⟨l, hl⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective
    ((hu.isPullback g).lift (hu.fst (yoneda.map φ ≫ g))
      (yoneda.map (hu.snd (yoneda.map φ ≫ g)) ≫ yoneda.map φ)
      (by rw [(hu.isPullback (yoneda.map φ ≫ g)).w, Category.assoc]))
  rw [← hl] at sq
  exact prop_pullback_snd
    ((sq.of_map_of_faithful (yoneda (C := BigFppfOver B S hS))).map
      (BigFppfOver.toScheme B S hS)) h

/-- Let `P` be Zariski local on the target. A representable morphism has `P` after every represented
base change if it has `P` after those to affine objects. -/
theorem presheaf_of_affine {P : MorphismProperty Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P]
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {u : F ⟶ G}
    (hu : yoneda.relativelyRepresentable u)
    (H : ∀ (a : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
      ∀ (g : yoneda.obj a ⟶ G),
        P ((BigFppfOver.toScheme B S hS).map (hu.snd g))) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf u := by
  have : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  refine MorphismProperty.relative_of_snd hu (fun a g ↦ ?_)
  change P ((BigFppfOver.toScheme B S hS).map (hu.snd g))
  refine AlgebraicGeometry.IsZariskiLocalAtTarget.of_openCover
    ((BigFppfOver.toScheme B S hS).obj a).affineCover fun j ↦ ?_
  refine pullback_snd_of_snd_yoneda_map B S hS hu (openObjHom B S hS a
    (((BigFppfOver.toScheme B S hS).obj a).affineCover.f j)) g
    (H (openObj B S hS a (((BigFppfOver.toScheme B S hS).obj a).affineCover.f j)) ?_ _)
  change IsAffine (((BigFppfOver.toScheme B S hS).obj a).affineCover.X j)
  infer_instance

/-- The relative diagonal of `f` has `P` after every represented base change. -/
abbrev DiagonalProp (P : MorphismProperty Scheme.{u})
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) : Prop :=
  (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf
    (pullback.diagonal f)

/-- `DiagonalProp P` is stable under base change. -/
theorem DiagonalProp.pullbackSnd {P : MorphismProperty Scheme.{u}}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} (g : Z ⟶ Y)
    (h : DiagonalProp B S hS P f) : DiagonalProp B S hS P (pullback.snd f g) := by
  have := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda (C := BigFppfOver B S hS))
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS))
  exact (MorphismProperty.IsStableUnderBaseChange.diagonal
    (P := (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B S hS)).presheaf)).of_isPullback
      (IsPullback.of_hasPullback f g) h

/-- Let `h : h_b ⟶ X ×[Y] X` be a morphism whose composite to `Y` factors through `g`. If the base
change of `f` along `g` has `DiagonalProp P`, then the represented base change along `h` of the
relative diagonal of `f` has `P`. -/
theorem DiagonalProp.prop_snd_of_factorization {P : MorphismProperty Scheme.{u}}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {g : Z ⟶ Y}
    (hP : DiagonalProp B S hS P (pullback.snd f g))
    (hu : yoneda.relativelyRepresentable (pullback.diagonal f))
    {b : BigFppfOver B S hS} (h : yoneda.obj b ⟶ pullback f f) (k : yoneda.obj b ⟶ Z)
    (w : h ≫ pullback.fst f f ≫ f = k ≫ g) :
    P ((BigFppfOver.toScheme B S hS).map (hu.snd h)) := by
  obtain ⟨h', hfac⟩ := exists_lift_diagonalObjMap f g h k w
  have s : IsPullback (hu.fst h) (yoneda.map (hu.snd h)) (pullback.diagonal f)
      (h' ≫ diagonalObjMap f g) := hfac ▸ hu.isPullback h
  exact hP.property h' _ _ (IsPullback.of_right' s (isPullback_diagonal_pullbackSnd f g))

/-- A morphism `f` out of an algebraic space has `DiagonalProp P` if its base changes to affine
objects have it. -/
theorem DiagonalProp.of_affine {P : MorphismProperty Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (H : ∀ (a : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
      ∀ (g : yoneda.obj a ⟶ Y), DiagonalProp B S hS P (pullback.snd f g)) :
    DiagonalProp B S hS P f :=
  presheaf_of_affine B S hS (relativelyRepresentable_pullbackDiagonal B S hS f hX) fun a ha h ↦
    DiagonalProp.prop_snd_of_factorization B S hS
      (H a ha (h ≫ pullback.fst f f ≫ f)) _ h (𝟙 (yoneda.obj a)) (Category.id_comp _).symm

/-- Let the represented base changes of the morphisms `g i : Z i ⟶ Y` suffice to test `P`. A
morphism `f` out of an algebraic space has `DiagonalProp P` if its base changes along the `g i` have
it. -/
theorem DiagonalProp.of_cover {P : MorphismProperty Scheme.{u}} [P.RespectsIso] {I : Type*}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y} {g : ∀ i, Z i ⟶ Y}
    (hg : ∀ i, yoneda.relativelyRepresentable (g i))
    (hloc : ∀ (a : BigFppfOver B S hS) (g₀ : yoneda.obj a ⟶ Y) {W : Scheme.{u}}
      (q : W ⟶ (BigFppfOver.toScheme B S hS).obj a),
      (∀ i, P (pullback.snd q ((BigFppfOver.toScheme B S hS).map ((hg i).snd g₀)))) → P q)
    (hP : ∀ i, DiagonalProp B S hS P (pullback.snd f (g i))) :
    DiagonalProp B S hS P f := by
  have : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have hu := relativelyRepresentable_pullbackDiagonal B S hS f hX
  refine MorphismProperty.relative_of_snd hu (fun a h ↦ ?_)
  refine hloc a (h ≫ pullback.fst f f ≫ f) _ (fun i ↦ ?_)
  have w : (yoneda.map ((hg i).snd (h ≫ pullback.fst f f ≫ f)) ≫ h) ≫
      pullback.fst f f ≫ f = (hg i).fst (h ≫ pullback.fst f f ≫ f) ≫ g i := by
    rw [Category.assoc, ← (hg i).w]
  have hb := DiagonalProp.prop_snd_of_factorization B S hS (hP i) hu
    (yoneda.map ((hg i).snd (h ≫ pullback.fst f f ≫ f)) ≫ h) _ w
  exact pullback_snd_of_snd_yoneda_map B S hS hu ((hg i).snd _) h hb

/-- Let `P` be fppf local on the target. A morphism `f` out of an algebraic space has `DiagonalProp
P` if its base change along a surjective étale chart of the target has it. -/
theorem DiagonalProp.of_etaleChart {P : MorphismProperty Scheme.{u}}
    [P.IsLocalAtTarget Scheme.fppfPrecoverage]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hP : DiagonalProp B S hS P (pullback.snd f g)) :
    DiagonalProp B S hS P f := by
  refine DiagonalProp.of_cover B S hS (I := PUnit.{u + 1}) hX
    (g := fun _ ↦ g) (fun _ ↦ hsurj.rep) ?_ (fun _ ↦ hP)
  intro a g₀ W q hq
  have hsur : AlgebraicGeometry.Surjective
      ((BigFppfOver.toScheme B S hS).map (hsurj.rep.snd g₀)) := hsurj.property_snd g₀
  have het : AlgebraicGeometry.Etale
      ((BigFppfOver.toScheme B S hS).map (hsurj.rep.snd g₀)) :=
    hetale.property g₀ _ _ (hsurj.rep.isPullback g₀)
  obtain ⟨hfl, -, hfp⟩ := AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified.mp het
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (Scheme.Hom.singleton_mem_fppfPrecoverage
      ((BigFppfOver.toScheme B S hS).map (hsurj.rep.snd g₀))) ?_
  rintro U g' _ ⟨⟩
  exact hq PUnit.unit

/-- Let `P` be Zariski local on the target. A morphism `f` out of an algebraic space has
`DiagonalProp P` if its base changes to a Zariski covering of the target have it. -/
theorem DiagonalProp.of_zariskiCover {P : MorphismProperty Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    {I : Type u} {U : I → Subfunctor Y} (hU : Space.IsZariskiCover B S hS I U)
    (hP : ∀ i, DiagonalProp B S hS P (pullback.snd f (U i).ι)) :
    DiagonalProp B S hS P f := by
  refine DiagonalProp.of_cover B S hS hX (g := fun i ↦ (U i).ι)
    (fun i ↦ (hU.1 i).2.rep) ?_ hP
  intro a g₀ W q hq
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (K := Scheme.zariskiPrecoverage)
    (R := Presieve.ofArrows
      (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((hU.1 i).2.rep.pullback g₀))
      (fun i ↦ (BigFppfOver.toScheme B S hS).map ((hU.1 i).2.rep.snd g₀))) ?_ ?_
  · rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨Space.exists_mem_range_of_isZariskiCover B S hS hU
      (fun i ↦ (hU.1 i).2.rep) a g₀, fun i ↦ (hU.1 i).2.property_snd g₀⟩
  · rintro Z g' _ ⟨i⟩
    exact hq i

/-- A morphism `f` out of an algebraic space has `DiagonalProp P` if and only if its base changes to
affine objects have it. -/
theorem diagonalProp_iff_affine {P : MorphismProperty Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) :
    DiagonalProp B S hS P f ↔
      ∀ (a : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        ∀ (g : yoneda.obj a ⟶ Y), DiagonalProp B S hS P (pullback.snd f g) :=
  ⟨fun h _ _ g ↦ DiagonalProp.pullbackSnd B S hS g h, DiagonalProp.of_affine B S hS hX⟩

/-- A morphism `f` out of an algebraic space has `DiagonalProp P` if and only if its base changes to
all objects have it. -/
theorem diagonalProp_iff_all {P : MorphismProperty Scheme.{u}}
    [AlgebraicGeometry.IsZariskiLocalAtTarget P]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) :
    DiagonalProp B S hS P f ↔
      ∀ (a : BigFppfOver B S hS) (g : yoneda.obj a ⟶ Y),
        DiagonalProp B S hS P (pullback.snd f g) :=
  ⟨fun h _ g ↦ DiagonalProp.pullbackSnd B S hS g h,
    fun H ↦ DiagonalProp.of_affine B S hS hX fun a _ g ↦ H a g⟩

/-! ### Permanence of `DiagonalProp` -/

/-- Let `P` be multiplicative. The morphisms of presheaves with `P` after every represented base
change contain the identities and are stable under composition. -/
theorem isMultiplicative_presheaf (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    [P.RespectsIso] :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf.IsMultiplicative :=
  have : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  inferInstance

section Multiplicative

variable {P : MorphismProperty Scheme.{u}} [P.IsMultiplicative] [P.IsStableUnderBaseChange]
  {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- `DiagonalProp P` is stable under composition. -/
theorem DiagonalProp.comp {p : F ⟶ G} {q : G ⟶ H} (hp : DiagonalProp B S hS P p)
    (hq : DiagonalProp B S hS P q) : DiagonalProp B S hS P (p ≫ q) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := isMultiplicative_presheaf B S hS P
  have := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda (C := BigFppfOver B S hS))
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS))
  exact MorphismProperty.comp_mem
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf.diagonal p q hp hq

/-- An isomorphism has `DiagonalProp P`. -/
theorem DiagonalProp.of_isIso (e : F ⟶ G) [IsIso e] : DiagonalProp B S hS P e := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := isMultiplicative_presheaf B S hS P
  have : IsIso (pullback.diagonal e) := (pullback.isIso_diagonal_iff e).2 inferInstance
  exact MorphismProperty.of_isIso
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (pullback.diagonal e)

end Multiplicative

section RespectsIso

variable {P : MorphismProperty Scheme.{u}} {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism `t : F ⟶ H` to a terminal presheaf has `DiagonalProp P` if and only if the diagonal
of `F` has `P` after every represented base change. -/
theorem diagonalProp_iff_diag_of_isTerminal (hH : IsTerminal H) (t : F ⟶ H) :
    DiagonalProp B S hS P t ↔
      (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (diag F) := by
  refine ⟨fun h ↦ ?_, presheaf_pullbackDiagonal_of_diag B S hS t _⟩
  let e := (terminalIsTerminal.uniqueUpToIso hH).hom
  have hd : diag F = pullback.diagonal (terminal.from F) ≫ (prodIsoPullback F F).inv := by
    refine prod.hom_ext ?_ ?_ <;> simp
  rw [hH.hom_ext t (terminal.from F ≫ e)] at h
  rw [hd]
  exact MorphismProperty.RespectsIso.postcomp _ _ _ ((MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf.diagonal
    (terminal.from F) e).1 h)

/-- The morphism of presheaves of a morphism `m` of the site has `DiagonalProp P` if and only if the
relative diagonal of the morphism of schemes `m` has `P`. -/
theorem diagonalProp_yoneda_map_iff [P.IsStableUnderBaseChange] {a b : BigFppfOver B S hS}
    (m : a ⟶ b) :
    DiagonalProp B S hS P (yoneda.map m) ↔
      P.diagonal ((BigFppfOver.toScheme B S hS).map m) := by
  have h₁ : DiagonalProp B S hS P (yoneda.map m) ↔
      (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf
        (yoneda.map (pullback.diagonal m)) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso
      (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf _
      (PreservesPullback.iso (yoneda (C := BigFppfOver B S hS)) m m).hom,
      pullback.map_diagonal_comp_iso_hom]
  have h₂ : P ((BigFppfOver.toScheme B S hS).map (pullback.diagonal m)) ↔
      P.diagonal ((BigFppfOver.toScheme B S hS).map m) := by
    rw [MorphismProperty.diagonal_iff, ← MorphismProperty.cancel_right_of_respectsIso P _
      (PreservesPullback.iso (BigFppfOver.toScheme B S hS) m m).hom,
      pullback.map_diagonal_comp_iso_hom]
  exact h₁.trans ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P
    (pullback.diagonal m)).trans h₂)

section Relocalize

variable {S' : Scheme.{u}} (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')

/-- `DiagonalProp P` is kept by relocalization to a larger base. -/
theorem DiagonalProp.relocalize [P.RespectsIso] {p : F ⟶ G} (h : DiagonalProp B S hS P p) :
    DiagonalProp B S' hS' P ((OverShriek.relocalizePresheafFunctor k).map p) := by
  rw [DiagonalProp, ← OverShriek.relocalize_map_diagonal]
  exact MorphismProperty.RespectsIso.postcomp _ _ _
    (OverShriek.presheaf_map_relocalize _ (fun _ hk ↦ hk) h)

/-- A morphism with representable relative diagonal has `DiagonalProp P` if it has it after
relocalization to a larger base. -/
theorem DiagonalProp.of_relocalize [P.RespectsIso] {p : F ⟶ G}
    (hrep : yoneda.relativelyRepresentable (pullback.diagonal p))
    (h : DiagonalProp B S' hS' P ((OverShriek.relocalizePresheafFunctor k).map p)) :
    DiagonalProp B S hS P p := by
  rw [DiagonalProp, ← OverShriek.relocalize_map_diagonal] at h
  exact OverShriek.presheaf_of_presheaf_map_relocalize _ (fun _ hk ↦ hk) hrep
    ((MorphismProperty.cancel_right_of_respectsIso _ _ _).1 h)

end Relocalize

end RespectsIso

/-- The relative diagonal of a base change of a morphism out of an algebraic space is
representable. -/
theorem relativelyRepresentable_diagonal_pullbackSnd {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) (g : Z ⟶ Y) :
    yoneda.relativelyRepresentable (pullback.diagonal (pullback.snd f g)) :=
  (Functor.relativelyRepresentable.isStableUnderBaseChange
    (yoneda (C := BigFppfOver B S hS))).of_isPullback
      (isPullback_diagonal_pullbackSnd f g) (relativelyRepresentable_pullbackDiagonal B S hS f hX)

/-- Let `T` be an object of the site whose morphism to the terminal scheme has relative diagonal in
`P`. The base change of `f` to `T` has `DiagonalProp P` if and only if the absolute diagonal of
`X ×[Y] T` has `P`. -/
theorem diagonalProp_pullbackSnd_iff_viewOverIntegers {P : MorphismProperty Scheme.{u}}
    [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    {T : BigFppfOver B S hS}
    (hT : ∀ m : (BigFppfOver.toScheme B S hS).obj T ⟶ ⊤_ Scheme.{u}, P.diagonal m)
    (g : yoneda.obj T ⟶ Y) :
    DiagonalProp B S hS P (pullback.snd f g) ↔
      (MorphismProperty.inverseImage P
        (BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal)).presheaf
        (diag (Space.viewOverIntegers B S hS (pullback f g))) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  let k : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  have hterm : IsTerminal (Over.mk (𝟙 (B.obj B.contains_terminal))) := Over.mkIdTerminal
  have hm : DiagonalProp B (⊤_ Scheme.{u}) B.contains_terminal P
      (yoneda.map (hterm.from ((Over.map k).obj T))) :=
    (diagonalProp_yoneda_map_iff B (⊤_ Scheme.{u}) B.contains_terminal _).2 (hT _)
  refine ⟨fun h ↦ ?_, fun h ↦ DiagonalProp.of_relocalize B S hS B.contains_terminal k
    (relativelyRepresentable_diagonal_pullbackSnd B S hS hX f g)
    (presheaf_pullbackDiagonal_of_diag B (⊤_ Scheme.{u}) B.contains_terminal _ _ h)⟩
  exact (diagonalProp_iff_diag_of_isTerminal B (⊤_ Scheme.{u}) B.contains_terminal
    (IsTerminal.isTerminalObj (yoneda (C := BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)) _
      hterm) _).1
      (((DiagonalProp.relocalize B S hS B.contains_terminal k h).comp B (⊤_ Scheme.{u})
        B.contains_terminal
        (.of_isIso B (⊤_ Scheme.{u}) B.contains_terminal
          ((OverShriek.relocalizeYonedaIso k).app T).hom)).comp B (⊤_ Scheme.{u})
            B.contains_terminal hm)

end Site

end DCAG.SeparationLocal

namespace AlgebraicGeometry.Space

open DCAG.SeparationLocal

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism out of an algebraic space is separated if and only if its base changes to affine
objects are. -/
theorem isSeparated_iff_affine (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) :
    IsSeparated B S hS f ↔
      ∀ (T : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj T) →
        ∀ (g : yoneda.obj T ⟶ Y), IsSeparated B S hS (pullback.snd f g) :=
  diagonalProp_iff_affine B S hS hX f

/-- A morphism out of an algebraic space is separated if and only if its base changes to all objects
are. -/
theorem isSeparated_iff_forall_pullback (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) :
    IsSeparated B S hS f ↔
      ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
        IsSeparated B S hS (pullback.snd f g) :=
  diagonalProp_iff_all B S hS hX f

/-- A base change of a separated morphism is separated. -/
@[stacks 03KL "separated_base_change"]
theorem isSeparated_pullback {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y)
    (h : IsSeparated B S hS f) : IsSeparated B S hS (pullback.snd f g) :=
  DiagonalProp.pullbackSnd B S hS g h

/-! ### The surjective étale chart and the Zariski covering -/

/-- A morphism out of an algebraic space is separated if its base change along a surjective étale
chart of the target is. -/
theorem isSeparated_of_etaleChart (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    {V : BigFppfOver B S hS} {g : yoneda.obj V ⟶ Y}
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) g)
    (h : IsSeparated B S hS (pullback.snd f g)) :
    IsSeparated B S hS f :=
  have := DCAG.Descent.isLocalAtTarget_fppfPrecoverage
    (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})
  DiagonalProp.of_etaleChart B S hS hX hsurj hetale h

/-- A morphism out of an algebraic space is separated if its base changes to a Zariski covering of
the target are. -/
theorem isSeparated_of_zariskiCover (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    {I : Type u} {U : I → Subfunctor Y} (hU : IsZariskiCover B S hS I U)
    (h : ∀ i, IsSeparated B S hS (pullback.snd f (U i).ι)) :
    IsSeparated B S hS f :=
  DiagonalProp.of_zariskiCover B S hS hX hU h

/-! ### Quasi-separatedness -/

/-- Quasi-compactness of an algebraic space is invariant under isomorphisms. -/
theorem IsQuasiCompactSpace.of_iso {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : IsQuasiCompactSpace B S hS F) (e : F ≅ F') : IsQuasiCompactSpace B S hS F' :=
  isQuasiCompactSpace_of_iso B S hS e h

/-- A base change of a quasi-separated morphism is quasi-separated. -/
theorem isQuasiSeparated_pullbackSnd {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (g : Z ⟶ Y) (h : IsQuasiSeparated B S hS f) :
    IsQuasiSeparated B S hS (pullback.snd f g) :=
  isQuasiCompact_of_isPullback B S hS (isPullback_diagonal_pullbackSnd f g) h

/-- The morphisms of presheaves with surjective represented base changes contain the identities and
are stable under composition. -/
theorem isMultiplicative_presheaf_surjective :
    MorphismProperty.IsMultiplicative
      ((MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf) :=
  isMultiplicative_presheaf B S hS _

/-- A quasi-compact scheme is a quasi-compact algebraic space. -/
theorem isQuasiCompactSpace_yoneda_obj {U : BigFppfOver B S hS}
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    IsQuasiCompactSpace B S hS (yoneda.obj U) := by
  have := isMultiplicative_presheaf_surjective B S hS
  have := isMultiplicative_presheaf_etale B S hS
  exact ⟨U, 𝟙 (yoneda.obj U), hU, MorphismProperty.id_mem _ _,
    isEtale_of_presheaf_etale B S hS (MorphismProperty.id_mem _ _)⟩

/-- The target of a surjective étale morphism out of a quasi-compact algebraic space is
quasi-compact. -/
theorem IsQuasiCompactSpace.of_surjective_etale {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : F ⟶ G}
    (hs : (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (he : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (h : IsQuasiCompactSpace B S hS F) : IsQuasiCompactSpace B S hS G := by
  have := isMultiplicative_presheaf_surjective B S hS
  have hmul := isMultiplicative_presheaf_etale B S hS
  obtain ⟨U, a, hU, has, hae⟩ := h
  refine ⟨U, a ≫ p, hU, MorphismProperty.comp_mem _ a p has hs, fun V φ hφ ↦ ?_⟩
  rw [← Category.assoc]
  exact MorphismProperty.comp_mem _ (φ ≫ a) p (hae V φ hφ) he

/-- A morphism `d : F ⟶ G` is quasi-compact if its fibre products with the morphisms from
quasi-compact schemes to `G` are quasi-compact. -/
theorem isQuasiCompact_of_forall_yoneda {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {d : F ⟶ G}
    (h : ∀ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ G),
      CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
        IsQuasiCompactSpace B S hS (pullback g d)) :
    IsQuasiCompact B S hS d := by
  intro Z _ ⟨U, a, hU, hs, he⟩ g
  have sq := IsPullback.of_right' (IsPullback.of_hasPullback (a ≫ g) d).flip
    (IsPullback.of_hasPullback g d).flip
  exact IsQuasiCompactSpace.of_surjective_etale B S hS
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq.flip hs)
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq.flip
      (presheaf_etale_of_isEtale B S hS he)) (h U (a ≫ g) hU)

/-- A morphism is quasi-separated if its base changes to all objects are. -/
theorem isQuasiSeparated_of_forall_pullback {f : X ⟶ Y}
    (H : ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
      IsQuasiSeparated B S hS (pullback.snd f g)) :
    IsQuasiSeparated B S hS f := by
  refine isQuasiCompact_of_forall_yoneda B S hS fun U g hU ↦ ?_
  obtain ⟨h', hfac⟩ := exists_lift_diagonalObjMap f (g ≫ pullback.fst f f ≫ f) g
    (𝟙 (yoneda.obj U)) (Category.id_comp _).symm
  exact (H U (g ≫ pullback.fst f f ≫ f) (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
    (isQuasiCompactSpace_yoneda_obj B S hS hU) h').of_iso B S hS
      (isPullback_of_lift_diagonalObjMap f (g ≫ pullback.fst f f ≫ f) hfac).isoPullback

/-- A morphism is quasi-separated if and only if its base changes to all objects are. -/
theorem isQuasiSeparated_iff_forall_pullback (f : X ⟶ Y) :
    IsQuasiSeparated B S hS f ↔
      ∀ (T : BigFppfOver B S hS) (g : yoneda.obj T ⟶ Y),
        IsQuasiSeparated B S hS (pullback.snd f g) :=
  ⟨fun h _ g ↦ isQuasiSeparated_pullbackSnd B S hS g h,
    isQuasiSeparated_of_forall_pullback B S hS⟩

/-! ### Separatedness over the terminal scheme -/

/-- A composite of separated morphisms is separated. -/
@[stacks 03KQ "separated"]
theorem isSeparated_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G) (q : G ⟶ H)
    (hp : IsSeparated B S hS p) (hq : IsSeparated B S hS q) :
    IsSeparated B S hS (p ≫ q) :=
  DiagonalProp.comp B S hS hp hq

/-- An isomorphism is separated. -/
theorem isSeparated_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e] :
    IsSeparated B S hS e :=
  DiagonalProp.of_isIso B S hS e

/-- **Stacks 04ZI, (4).** Every morphism out of an algebraic space separated over `S` is separated.
-/
@[stacks 04ZI "part (4)"]
theorem isSeparated_of_isSeparatedOver {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsSeparatedOver B S hS F) (p : F ⟶ G) : IsSeparated B S hS p :=
  presheaf_pullbackDiagonal_of_diag B S hS p _ hF

/-- An algebraic space is separated over `S` if and only if its morphism to a terminal presheaf is
separated. -/
theorem isSeparatedOver_iff_isSeparated_of_isTerminal
    {F H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hH : IsTerminal H) (t : F ⟶ H) :
    IsSeparatedOver B S hS F ↔ IsSeparated B S hS t :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  (diagonalProp_iff_diag_of_isTerminal B S hS hH t).symm

/-- A morphism of the site is separated as a morphism of presheaves if and only if it is separated
as a morphism of schemes. -/
theorem isSeparated_yoneda_map_iff {a b : BigFppfOver B S hS} (m : a ⟶ b) :
    IsSeparated B S hS (yoneda.map m) ↔
      _root_.AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map m) :=
  have : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsClosedImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  (diagonalProp_yoneda_map_iff B S hS m).trans (_root_.AlgebraicGeometry.isSeparated_iff _).symm

/-- A morphism of the site between affine objects is separated. -/
theorem isSeparated_yoneda_map_of_isAffine {a b : BigFppfOver B S hS} (m : a ⟶ b)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hb : IsAffine ((BigFppfOver.toScheme B S hS).obj b)) :
    IsSeparated B S hS (yoneda.map m) :=
  (isSeparated_yoneda_map_iff B S hS m).2 <|
    have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map m) :=
      @_root_.AlgebraicGeometry.isAffineHom_of_isAffine _ _ _ ha hb
    _root_.AlgebraicGeometry.IsSeparated.of_isAffineHom _

/-! #### Relocalization to a larger base -/

section Relocalize

variable {S' : Scheme.{u}} (hS' : B.Contains S') (k : B.obj hS ⟶ B.obj hS')

/-- Separatedness is kept by relocalization to a larger base. -/
theorem isSeparated_relocalize {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : F ⟶ G}
    (h : IsSeparated B S hS p) :
    IsSeparated B S' hS' ((OverShriek.relocalizePresheafFunctor k).map p) :=
  DiagonalProp.relocalize B S hS hS' k h

/-- A morphism with representable relative diagonal is separated if it is so after relocalization to
a larger base. -/
theorem isSeparated_of_relocalize {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : F ⟶ G}
    (hrep : yoneda.relativelyRepresentable (pullback.diagonal p))
    (h : IsSeparated B S' hS' ((OverShriek.relocalizePresheafFunctor k).map p)) :
    IsSeparated B S hS p :=
  DiagonalProp.of_relocalize B S hS hS' k hrep h

end Relocalize

section Absolute


/-- For an affine object `T`, the base change of `f` to `T` is separated if and only if the
algebraic space `X ×[Y] T` is separated. -/
theorem isSeparated_pullbackSnd_iff_isAbsolutelySeparated
    (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y) (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) (g : yoneda.obj T ⟶ Y) :
    IsSeparated B S hS (pullback.snd f g) ↔
      IsAbsolutelySeparated B S hS (pullback f g) :=
  diagonalProp_pullbackSnd_iff_viewOverIntegers B S hS hX f
    (fun m ↦ have : _root_.AlgebraicGeometry.IsAffineHom m :=
        @_root_.AlgebraicGeometry.isAffineHom_of_isAffine _ _ _ hT inferInstance
      (_root_.AlgebraicGeometry.IsSeparated.of_isAffineHom m).isClosedImmersion_diagonal) g

end Absolute

end AlgebraicGeometry.Space

end
