/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Category.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical

/-!
# The category of algebraic spaces over a scheme

The algebraic spaces over a scheme `S` of a big fppf site `B` form a full subcategory of the
presheaves on the big fppf site of `S`.  It contains the schemes over `S` and has fibre products,
which are those of presheaves.

## Main definitions

* `AlgebraicGeometry.AlgebraicSpaces`: the category of algebraic spaces over `S`.
* `AlgebraicGeometry.yonedaSpace`: the algebraic space represented by an object of the site.
* `AlgebraicGeometry.AlgebraicSpaces.fiberProduct`: the fibre product of algebraic spaces.
* `AlgebraicGeometry.SpacesOverSmallerBase`: algebraic spaces over `S'` with a morphism to `S`.

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_yoneda`: a scheme over `S` is an algebraic space over `S`.
* `AlgebraicGeometry.isAlgebraicSpace_of_isPullback`: a fibre product of two algebraic spaces over a
  sheaf with representable diagonal is an algebraic space.
* `AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct`: it is a fibre product in the
  category of algebraic spaces.
* `CategoryTheory.MorphismProperty.diag_pullback`: the diagonal of `X ×_Z Y` has a multiplicative
  property that is stable under base change if the diagonals of `X` and `Y` have it.

## References

* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 025Z](https://stacks.math.columbia.edu/tag/025Z)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
* [Stacks Project, Tag 04T9](https://stacks.math.columbia.edu/tag/04T9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

/-! ### Diagonals of fibre products -/

namespace MorphismProperty

variable {C : Type u} [Category.{v} C] [Limits.HasTerminal C] [Limits.HasBinaryProducts C]
  [Limits.HasPullbacks C]

/-- The absolute diagonal of `X` has a property that is invariant under isomorphisms if and only if
the relative diagonal of `X` over the terminal object has it. -/
theorem diag_iff_diagonal_terminal (P : MorphismProperty C) [P.RespectsIso] (X : C) :
    P (Limits.diag X) ↔ P.diagonal (terminal.from X) := by
  rw [show Limits.diag X
      = pullback.diagonal (terminal.from X) ≫ (prodIsoPullback X X).inv from by cat_disch,
    P.cancel_right_of_respectsIso]
  rfl

/-- If the absolute diagonals of `X` and `Y` have a multiplicative property that is stable under
base change, then so has the absolute diagonal of `X ×_Z Y`. -/
theorem diag_pullback (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (hX : P (Limits.diag X)) (hY : P (Limits.diag Y)) :
    P (Limits.diag (pullback f g)) := by
  let m : pullback f g ⟶ pullback (terminal.from X) (terminal.from Y) :=
    pullback.lift (pullback.fst f g) (pullback.snd f g) (terminal.hom_ext _ _)
  have hm : Mono m := by
    refine ⟨fun {W} a b hab ↦ pullback.hom_ext ?_ ?_⟩
    · simpa [m, pullback.lift_fst] using hab =≫ pullback.fst (terminal.from X) (terminal.from Y)
    · simpa [m, pullback.lift_snd] using hab =≫ pullback.snd (terminal.from X) (terminal.from Y)
  have hmd : P.diagonal m := by
    rw [MorphismProperty.diagonal_iff]
    exact P.of_isIso _
  refine (P.diag_iff_diagonal_terminal _).mpr ?_
  rw [show terminal.from (pullback f g)
      = m ≫ (pullback.fst (terminal.from X) (terminal.from Y) ≫ terminal.from X) from
    terminal.hom_ext _ _]
  exact P.diagonal.comp_mem _ _ hmd (P.diagonal.comp_mem _ _
    (P.diagonal.pullback_fst _ _ ((P.diag_iff_diagonal_terminal Y).mp hY))
    ((P.diag_iff_diagonal_terminal X).mp hX))

end MorphismProperty

namespace Over

/-- An object of a slice category is initial if its underlying object is. -/
noncomputable def isInitialOfIsInitialLeft {C : Type*} [Category C] {T : C} {Y : Over T}
    (hY : IsInitial Y.left) : IsInitial Y :=
  letI : ∀ Z : Over T, Unique (Y ⟶ Z) := fun Z ↦
    { default := Over.homMk (hY.to Z.left) (hY.hom_ext _ _)
      uniq := fun _ ↦ Over.OverMorphism.ext (hY.hom_ext _ _) }
  IsInitial.ofUnique Y

end Over

end CategoryTheory

namespace AlgebraicGeometry

/-- An object of a big fppf site is initial if its underlying scheme is. -/
noncomputable def BigFppfSite.isInitialOfInclusion (B : BigFppfSite.{u}) {X : B.Schemes}
    (hX : IsInitial (B.inclusion.obj X)) : IsInitial X :=
  IsInitial.ofUniqueHom (fun Y ↦ B.inclusion.preimage (hX.to (B.inclusion.obj Y)))
    fun _ _ ↦ B.inclusion.map_injective (hX.hom_ext _ _)

/-! ### Schemes as algebraic spaces -/

/-- If a property of morphisms of the site holds for isomorphisms, then it holds for every
represented base change of an isomorphism of presheaves. -/
private theorem presheaf_of_isIso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty (BigFppfOver B S hS))
    (hP : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso f → P f) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : X ⟶ Y) [IsIso e] : P.presheaf e := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro A C g fst snd hpb
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  exact hP snd (Yoneda.fullyFaithful.isIso_of_isIso_map snd)

/-- If a property of morphisms of the site holds for isomorphisms, then it holds for every
represented base change of the identity of a representable presheaf. -/
theorem presheaf_id_of_iso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (P : MorphismProperty (BigFppfOver B S hS))
    (hP : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso f → P f) (T : BigFppfOver B S hS) :
    P.presheaf (𝟙 (yoneda.obj T)) :=
  presheaf_of_isIso B S hS P hP _

/-- **Stacks 025Z.** The presheaf represented by a scheme over `S` is an algebraic space over `S`.
-/
@[stacks 025Z]
theorem isAlgebraicSpace_yoneda (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) : IsAlgebraicSpace B S hS (yoneda.obj T) := by
  have hSheaf : Presheaf.IsSheaf (BigFppfOver.topology B S hS) (yoneda.obj T) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hDiag : yoneda.relativelyRepresentable (diag (yoneda.obj T)) := by
    apply (Functor.relativelyRepresentable.diag_iff
      (F := yoneda) (X := yoneda.obj T)).2
    intro U g
    simpa using Functor.relativelyRepresentable.map yoneda (yoneda.preimage g)
  refine ⟨hSheaf, hDiag, T, 𝟙 (yoneda.obj T), ?_, ?_⟩
  all_goals
    refine presheaf_id_of_iso B S hS _ (fun X Y f _ ↦ ?_) T
    dsimp only [MorphismProperty.inverseImage]
    infer_instance

/-- A presheaf that is isomorphic to an algebraic space over `S` is an algebraic space over `S`. -/
theorem isAlgebraicSpace_of_iso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) (hG : IsAlgebraicSpace B S hS G) :
    IsAlgebraicSpace B S hS F := by
  refine ⟨(Presheaf.isSheaf_of_iso_iff
    (J := BigFppfOver.topology B S hS) e).mpr hG.isSheaf, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := yoneda.relativelyRepresentable)
      (diag F) (prod.map e.hom e.hom)).mp (by simpa only [prod.diag_map] using
      ((MorphismProperty.cancel_left_of_respectsIso (P := yoneda.relativelyRepresentable)
      e.hom (diag G)).mpr hG.diagonal_representable))
  · obtain ⟨U, f, hfs, hfe⟩ := hG.exists_atlas
    exact ⟨U, f ≫ e.inv,
      MorphismProperty.RespectsIso.postcomp _ e.inv f hfs,
      MorphismProperty.RespectsIso.postcomp _ e.inv f hfe⟩

/-! ### The category of algebraic spaces -/

/-- **Stacks 02X2.** The category of algebraic spaces over a scheme `S` of a big fppf site. -/
@[stacks 02X2 "the category of algebraic spaces over the base"]
abbrev AlgebraicSpaces (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :=
  ObjectProperty.FullSubcategory
    (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F)

/-- The algebraic space represented by an object of the big fppf site of `S`. -/
noncomputable abbrev yonedaSpace (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (T : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩

/-- **Stacks 04SG.** For a morphism `g : S ⟶ S'` of a big fppf site, the category of algebraic
spaces over `S'` with a morphism to the space represented by `S`. -/
@[stacks 04SG "the category of algebraic spaces with a morphism to the smaller base"]
abbrev SpacesOverSmallerBase (B : BigFppfSite.{u}) (S S' : Scheme.{u})
    (hS : B.Contains S) (hS' : B.Contains S') (g : B.obj hS ⟶ B.obj hS') :=
  ObjectProperty.FullSubcategory
    (fun X : Over (yoneda.obj (Over.mk g) : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u) ↦
      IsAlgebraicSpace B S' hS' X.left)

/-! ### Fibre products -/

section FibreProduct

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Morphisms of the big fppf site of `S` with surjective underlying morphism of schemes are stable
under composition. -/
instance siteSurjectiveIsStableUnderComposition :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
  MorphismProperty.IsStableUnderComposition.inverseImage _

/-- Morphisms of the big fppf site of `S` with étale underlying morphism of schemes are stable under
composition. -/
instance siteEtaleIsStableUnderComposition :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
  MorphismProperty.IsStableUnderComposition.inverseImage _

/-- Representable surjective morphisms of presheaves are stable under base change. -/
private instance presheafSurjectiveIsStableUnderBaseChange :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
  MorphismProperty.relative_isStableUnderBaseChange _

/-- Representable étale morphisms of presheaves are stable under base change. -/
private instance presheafEtaleIsStableUnderBaseChange :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
  MorphismProperty.relative_isStableUnderBaseChange _

/-- **[Stacks, Tag 04T9].** Let `F` and `G` be algebraic spaces over `S`, and let `H` be a sheaf on
the big fppf site of `S` with representable diagonal. Then a fibre product `Z` of `F` and `G` over
`H` is an algebraic space over `S`. -/
@[stacks 04T9]
theorem isAlgebraicSpace_of_isPullback {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F G H Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hHsheaf : Presheaf.IsSheaf (BigFppfOver.topology B S hS) H)
    (hHdiag : yoneda.relativelyRepresentable (diag H))
    {f : F ⟶ H} {g : G ⟶ H} {p : Z ⟶ F} {q : Z ⟶ G} (hZ : IsPullback p q f g) :
    IsAlgebraicSpace B S hS Z := by
  refine isAlgebraicSpace_of_iso B S hS hZ.isoPullback
    ⟨Presheaf.isSheaf_pullback _ f g hF.isSheaf hG.isSheaf hHsheaf,
      MorphismProperty.diag_pullback yoneda.relativelyRepresentable f g
        hF.diagonal_representable hG.diagonal_representable, ?_⟩
  obtain ⟨U, a, haS, haE⟩ := hF.exists_atlas
  obtain ⟨V, b, hbS, hbE⟩ := hG.exists_atlas
  let _ : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hrep : yoneda.relativelyRepresentable (a ≫ f) :=
    Functor.relativelyRepresentable.of_diag hHdiag (a ≫ f)
  refine ⟨hrep.pullback (b ≫ g), (hrep.isPullback (b ≫ g)).isoPullback.hom ≫
    pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 H) (by simp) (by simp), ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.precomp _ _ _
      (MorphismProperty.pullbackMap haS hbS rfl rfl)
  · exact MorphismProperty.RespectsIso.precomp _ _ _
      (MorphismProperty.pullbackMap haE hbE rfl rfl)

/-- **[Stacks, Tag 02X2].** The presheaf fibre product of two algebraic spaces over an algebraic
space is an algebraic space. -/
@[stacks 02X2 "algebraicity of the fibre product",
  stacks 0EPL "the fibre product is an algebraic space"]
theorem isAlgebraicSpace_pullback {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ H) (g : G ⟶ H) (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H) :
    IsAlgebraicSpace B S hS (pullback f g) :=
  isAlgebraicSpace_of_isPullback hF hG hH.isSheaf hH.diagonal_representable
    (IsPullback.of_hasPullback f g)

namespace Space

/-- Every represented base change of an isomorphism of presheaves is étale. -/
theorem presheaf_etale_of_iso {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : X ≅ Y) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e.hom := by
  refine presheaf_of_isIso B S hS _ (fun X Y f _ ↦ ?_) e.hom
  dsimp only [MorphismProperty.inverseImage]
  infer_instance

end Space

namespace AlgebraicSpaces

/-- The fibre product of algebraic spaces, formed in presheaves. -/
noncomputable def fiberProduct {F G H : AlgebraicSpaces B S hS} (f : F ⟶ H) (g : G ⟶ H) :
    AlgebraicSpaces B S hS :=
  ⟨pullback f.hom g.hom,
    isAlgebraicSpace_pullback B S hS f.hom g.hom F.property G.property H.property⟩

/-- **Stacks 02X2.** The presheaf fibre product of two algebraic spaces is a fibre product in the
category of algebraic spaces. -/
@[stacks 02X2 "universal property among algebraic spaces", stacks 04P9 "the lower-left square",
  stacks 0450 "the lower-left square for the projections"]
theorem isPullback_fiberProduct {F G H : AlgebraicSpaces B S hS} (f : F ⟶ H) (g : G ⟶ H) :
    IsPullback (ObjectProperty.homMk (pullback.fst f.hom g.hom) : fiberProduct B S hS f g ⟶ F)
      (ObjectProperty.homMk (pullback.snd f.hom g.hom) : fiberProduct B S hS f g ⟶ G) f g :=
  IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ pullback.condition)
    (by simpa [fiberProduct] using IsPullback.of_hasPullback f.hom g.hom)

/-- A cartesian square of algebraic spaces is a cartesian square of presheaves. -/
theorem isPullback_hom {F G H P : AlgebraicSpaces B S hS} {f : F ⟶ H} {g : G ⟶ H}
    {fst : P ⟶ F} {snd : P ⟶ G} (sq : IsPullback fst snd f g) :
    IsPullback fst.hom snd.hom f.hom g.hom := by
  have c := isPullback_fiberProduct B S hS f g
  let e := c.isoIsPullback F G sq
  exact IsPullback.of_iso_pullback ⟨congrArg (fun k ↦ k.hom) sq.w⟩
    { hom := e.inv.hom, inv := e.hom.hom,
      hom_inv_id := congrArg (fun k ↦ k.hom) e.inv_hom_id,
      inv_hom_id := congrArg (fun k ↦ k.hom) e.hom_inv_id }
    (congrArg (fun k ↦ k.hom) (c.isoIsPullback_inv_fst F G sq))
    (congrArg (fun k ↦ k.hom) (c.isoIsPullback_inv_snd F G sq))

/-- The category of algebraic spaces over a scheme has fibre products. -/
@[stacks 043C "fibre products of algebraic spaces"]
instance hasPullbacks : HasPullbacks (AlgebraicSpaces B S hS) :=
  have {F G H : AlgebraicSpaces B S hS} (f : F ⟶ H) (g : G ⟶ H) : HasPullback f g :=
    (isPullback_fiberProduct B S hS f g).hasPullback
  hasPullbacks_of_hasLimit_cospan _

end AlgebraicSpaces

end FibreProduct

end AlgebraicGeometry
