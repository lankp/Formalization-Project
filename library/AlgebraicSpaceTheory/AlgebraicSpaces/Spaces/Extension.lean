/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Extension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ExtensionEvaluation
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeReflectsRepresentable
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict

/-!
# Extension of algebraic spaces along a change of base scheme

Let `h : W ⟶ S` be a morphism of a big fppf site, and let `Λ_h` be the presheaf-level extension
along `h`, from the big fppf site of `W` to that of `S`.  It preserves and reflects fibre products,
and it sends the presheaf of a scheme `U` over `W` to that of `U` over `S`.  So the charts of
`Λ_h F` are the extensions of the charts of `F`, with the same base changes, and `Λ_h` carries
algebraic spaces over `W` to algebraic spaces over `S`.

## Main definitions

* `AlgebraicGeometry.relocalizedYonedaIso`: the extension of a representable presheaf.
* `AlgebraicGeometry.relocalizeChart`: the extension of a chart of `F`, a chart of `Λ_h F`.

## Main results

* `AlgebraicGeometry.exists_relocalizeChart`: every chart of `Λ_h F` is the extension of a chart.
* `AlgebraicGeometry.presheaf_relocalizeChart_iff`: a chart and its extension have the same
  properties.
* `AlgebraicGeometry.isAlgebraicSpace_viewOver`: `Λ_h` carries algebraic spaces to algebraic spaces.
* `AlgebraicGeometry.isAlgebraicSpace_extend`: the same for every left adjoint of restriction.

## References

* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

/-! ### Exactness and faithfulness of the extension -/

section Extension

variable {C : Type u} [Category.{v} C] {V U : C} (g : V ⟶ U)

private theorem overMap_faithful : (Over.map g).Faithful :=
  have _ : (Over.map g ⋙ Over.forget U).Faithful :=
    inferInstanceAs (Over.forget V).Faithful
  Functor.Faithful.of_comp (Over.map g) (Over.forget U)

/-- The presheaf-level extension along a morphism is faithful. -/
theorem relocalizePresheaf_faithful : (OverShriek.relocalizePresheafFunctor g).Faithful :=
  have _ := overMap_faithful (yoneda.map g)
  inferInstanceAs ((OverShriek.presheafEquivalence (U := V)).functor ⋙
    Over.map (yoneda.map g) ⋙ (OverShriek.presheafEquivalence (U := U)).inverse).Faithful

/-- A section over `W` of the extension of the presheaf of `A : Over V` is determined by its
underlying morphism `W.left ⟶ A.left`. -/
theorem relocalizePresheafFunctor_yoneda_ext {A : Over V} {W : (Over U)ᵒᵖ}
    {x y : ((OverShriek.relocalizePresheafFunctor g).obj (yoneda.obj A)).obj W}
    (h : Over.Hom.left x.1.2 = Over.Hom.left y.1.2) : x = y := by
  obtain ⟨⟨ψ, k⟩, hψ⟩ := x
  obtain ⟨⟨ψ', k'⟩, hψ'⟩ := y
  obtain rfl : ψ = ψ' :=
    (Over.w k).symm.trans ((congrArg (· ≫ A.hom) h).trans (Over.w k'))
  obtain rfl : k = k' := Over.OverMorphism.ext h
  rfl

end Extension

/-! ### The extension of a representable presheaf -/

/-- The extension of the presheaf of a scheme `U` over `S` along `g : S ⟶ S'` is represented by `U`
over `S'`. -/
noncomputable def relocalizedYonedaRepresentableBy
    (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (U : BigFppfOver B (B.inclusion.obj S) S.property) :
    ((OverShriek.relocalizePresheafFunctor g).obj (yoneda.obj U)).RepresentableBy
      (Over.mk (U.hom ≫ g)) where
  homEquiv :=
    { toFun := fun k ↦ ⟨⟨k.left ≫ U.hom, Over.homMk k.left rfl⟩,
        (Category.assoc _ _ _).trans (Over.w k)⟩
      invFun := fun x ↦
        let l : Over.mk x.1.1 ⟶ U := x.1.2
        Over.homMk l.left
          ((Category.assoc l.left U.hom g).symm.trans ((congrArg (· ≫ g) (Over.w l)).trans x.2))
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ relocalizePresheafFunctor_yoneda_ext g rfl }
  homEquiv_comp _ _ := rfl

/-- **Part (2) of [Stacks, Tag 03I4].** The extension along `g : S ⟶ S'` of the presheaf of a scheme
`U` over `S` is the presheaf of `U` over `S'`. -/
noncomputable def relocalizedYonedaIso
    (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (U : BigFppfOver B (B.inclusion.obj S) S.property) :
    (OverShriek.relocalizePresheafFunctor g).obj (yoneda.obj U) ≅
      yoneda.obj ((Over.map g).obj U) :=
  (Functor.representableByEquiv (relocalizedYonedaRepresentableBy B S S' g U)).symm

/-- `AlgebraicGeometry.relocalizedYonedaIso` is natural in `U`. -/
theorem relocalizedYonedaIso_naturality
    (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    {U V : BigFppfOver B (B.inclusion.obj S) S.property} (k : U ⟶ V) :
    (OverShriek.relocalizePresheafFunctor g).map (yoneda.map k) ≫
        (relocalizedYonedaIso B S S' g V).hom =
      (relocalizedYonedaIso B S S' g U).hom ≫ yoneda.map ((Over.map g).map k) := by
  ext W ⟨⟨ψ, f⟩, hψ⟩
  rfl

/-! ### The charts of an extension -/

section Charts

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- The extension of a chart `a : yoneda.obj U ⟶ F`, a morphism to `Λ_h F` from the presheaf of `U`
over `S`. -/
noncomputable def relocalizeChart {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B W hW} (a : yoneda.obj U ⟶ F) :
    yoneda.obj ((Over.map h).obj U) ⟶ (OverShriek.relocalizePresheafFunctor h).obj F :=
  (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h U).inv ≫
    (OverShriek.relocalizePresheafFunctor h).map a

/-- The structure morphism of a scheme `U` over `W`, as a morphism over `S`. -/
def relocalizeOverHom (U : BigFppfOver B W hW) : (Over.map h).obj U ⟶ Over.mk h :=
  Over.homMk U.hom rfl

/-- If the structure morphism of `U'` over `S` is `ψ ≫ h`, then `U'` is the scheme `ψ : U' ⟶ W`
viewed over `S`. -/
def relocalizeBaseHom {U' : BigFppfOver B S hS} {ψ : U'.left ⟶ B.obj hW}
    (hψ : ψ ≫ h = U'.hom) : U' ⟶ (Over.map h).obj (Over.mk ψ) :=
  Over.homMk (𝟙 U'.left) (by simpa using hψ)

/-- `AlgebraicGeometry.relocalizeBaseHom` is an isomorphism. -/
instance isIso_relocalizeBaseHom {U' : BigFppfOver B S hS} {ψ : U'.left ⟶ B.obj hW}
    (hψ : ψ ≫ h = U'.hom) : IsIso (relocalizeBaseHom B W S hW hS h hψ) :=
  inferInstanceAs (IsIso (Over.isoMk (Iso.refl _) (by simpa using hψ) :
    U' ≅ (Over.map h).obj (Over.mk ψ)).hom)

/-- `AlgebraicGeometry.relocalizeBaseHom` is the identity on underlying schemes. -/
theorem relocalizeBaseHom_left {U' : BigFppfOver B S hS} {ψ : U'.left ⟶ B.obj hW}
    (hψ : ψ ≫ h = U'.hom) : (relocalizeBaseHom B W S hW hS h hψ).left = 𝟙 U'.left :=
  rfl

/-- The inverse of `AlgebraicGeometry.relocalizeBaseHom` is the identity on underlying schemes. -/
theorem inv_relocalizeBaseHom_left {U' : BigFppfOver B S hS} {ψ : U'.left ⟶ B.obj hW}
    (hψ : ψ ≫ h = U'.hom) :
    (inv (relocalizeBaseHom B W S hW hS h hψ)).left = 𝟙 U'.left := by
  have hh := congrArg Over.Hom.left (IsIso.hom_inv_id (relocalizeBaseHom B W S hW hS h hψ))
  rw [Over.comp_left, relocalizeBaseHom_left] at hh
  simpa using hh

/-- Every chart `a'` of `Λ_h F` is the extension of a chart of `F`: the structure morphism of its
source factors through some `ψ : U' ⟶ W`, and `a'` is the extension of a chart of `F` on `ψ`. -/
theorem exists_relocalizeChart {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    (U' : BigFppfOver B S hS)
    (a' : yoneda.obj U' ⟶ (OverShriek.relocalizePresheafFunctor h).obj F) :
    ∃ (ψ : U'.left ⟶ B.obj hW) (hψ : ψ ≫ h = U'.hom) (a : yoneda.obj (Over.mk ψ) ⟶ F),
      a' = yoneda.map (relocalizeBaseHom B W S hW hS h hψ) ≫
        relocalizeChart B W S hW hS h a := by
  obtain ⟨⟨⟨ψ, s⟩, hψ⟩, hx⟩ : ∃ x, yonedaEquiv a' = x := ⟨_, rfl⟩
  let m := relocalizeBaseHom B W S hW hS h hψ
  refine ⟨ψ, hψ, yonedaEquiv.symm s, yonedaEquiv.injective (hx.trans (Subtype.ext ?_))⟩
  exact (OverShriek.sigmaMk_eq_self F s
    (Over.homMk (𝟙 U' ≫ m).left rfl : Over.mk ((𝟙 U' ≫ m).left ≫ ψ) ⟶ Over.mk ψ)
    (congrArg Over.Hom.left (Category.id_comp m))).symm

/-- The extension of a chart on `U`, followed by the structural morphism of `Λ_h F`, is the
structure morphism of `U` over `W`. -/
theorem relocalizeChart_comp_relocalizeToYoneda {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B W hW} (a : yoneda.obj U ⟶ F) :
    relocalizeChart B W S hW hS h a ≫ OverShriek.relocalizeToYoneda h F =
      yoneda.map (relocalizeOverHom B W S hW hS h U) := by
  ext V k
  exact Over.OverMorphism.ext rfl

/-- The structural morphism of an extension is natural. -/
theorem relocalizeToYoneda_naturality {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : F ⟶ G) :
    (OverShriek.relocalizePresheafFunctor h).map k ≫ OverShriek.relocalizeToYoneda h G =
      OverShriek.relocalizeToYoneda h F := by
  ext V x
  exact Over.OverMorphism.ext rfl

/-- The extension of charts is compatible with composition with a morphism of presheaves. -/
theorem relocalizeChart_comp {F G : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B W hW} (a : yoneda.obj U ⟶ F) (k : F ⟶ G) :
    relocalizeChart B W S hW hS h a ≫ (OverShriek.relocalizePresheafFunctor h).map k =
      relocalizeChart B W S hW hS h (a ≫ k) := by
  simp [relocalizeChart]

/-- The extension of charts is compatible with composition with a morphism of schemes over `W`. -/
theorem relocalizeChart_naturality {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U V : BigFppfOver B W hW} (m : U ⟶ V) (b : yoneda.obj V ⟶ F) :
    yoneda.map ((Over.map h).map m) ≫ relocalizeChart B W S hW hS h b =
      relocalizeChart B W S hW hS h (yoneda.map m ≫ b) := by
  have hnat := relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h m
  simp only [relocalizeChart, Functor.map_comp, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]

/-- A chart is determined by its extension. -/
theorem relocalizeChart_injective {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {U : BigFppfOver B W hW} :
    Function.Injective (relocalizeChart B W S hW hS h : (yoneda.obj U ⟶ F) → _) := fun _ _ hab ↦
  have _ := relocalizePresheaf_faithful h
  (OverShriek.relocalizePresheafFunctor h).map_injective ((cancel_epi _).1 hab)

/-- The extension of a base change of a chart is a base change of the extended chart. -/
theorem isPullback_relocalizeChart {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U V T : BigFppfOver B W hW} {a : yoneda.obj U ⟶ F} {e : yoneda.obj V ⟶ F}
    {p : T ⟶ U} {r : T ⟶ V}
    (hp : IsPullback (yoneda.map p) (yoneda.map r) a e) :
    IsPullback (yoneda.map ((Over.map h).map p)) (yoneda.map ((Over.map h).map r))
      (relocalizeChart B W S hW hS h a) (relocalizeChart B W S hW hS h e) := by
  exact (hp.map (OverShriek.relocalizePresheafFunctor h)).of_iso
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T)
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h U)
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h V)
    (Iso.refl _) (relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h p)
    (relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h r)
    (by simp [relocalizeChart]) (by simp [relocalizeChart])

/-- A square of charts is a fibre product if its extension is one. -/
theorem isPullback_of_isPullback_relocalizeChart
    {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u}
    {U V T : BigFppfOver B W hW} {a : yoneda.obj U ⟶ F} {e : yoneda.obj V ⟶ F}
    {p : T ⟶ U} {r : T ⟶ V}
    (hp : IsPullback (yoneda.map ((Over.map h).map p)) (yoneda.map ((Over.map h).map r))
      (relocalizeChart B W S hW hS h a) (relocalizeChart B W S hW hS h e)) :
    IsPullback (yoneda.map p) (yoneda.map r) a e := by
  have _ : ReflectsLimitsOfShape WalkingCospan (OverShriek.relocalizePresheafFunctor h) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have w : yoneda.map p ≫ a = yoneda.map r ≫ e := by
    refine relocalizeChart_injective B W S hW hS h ?_
    rw [← relocalizeChart_naturality, ← relocalizeChart_naturality, hp.w]
  have hnat {A A' : BigFppfOver B W hW} (k : A ⟶ A') :
      yoneda.map ((Over.map h).map k) ≫
          (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h A').inv =
        (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h A).inv ≫
          (OverShriek.relocalizePresheafFunctor h).map (yoneda.map k) := by
    rw [Iso.comp_inv_eq, Category.assoc, relocalizedYonedaIso_naturality, Iso.inv_hom_id_assoc]
  exact IsPullback.of_map (OverShriek.relocalizePresheafFunctor h) w (hp.of_iso
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T).symm
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h U).symm
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h V).symm
    (Iso.refl _) (hnat p) (hnat r) (by simp [relocalizeChart]) (by simp [relocalizeChart]))

/-- A fibre product over `S` of the extensions of two charts `a` and `e` is a fibre product of `a`
and `e`, over `W`. -/
theorem exists_isPullback_of_isPullback_relocalizeChart
    {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {U V : BigFppfOver B W hW} {a : yoneda.obj U ⟶ F}
    {e : yoneda.obj V ⟶ F} {T' : BigFppfOver B S hS} {p' : T' ⟶ (Over.map h).obj U}
    {r' : T' ⟶ (Over.map h).obj V}
    (sq : IsPullback (yoneda.map p') (yoneda.map r')
      (relocalizeChart B W S hW hS h a) (relocalizeChart B W S hW hS h e)) :
    ∃ p : Over.mk (r'.left ≫ V.hom) ⟶ U,
      IsPullback (yoneda.map p)
        (yoneda.map (Over.homMk r'.left rfl : Over.mk (r'.left ≫ V.hom) ⟶ V)) a e := by
  have hw : p' ≫ relocalizeOverHom B W S hW hS h U = r' ≫ relocalizeOverHom B W S hW hS h V := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, ← relocalizeChart_comp_relocalizeToYoneda _ _ _ _ _ _ a,
      ← relocalizeChart_comp_relocalizeToYoneda _ _ _ _ _ _ e, ← Category.assoc, ← Category.assoc,
      sq.w]
  let p : Over.mk (r'.left ≫ V.hom) ⟶ U := Over.homMk p'.left (congrArg Over.Hom.left hw)
  let ι : T' ⟶ (Over.map h).obj (Over.mk (r'.left ≫ V.hom)) :=
    relocalizeBaseHom B W S hW hS h ((Category.assoc _ _ _).trans (Over.w r'))
  have hp : ι ≫ (Over.map h).map p = p' := Over.OverMorphism.ext (Category.id_comp _)
  have hr : ι ≫ (Over.map h).map (Over.homMk r'.left rfl) = r' :=
    Over.OverMorphism.ext (Category.id_comp _)
  refine ⟨p, isPullback_of_isPullback_relocalizeChart B W S hW hS h
    (sq.of_iso (yoneda.mapIso (asIso ι)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp))⟩
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, asIso_hom, ← yoneda.map_comp, hp]
  · rw [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, asIso_hom, ← yoneda.map_comp, hr]

/-- The extension of a chart has a property `Q` of morphisms of schemes, tested after base change to
schemes, exactly when the chart has `Q`. -/
theorem presheaf_relocalizeChart_iff (Q : MorphismProperty Scheme.{u})
    [MorphismProperty.RespectsIso Q]
    {F : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} {U : BigFppfOver B W hW} (a : yoneda.obj U ⟶ F) :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
        (relocalizeChart B W S hW hS h a) ↔
      (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B W hW)).presheaf a := by
  refine ⟨fun ha ↦ MorphismProperty.relative.of_exists fun V e ↦ ?_,
    fun ha ↦ MorphismProperty.relative.of_exists fun V' e' ↦ ?_⟩
  · have sq := ha.1.isPullback' (relocalizeChart B W S hW hS h e)
    obtain ⟨p, hp⟩ := exists_isPullback_of_isPullback_relocalizeChart B W S hW hS h sq
    exact ⟨_, _, _, hp, ha.2 _ _ _ sq⟩
  · obtain ⟨ψ, hψ, e, rfl⟩ := exists_relocalizeChart B W S hW hS h V' e'
    have sq := ha.1.isPullback' e
    let ι := relocalizeBaseHom B W S hW hS h hψ
    exact ⟨_, yoneda.map ((Over.map h).map (ha.1.fst' e)), (Over.map h).map (ha.1.snd e) ≫ inv ι,
      (isPullback_relocalizeChart B W S hW hS h sq).of_iso (Iso.refl _) (Iso.refl _)
        (yoneda.mapIso (asIso ι)).symm (Iso.refl _) (by simp) (by simp) (by simp)
        (by simp [ι]),
      MorphismProperty.RespectsIso.postcomp
        (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)) (inv ι)
        ((Over.map h).map (ha.1.snd e)) (ha.2 _ _ _ sq)⟩

end Charts

/-! ### The extension of an algebraic space -/

/-- **Part (2) of [Stacks, Tag 03I5].** The extension along a morphism `g : S ⟶ S'` of a big fppf
site carries algebraic spaces over `S` to algebraic spaces over `S'`. -/
@[stacks 03I5 "part (2), algebraicity"]
theorem isAlgebraicSpace_viewOver (B : BigFppfSite.{u}) (S S' : Scheme.{u}) (hS : B.Contains S)
    (hS' : B.Contains S') (g : B.obj hS ⟶ B.obj hS')
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B S' hS' ((OverShriek.relocalizePresheafFunctor g).obj F) where
  isSheaf := isSheaf_relocalizePresheafFunctor B (B.obj hS) (B.obj hS') g ⟨F, hF.isSheaf⟩
  diagonal_representable := by
    have _ : HasBinaryProducts (BigFppfOver B S hS) :=
      Over.ConstructProducts.over_binaryProduct_of_pullback
    refine Functor.relativelyRepresentable.diag_of_map_from_obj fun V' e' ↦ ?_
    obtain ⟨ψ, hψ, e, rfl⟩ := exists_relocalizeChart B S S' hS hS' g V' e'
    refine MorphismProperty.RespectsIso.precomp yoneda.relativelyRepresentable _ _
      ((presheaf_relocalizeChart_iff B S S' hS hS' g ⊤ e).2 ⟨?_, fun _ _ _ _ _ _ ↦ trivial⟩).1
    exact Functor.relativelyRepresentable.of_diag hF.diagonal_representable e
  exists_atlas := by
    obtain ⟨U, q, hqs, hqe⟩ := hF.exists_atlas
    exact ⟨(Over.map g).obj U, relocalizeChart B S S' hS hS' g q,
      (presheaf_relocalizeChart_iff B S S' hS hS' g _ q).2 hqs,
      (presheaf_relocalizeChart_iff B S S' hS hS' g _ q).2 hqe⟩

/-- The extension along a morphism `g : S ⟶ S'` between objects of a big fppf site carries algebraic
spaces over `S` to algebraic spaces over `S'` ([Stacks, Tag 03I5]). -/
theorem Space.isAlgebraicSpace_relocalize (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    (F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B (B.inclusion.obj S) S.property F) :
    IsAlgebraicSpace B (B.inclusion.obj S') S'.property
      ((OverShriek.relocalizePresheafFunctor g).obj F) :=
  isAlgebraicSpace_viewOver B _ _ S.property S'.property g F hF

/-- If `R` is the fibre product with itself of a chart `q` of `F`, then `R` over `S'` is the fibre
product with itself of the extension of `q` along `g : S ⟶ S'`. -/
theorem Space.isPullback_relocalize_atlas (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    {F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u}
    {U R : BigFppfOver B (B.inclusion.obj S) S.property} {q : yoneda.obj U ⟶ F}
    {r₁ r₂ : R ⟶ U} (h : IsPullback (yoneda.map r₁) (yoneda.map r₂) q q) :
    IsPullback (yoneda.map ((Over.map g).map r₁)) (yoneda.map ((Over.map g).map r₂))
      (((OverShriek.relocalizeYonedaIso g).app U).inv ≫
        (OverShriek.relocalizePresheafFunctor g).map q)
      (((OverShriek.relocalizeYonedaIso g).app U).inv ≫
        (OverShriek.relocalizePresheafFunctor g).map q) :=
  (h.map (OverShriek.relocalizePresheafFunctor g)).of_iso ((OverShriek.relocalizeYonedaIso g).app R)
    ((OverShriek.relocalizeYonedaIso g).app U) ((OverShriek.relocalizeYonedaIso g).app U)
    (Iso.refl _) ((OverShriek.relocalizeYonedaIso g).hom.naturality r₁)
    ((OverShriek.relocalizeYonedaIso g).hom.naturality r₂) (by simp) (by simp)

/-- **Part (3) of [Stacks, Tag 03I4].** Every left adjoint of restriction along a morphism
`g : S ⟶ S'` of a big fppf site carries algebraic spaces over `S` to algebraic spaces over `S'`. -/
@[stacks 03I4 "extension_algebraic_space"]
theorem isAlgebraicSpace_extend
    (B : BigFppfSite.{u}) (S S' : B.Schemes) (g : S ⟶ S')
    {L : Sheaf (B.topology.over S) (Type u) ⥤
      Sheaf (B.topology.over S') (Type u)}
    (adj : L ⊣ (Over.map g).sheafPushforwardContinuous (Type u)
      (B.topology.over S) (B.topology.over S'))
    (F : (BigFppfOver B (B.inclusion.obj S) S.property)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B (B.inclusion.obj S) S.property F) :
    IsAlgebraicSpace B (B.inclusion.obj S') S'.property
      (L.obj (⟨F, hF.isSheaf⟩ : Sheaf (B.topology.over S) (Type u))).obj :=
  have _ := isIso_relocalizeOfRestricted B S S' g adj ⟨F, hF.isSheaf⟩
  isAlgebraicSpace_of_iso B _ S'.property
    (asIso (OverShriek.relocalizeOfRestricted g (adj.unit.app ⟨F, hF.isSheaf⟩).hom)).symm
    (isAlgebraicSpace_viewOver B _ _ S.property S'.property g F hF)

end AlgebraicGeometry

add_to_stacks 03I4 "restriction_evaluation"
  CategoryTheory.Functor.sheafPushforwardContinuous_obj_obj_obj
