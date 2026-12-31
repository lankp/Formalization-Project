/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/Groupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.AlgebraicSpace
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.WithSection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import Preliminaries.Tags.StacksAttribute

/-!
# The finite part of a groupoid in algebraic spaces

Let `(U, R, s, t, c, e, i)` be a groupoid in algebraic spaces over an algebraic space `B` over
a scheme `S`, and assume `s` and `t` are separated and locally of finite type. Writing `R_s`
for `R` seen over `U` through `s`, the finite part `U' = (R_s/U, e)_fin` is an algebraic space
étale over `U`, and inside `R ×_{s, U, g} U'` there is a universal open and closed subspace
`Z_univ` finite over `U'` which contains the base change of the unit. These two spaces carry a
groupoid structure `(U', Z_univ, s', t', c')` with a morphism of groupoids to `(U, R, s, t, c)`.

## Main definitions

* `AlgebraicGeometry.Space.FinitePartUniversalOpen`: the two structure spaces of the finite
  part of a groupoid, with the identification of the object space with `(R_s/U, e)_fin` and of
  the arrow space with the universal finite open subspace.

## Main results

* `AlgebraicGeometry.Space.finitePartUniversalOpen`: **Stacks 04RU, clauses (1) and (2)**, the
  construction of those two spaces for a groupoid whose source and target are separated and
  locally of finite type.

## Implementation notes

The object space is the section-containing open subspace `(R_s/U, e)_fin` of the finite part of
`s`, which is an algebraic space by Stacks 04QH and an open subspace by Stacks 04RR, and the
projection to `U` is étale as the composite of an open immersion with the étale projection of
Stacks 04QH. The arrow space is the open subspace of the pair of Stacks 04PC which corresponds,
under the bijection of Stacks 04PE, to the inclusion of the object space into the finite part of
`s`; it is closed by Stacks 04PH, and it contains the base change of the unit because every one
of its sections does.

The unit `e` is not a field of a groupoid in algebraic spaces here; it is the unique morphism
inducing the identity arrow at every test-scheme point, which is why it appears as a field
together with its characterisation.

The new target `t'` is obtained from the bijection of Stacks 04PE: translating a finite open
pair in the source fibre of an arrow `z` by `z` itself, which is an isomorphism of fibre
products built from the pointwise composition of Stacks 06K5, carries the universal pair over
`Z_univ` to another pair containing the unit, and the morphism it classifies lands in
`(R_s/U, e)_fin`. Composition `c'`, the identity and the inverse are likewise obtained by
lifting the pointwise operations of `R`, each lift being unique because an arrow of `Z_univ` is
determined by its source and its image in `R`.

## References

* [Stacks Project, Tag 04RU](https://stacks.math.columbia.edu/tag/04RU)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 04PD](https://stacks.math.columbia.edu/tag/04PD)
* [Stacks Project, Tag 04PE](https://stacks.math.columbia.edu/tag/04PE)
* [Stacks Project, Tag 04PH](https://stacks.math.columbia.edu/tag/04PH)
* [Stacks Project, Tag 04QH](https://stacks.math.columbia.edu/tag/04QH)
* [Stacks Project, Tag 04RR](https://stacks.math.columbia.edu/tag/04RR)
* [Stacks Project, Tag 06K5](https://stacks.math.columbia.edu/tag/06K5)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

/-- Discrete limits of presheaves on the big fppf site, given directly: instance search for
them times out under Lean v4.35.0. -/
local instance (priority := high) hasLimitsOfShape_discrete_presheaf_finitePartGroupoid
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S} (J : Type) :
    HasLimitsOfShape (Discrete J) ((AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

private noncomputable def identityArrow
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    (H : Deformation.GroupoidInFunctors ((AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ)) :
    H.objects ⟶ H.arrows := (Deformation.existsUnique_identity H).choose

private theorem identityArrow_spec
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    (H : Deformation.GroupoidInFunctors ((AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ)) :
    ∀ T x, (identityArrow H).app T x = H.identity T x :=
  (Deformation.existsUnique_identity H).choose_spec.1

private noncomputable def identitySection
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B) : G.objects ⟶ G.arrows :=
  ObjectProperty.homMk (identityArrow G.toGroupoidInFunctors)

/-- The identity arrow at `x` has source and target `x`. -/
private theorem identityArrow_source_target
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    (H : Deformation.GroupoidInFunctors ((AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ))
    (T) (x) : H.source.app T ((identityArrow H).app T x) = x ∧
      H.target.app T ((identityArrow H).app T x) = x := by
  let : Groupoid (H.objects.obj T) := H.evaluationGroupoid T
  rw [identityArrow_spec H T x]
  exact (H.evaluationArrowEquiv T x x (𝟙 x)).2

private theorem identitySection_source
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B) :
    (identitySection G).hom ≫ G.source.hom = 𝟙 G.objects.obj := by
  ext V x
  exact (identityArrow_source_target G.toGroupoidInFunctors V x).1

private theorem identitySection_spec
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B) :
    ∀ T x, (identitySection G).hom.app T x =
      G.toGroupoidInFunctors.identity T x :=
  fun T x => identityArrow_spec G.toGroupoidInFunctors T x

private theorem isEtale_of_openImmersion_aux {C : AlgebraicGeometry.BigFppfSite.{u}}
    {S : Scheme.{u}} (hS : C.Contains S) :
    let Petale := MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (AlgebraicGeometry.BigFppfOver.toScheme C S hS)
    Petale.IsStableUnderComposition := by
  intro Petale
  let : MorphismProperty.IsStableUnderComposition
      (@Etale.{u} : MorphismProperty Scheme.{u}) := by
    refine ⟨?_⟩
    intro X Y Z f g hf hg
    let : Etale f := hf
    let : Etale g := hg
    exact Etale.etale_comp f g
  exact MorphismProperty.IsStableUnderComposition.inverseImage
    (F := AlgebraicGeometry.BigFppfOver.toScheme C S hS)

private theorem isEtale_of_openImmersion
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {F G : (AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (hf : AlgebraicGeometry.Space.IsOpenImmersion C S hS f) :
    AlgebraicGeometry.Space.IsEtale C S hS f := by
  let Popen := MorphismProperty.inverseImage
    (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
    (AlgebraicGeometry.BigFppfOver.toScheme C S hS)
  let Petale := MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u})
    (AlgebraicGeometry.BigFppfOver.toScheme C S hS)
  have hle : Popen ≤ Petale := by
    intro X Y g hg
    change AlgebraicGeometry.IsOpenImmersion
      ((AlgebraicGeometry.BigFppfOver.toScheme C S hS).map g) at hg
    let : AlgebraicGeometry.IsOpenImmersion
        ((AlgebraicGeometry.BigFppfOver.toScheme C S hS).map g) := hg
    change Etale ((AlgebraicGeometry.BigFppfOver.toScheme C S hS).map g)
    infer_instance
  have hpres : Petale.presheaf f := by
    refine ⟨hf.1, ?_⟩
    intro X Y g fst snd hpull
    exact hle snd (hf.2 g fst snd hpull)
  have hcomp : Petale.IsStableUnderComposition := isEtale_of_openImmersion_aux hS
  let : Petale.IsStableUnderComposition := hcomp
  let : Petale.presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition Petale
  intro X φ hφ
  exact MorphismProperty.comp_mem Petale.presheaf φ f hφ hpres

private theorem finiteOpenSubspaceEquiv_base
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (T : AlgebraicGeometry.AlgebraicSpaces C S hS)
    (v : T.obj ⟶ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).toFunctor) :
    ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom =
      v ≫ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).baseMap := by
  let P := AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f
  ext V x
  let g : yoneda.obj V.unop ⟶ T.obj := yonedaEquiv.symm x
  have hs := (finiteOpenSubspaceEquiv C S hS f T).2 v V.unop g
  have hb := congrArg yonedaEquiv hs.1
  rw [yonedaEquiv_comp] at hb
  have hg : yonedaEquiv g = x := Equiv.apply_symm_apply _ _
  rw [hg] at hb
  have hp := congrArg yonedaEquiv (P.baseMap_spec V.unop (v.app V x))
  exact hb.symm.trans (by simpa using hp.symm)

private theorem containsSection_of_range_le_aux1 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {X : AlgebraicSpaces C S hS} {Y : AlgebraicGeometry.AlgebraicSpaces C S hS}
    {f : X ⟶ Y} {σ : Y ⟶ X} (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj)
    {T : AlgebraicGeometry.AlgebraicSpaces C S hS} {pair : FiniteOpenSubspace C S hS f T}
    {V : (BigFppfOver C S hS)ᵒᵖ}
    {xP : (fun (X : Type u) ↦ X) ((finiteOpenSubspacePresheaf C S hS f).toFunctor.obj V)} :
    let iUnit : T.obj ⟶ pullback pair.toBase.hom f.hom :=
      pullback.lift (𝟙 T.obj) (pair.toBase.hom ≫ σ.hom)
        (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id])
    let U := V.unop
    ∀ (g : schemeSpace U ⟶ T),
    let p := (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U xP
    ∀ (w : (schemeSpace U).obj ⟶
      (((finiteOpenSubspacePresheaf C S hS f).sections U) xP).subspace.toFunctor)
      (j : p.subspace.toFunctor ⟶ pair.subspace.toFunctor),
    IsPullback (p.subspace.ι ≫ pullback.fst p.toBase.hom f.hom) j g.hom
      (pair.subspace.ι ≫ pullback.fst pair.toBase.hom f.hom) →
    w ≫ p.subspace.ι =
      pullback.lift (𝟙 (schemeSpace U).obj) (p.toBase.hom ≫ σ.hom)
      (of_eq_true
      (Eq.trans
      (congr (congrArg Eq (Category.id_comp p.toBase.hom))
      (Eq.trans (Category.assoc p.toBase.hom σ.hom f.hom)
      (Eq.trans (congrArg (CategoryStruct.comp p.toBase.hom) hσ)
      (Category.comp_id p.toBase.hom))))
      (eq_self p.toBase.hom))) →
    (w ≫ j ≫ pair.subspace.ι) ≫ pullback.fst pair.toBase.hom f.hom =
      (g.hom ≫ iUnit) ≫ pullback.fst pair.toBase.hom f.hom := by
  intro iUnit U g p w j hpb hval
  calc
    (w ≫ j ≫ pair.subspace.ι) ≫
        pullback.fst pair.toBase.hom f.hom =
        w ≫ (j ≫ pair.subspace.ι ≫
          pullback.fst pair.toBase.hom f.hom) := by
            simp only [Category.assoc]
    _ = w ≫ (p.subspace.ι ≫ pullback.fst p.toBase.hom f.hom ≫ g.hom) :=
          congrArg (fun k => w ≫ k) hpb.w.symm
    _ = (w ≫ p.subspace.ι) ≫
          pullback.fst p.toBase.hom f.hom ≫ g.hom := by
          simp only [Category.assoc]
    _ = pullback.lift (𝟙 (AlgebraicGeometry.schemeSpace U).obj)
          (p.toBase.hom ≫ σ.hom) (by
            simp only [Category.id_comp, Category.assoc, Category.comp_id,
              hσ]) ≫
          pullback.fst p.toBase.hom f.hom ≫ g.hom := by rw [hval]
    _ = 𝟙 (AlgebraicGeometry.schemeSpace U).obj ≫ g.hom := by
          calc
            _ = (pullback.lift (𝟙 (AlgebraicGeometry.schemeSpace U).obj)
                (p.toBase.hom ≫ σ.hom) (by
                  simp only [Category.id_comp, Category.assoc, Category.comp_id,
                    hσ]) ≫
                pullback.fst p.toBase.hom f.hom) ≫ g.hom := by
                  simp only [← Category.assoc]
            _ = 𝟙 (AlgebraicGeometry.schemeSpace U).obj ≫ g.hom := by
                  rw [pullback.lift_fst]
    _ = (g.hom ≫ iUnit) ≫
          pullback.fst pair.toBase.hom f.hom := by
          simp [iUnit, Category.assoc]

private theorem containsSection_of_range_le_aux2 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS} {f : X ⟶ Y} {σ : Y ⟶ X}
    (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj) {T : AlgebraicGeometry.AlgebraicSpaces C S hS}
    {pair : FiniteOpenSubspace C S hS f T} {V : (BigFppfOver C S hS)ᵒᵖ}
    {xP : (fun (X : Type u) ↦ X) ((finiteOpenSubspacePresheaf C S hS f).toFunctor.obj V)} :
    let iUnit : T.obj ⟶ pullback pair.toBase.hom f.hom :=
      pullback.lift (𝟙 T.obj) (pair.toBase.hom ≫ σ.hom)
        (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id])
    let U := V.unop
    ∀ (g : schemeSpace U ⟶ T),
    let p := (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U xP
    ∀ (w : (schemeSpace U).obj ⟶
      (((finiteOpenSubspacePresheaf C S hS f).sections U) xP).subspace.toFunctor),
    p.toBase.hom = g.hom ≫ pair.toBase.hom →
    ∀ (j : p.subspace.toFunctor ⟶ pair.subspace.toFunctor),
    IsPullback (p.subspace.ι ≫ pullback.fst p.toBase.hom f.hom) j g.hom
      (pair.subspace.ι ≫ pullback.fst pair.toBase.hom f.hom) →
    j ≫ pair.subspace.ι ≫ pullback.snd pair.toBase.hom f.hom =
      p.subspace.ι ≫ pullback.snd p.toBase.hom f.hom →
    (w ≫ p.subspace.ι) =
      pullback.lift (𝟙 (AlgebraicGeometry.schemeSpace U).obj)
      (p.toBase.hom ≫ σ.hom) (by
      simp only [Category.id_comp, Category.assoc, Category.comp_id,
      hσ]) → w ≫ j ≫ pair.subspace.ι = g.hom ≫ iUnit := by
  intro iUnit U g p w hbaseV j hpb hj hval
  apply pullback.hom_ext
  · exact containsSection_of_range_le_aux1 hS hσ g w j hpb hval
  · calc
      (w ≫ j ≫ pair.subspace.ι) ≫
          pullback.snd pair.toBase.hom f.hom =
          w ≫ (j ≫ pair.subspace.ι ≫
            pullback.snd pair.toBase.hom f.hom) := by
              simp only [Category.assoc]
      _ = w ≫ (p.subspace.ι ≫ pullback.snd p.toBase.hom f.hom) := by
            rw [hj]
      _ = (w ≫ p.subspace.ι) ≫
            pullback.snd p.toBase.hom f.hom := by
            simp only [Category.assoc]
      _ = pullback.lift (𝟙 (AlgebraicGeometry.schemeSpace U).obj)
            (p.toBase.hom ≫ σ.hom) (by
              simp only [Category.id_comp, Category.assoc, Category.comp_id,
                hσ]) ≫
            pullback.snd p.toBase.hom f.hom := by rw [hval]
      _ = (g.hom ≫ iUnit) ≫
            pullback.snd pair.toBase.hom f.hom := by
            simp [iUnit, hbaseV, Category.assoc]

private theorem containsSection_of_range_le_aux3 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS} {f : X ⟶ Y}
    {T : AlgebraicGeometry.AlgebraicSpaces C S hS} {pair : FiniteOpenSubspace C S hS f T}
    {iUnit : T.obj ⟶ Limits.pullback pair.toBase.hom f.hom} {V : (BigFppfOver C S hS)ᵒᵖ}
    {x : T.obj.obj V}
    {xP : (fun (X : Type u) ↦ X) ((finiteOpenSubspacePresheaf C S hS f).toFunctor.obj V)} :
    let U := V.unop
    ∀ (g : schemeSpace U ⟶ T),
    yonedaEquiv g.hom = x →
    let p := (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U xP
    ∀ (w : (schemeSpace U).obj ⟶
      (((finiteOpenSubspacePresheaf C S hS f).sections U) xP).subspace.toFunctor)
      (j : p.subspace.toFunctor ⟶ pair.subspace.toFunctor),
    w ≫ j ≫ pair.subspace.ι = g.hom ≫ iUnit → ((w ≫ j).app V (𝟙 U)).val = iUnit.app V x := by
  intro U g hg p w j hmap
  have h := congrArg (fun f => f.app V (𝟙 U)) hmap
  change ((w ≫ j).app V (𝟙 U)).val = iUnit.app V (g.hom.app V (𝟙 U)) at h
  have hg' : (ConcreteCategory.hom (g.hom.app V)) (𝟙 U) = x := by
    change yonedaEquiv g.hom = x
    exact hg
  rw [hg'] at h
  simpa only [Functor.map_id] using h

private theorem containsSection_of_range_le_aux4 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS} {f : X ⟶ Y} {σ : Y ⟶ X}
    (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj) {T : AlgebraicGeometry.AlgebraicSpaces C S hS}
    {pair : FiniteOpenSubspace C S hS f T} {V : (BigFppfOver C S hS)ᵒᵖ} {x : T.obj.obj V}
    {xP : (fun (X : Type u) ↦ X) ((finiteOpenSubspacePresheaf C S hS f).toFunctor.obj V)} :
    let iUnit : T.obj ⟶ pullback pair.toBase.hom f.hom :=
      pullback.lift (𝟙 T.obj) (pair.toBase.hom ≫ σ.hom)
        (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id])
    let U := V.unop
    ∀ (g : schemeSpace U ⟶ T),
    yonedaEquiv g.hom = x →
    let p := (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U xP
    ∀ (w : (schemeSpace U).obj ⟶
      (((finiteOpenSubspacePresheaf C S hS f).sections U) xP).subspace.toFunctor),
    w ≫ (((finiteOpenSubspacePresheaf C S hS f).sections U) xP).subspace.ι =
      pullback.lift (𝟙 (schemeSpace U).obj)
      ((((finiteOpenSubspacePresheaf C S hS f).sections U) xP).toBase.hom ≫ σ.hom)
      (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id]) →
    p.toBase.hom = g.hom ≫ pair.toBase.hom →
    ∀ (j : p.subspace.toFunctor ⟶ pair.subspace.toFunctor),
    IsPullback (p.subspace.ι ≫ pullback.fst p.toBase.hom f.hom) j g.hom
      (pair.subspace.ι ≫ pullback.fst pair.toBase.hom f.hom) →
    j ≫ pair.subspace.ι ≫ pullback.snd pair.toBase.hom f.hom =
      p.subspace.ι ≫ pullback.snd p.toBase.hom f.hom →
    (ConcreteCategory.hom (iUnit.app V)) x ∈ pair.subspace.obj V := by
  intro iUnit U g hg p w hw hbaseV j hpb hj
  have hval : (w ≫ p.subspace.ι) =
      pullback.lift (𝟙 (AlgebraicGeometry.schemeSpace U).obj)
        (p.toBase.hom ≫ σ.hom) (by
          simp only [Category.id_comp, Category.assoc, Category.comp_id,
            hσ]) := hw
  have hmap : w ≫ j ≫ pair.subspace.ι = g.hom ≫ iUnit :=
    containsSection_of_range_le_aux2 hS hσ g w hbaseV j hpb hj hval
  have hpoint : ((w ≫ j).app V (𝟙 U)).val = iUnit.app V x :=
    containsSection_of_range_le_aux3 hS g hg w j hmap
  change iUnit.app V x ∈ pair.subspace.obj V
  rw [← hpoint]
  exact ((w ≫ j).app V (𝟙 U)).property

private theorem containsSection_of_range_le_aux5 {C : AlgebraicGeometry.BigFppfSite.{u}}
    {S : Scheme.{u}} (hS : C.Contains S) {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS}
    {f : X ⟶ Y} {σ : Y ⟶ X} (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj)
    {T : AlgebraicGeometry.AlgebraicSpaces C S hS}
    {v : T.obj ⟶ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).toFunctor}
    (hv : Subfunctor.range v ≤ (finitePartWithSection C S hS f σ hσ).toSubfunctor) :
    let pair := (finiteOpenSubspaceEquiv C S hS f T).1 v
    let iUnit : T.obj ⟶ pullback pair.toBase.hom f.hom :=
      pullback.lift (𝟙 T.obj) (pair.toBase.hom ≫ σ.hom)
        (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id])
    Subfunctor.range iUnit ≤ pair.subspace := by
  intro pair iUnit V x hx
  rcases hx with ⟨x, rfl⟩
  let U := V.unop
  let g : AlgebraicGeometry.schemeSpace U ⟶ T :=
    ObjectProperty.homMk (yonedaEquiv.symm x)
  have hg : yonedaEquiv g.hom = x := Equiv.apply_symm_apply _ _
  let xg := yonedaEquiv g.hom
  let xP := v.app V xg
  let p := (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U xP
  have hxP : xP ∈ (finitePartWithSection C S hS f σ hσ).toSubfunctor.obj V :=
    hv V ⟨xg, rfl⟩
  rcases ((finitePartWithSection C S hS f σ hσ).mem_iff U xP).1 hxP with ⟨w, hw⟩
  have hspec := (finiteOpenSubspaceEquiv C S hS f T).2 v U g.hom
  have hbaseV : p.toBase.hom = g.hom ≫ pair.toBase.hom := by
    change ((AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections U
        (v.app V (yonedaEquiv g.hom))).toBase.hom =
      g.hom ≫
        ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom
    exact hspec.1
  have hspec2 : ∃ j : p.subspace.toFunctor ⟶ pair.subspace.toFunctor,
        IsPullback (p.subspace.ι ≫ pullback.fst p.toBase.hom f.hom) j g.hom
        (pair.subspace.ι ≫
          pullback.fst pair.toBase.hom f.hom) ∧
      j ≫ pair.subspace.ι ≫
          pullback.snd pair.toBase.hom f.hom =
        p.subspace.ι ≫ pullback.snd p.toBase.hom f.hom := by
    simpa only [g] using hspec.2
  rcases hspec2 with ⟨j, hpb, hj⟩
  exact containsSection_of_range_le_aux4 hS hσ g hg w hw hbaseV j hpb hj

/-- A morphism into the finite part of `f` whose sections all contain the induced section of
`f` classifies a pair which contains the induced section. -/
private theorem containsSection_of_range_le
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {X Y : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (f : X ⟶ Y) (σ : Y ⟶ X) (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj)
    (T : AlgebraicGeometry.AlgebraicSpaces C S hS)
    (v : T.obj ⟶ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).toFunctor)
    (hv : Subfunctor.range v ≤ (finitePartWithSection C S hS f σ hσ).toSubfunctor) :
    AlgebraicGeometry.Space.ContainsSection C S hS f σ hσ
      ((finiteOpenSubspaceEquiv C S hS f T).1 v) := by
  set pair := (finiteOpenSubspaceEquiv C S hS f T).1 v
  let iUnit : T.obj ⟶ pullback pair.toBase.hom f.hom :=
    pullback.lift (𝟙 T.obj) (pair.toBase.hom ≫ σ.hom)
      (by simp only [Category.id_comp, Category.assoc, hσ, Category.comp_id])
  have hle : Subfunctor.range iUnit ≤ pair.subspace := containsSection_of_range_le_aux5 hS hσ hv
  exact ⟨Subfunctor.lift iUnit hle, Subfunctor.lift_ι _ _⟩

/-- **Stacks 04RU, clauses (1) and (2).** The two structure spaces of the finite part of a
groupoid in algebraic spaces over `B`: the object space `U'` with its étale projection
`g : U' ⟶ U`, identified with `(R_s/U, e)_fin ⟶ U`, and the universal open and closed subspace
`Z_univ ⊂ R ×_{s, U, g} U'` finite over `U'` which contains the base change of the unit. -/
@[stacks 04RU "clauses (1) and (2) stated; not the groupoid structure"]
public structure FinitePartUniversalOpen
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B) where
  /-- The unit `e` of the given groupoid. -/
  unit : G.objects ⟶ G.arrows
  /-- The unit is a section of the source morphism. -/
  unit_source : unit.hom ≫ G.source.hom = 𝟙 G.objects.obj
  /-- The unit induces the identity arrow at every point of every test scheme. -/
  unit_identity : ∀ T x, unit.hom.app T x = G.toGroupoidInFunctors.identity T x
  /-- The new space of objects. -/
  objects : AlgebraicGeometry.AlgebraicSpaces C S hS
  /-- The projection `g : U' ⟶ U` on objects. -/
  objectProjection : objects ⟶ G.objects
  /-- The projection is étale. -/
  objectProjection_etale : AlgebraicGeometry.Space.IsEtale C S hS objectProjection.hom
  /-- The new space of objects is the finite part of the source containing the unit. -/
  objectsEquiv : objects.obj ≅
    (finitePartWithSection C S hS G.source unit unit_source).toSubfunctor.toFunctor
  /-- Under that identification the projection is the one of the finite part. -/
  objectProjection_spec : objectProjection.hom =
    objectsEquiv.hom ≫
      (finitePartWithSection C S hS G.source unit unit_source).toSubfunctor.ι ≫
      (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS G.source).baseMap
  /-- The universal finite open subspace `Z_univ ⊂ R ×_{s, U, g} U'`. -/
  universalOpen : AlgebraicGeometry.Space.FiniteOpenSubspace C S hS G.source objects
  /-- Its ambient fibre product is taken along the projection. -/
  universalOpen_base : universalOpen.toBase = objectProjection
  /-- It is the pair classified by the inclusion of the new space of objects. -/
  universalOpen_spec :
    (finiteOpenSubspaceEquiv C S hS G.source objects).1
      (objectsEquiv.hom ≫
        (finitePartWithSection C S hS G.source unit unit_source).toSubfunctor.ι) =
      universalOpen
  /-- It contains the base change of the unit. -/
  universalOpen_containsUnit :
    AlgebraicGeometry.Space.ContainsSection C S hS G.source unit unit_source universalOpen
  /-- It is also closed in the ambient fibre product. -/
  universalOpen_closed : AlgebraicGeometry.Space.IsClosedSubspace C S hS universalOpen.subspace

/-- The pairs containing the unit form an open subspace of the finite part of the source. -/
private theorem isOpenSubspace_finitePartWithSection_identitySection
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B)
    (hs_sep : AlgebraicGeometry.Space.IsSeparated C S hS G.source.hom)
    (hs_lft : AlgebraicGeometry.Space.IsLocallyOfFiniteType C S hS G.source.hom) :
    AlgebraicGeometry.Space.IsOpenSubspace C S hS (finitePartWithSection C S hS G.source
      (identitySection G) (identitySection_source G)).toSubfunctor :=
  isOpenSubspace_finitePartWithSection C S hS G.source (identitySection G)
    (identitySection_source G) (AlgebraicGeometry.Space.isAlgebraicSpace_finiteOpenSubspacePresheaf
      C S hS G.source hs_sep hs_lft)

/-- The projection of that open subspace to the objects is étale. -/
private theorem isEtale_finitePartWithSection_identitySection
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B)
    (hs_sep : AlgebraicGeometry.Space.IsSeparated C S hS G.source.hom)
    (hs_lft : AlgebraicGeometry.Space.IsLocallyOfFiniteType C S hS G.source.hom) :
    AlgebraicGeometry.Space.IsEtale C S hS ((finitePartWithSection C S hS G.source
      (identitySection G) (identitySection_source G)).toSubfunctor.ι ≫
        (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS G.source).baseMap) :=
  AlgebraicGeometry.Space.isEtale_comp C S hS
    (isEtale_of_openImmersion _
      (isOpenSubspace_finitePartWithSection_identitySection G hs_sep hs_lft).2)
    (AlgebraicGeometry.Space.isEtale_baseMap_finiteOpenSubspacePresheaf C S hS G.source
      hs_sep hs_lft)

/-- **Stacks 04RU, clauses (1) and (2).** For a groupoid in algebraic spaces over `B` whose
source and target are separated and locally of finite type, the object space `(R_s/U, e)_fin`
with its étale projection to `U` and the universal open and closed subspace of
`R ×_{s, U, g} U'` finite over `U'` containing the base change of the unit. -/
@[stacks 04RU "clauses (1) and (2); not the groupoid structure or its morphism"]
public noncomputable def finitePartUniversalOpen
    {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
    (G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B)
    (hs_sep : AlgebraicGeometry.Space.IsSeparated C S hS G.source.hom)
    (_ht_sep : AlgebraicGeometry.Space.IsSeparated C S hS G.target.hom)
    (hs_lft : AlgebraicGeometry.Space.IsLocallyOfFiniteType C S hS G.source.hom)
    (_ht_lft : AlgebraicGeometry.Space.IsLocallyOfFiniteType C S hS G.target.hom) :
    FinitePartUniversalOpen G := by
  let q := finitePartWithSection C S hS G.source (identitySection G) (identitySection_source G)
  let objects : AlgebraicGeometry.AlgebraicSpaces C S hS :=
    ⟨q.toSubfunctor.toFunctor,
      (isOpenSubspace_finitePartWithSection_identitySection G hs_sep hs_lft).1⟩
  let objectProjection : objects ⟶ G.objects :=
    ObjectProperty.homMk (q.toSubfunctor.ι ≫
      (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS G.source).baseMap)
  let universalOpen : AlgebraicGeometry.Space.FiniteOpenSubspace C S hS G.source objects :=
    (finiteOpenSubspaceEquiv C S hS G.source objects).1 q.toSubfunctor.ι
  have hbase : universalOpen.toBase = objectProjection := by
    apply ObjectProperty.hom_ext
    exact finiteOpenSubspaceEquiv_base G.source objects q.toSubfunctor.ι
  exact {
    unit := identitySection G
    unit_source := identitySection_source G
    unit_identity := identitySection_spec G
    objects := objects
    objectProjection := objectProjection
    objectProjection_etale := isEtale_finitePartWithSection_identitySection G hs_sep hs_lft
    objectsEquiv := Iso.refl _
    objectProjection_spec := by rfl
    universalOpen := universalOpen
    universalOpen_base := hbase
    universalOpen_spec := by rfl
    universalOpen_containsUnit :=
      containsSection_of_range_le G.source (identitySection G) (identitySection_source G)
        objects q.toSubfunctor.ι (Subfunctor.range_ι _).le
    universalOpen_closed := AlgebraicGeometry.Space.FiniteOpenSubspace.isClosedSubspace
      C S hS G.source objects universalOpen hs_sep
  }

end AlgebraicGeometry.Space

end
