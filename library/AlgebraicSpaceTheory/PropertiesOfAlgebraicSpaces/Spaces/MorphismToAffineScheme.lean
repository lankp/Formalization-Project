/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MorphismToAffineScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecRepresentability.Basic

/-!
# Morphisms from an algebraic space to an affine scheme

Let `X` be an algebraic space over a terminal scheme `S` and `T` an affine scheme in the site.
Pullback of functions is a bijection between the morphisms `X ⟶ T` and the ring homomorphisms `Γ(T,
𝒪_T) ⟶ Γ(X, 𝒪_X)` (Stacks 05Z1). A ring homomorphism gives a morphism to `T` on each étale chart of
`X`, and these glue.

## Main definitions

* `AlgebraicGeometry.Space.pullbackToGlobalFunctions`: the pullback of functions.
* `AlgebraicGeometry.Space.morphismToAffineEquiv`: the bijection.

## Main results

* `AlgebraicGeometry.Space.exists_hom_of_smallEtale_family`: compatible morphisms from the étale
  charts of `X` to a sheaf come from one morphism.

## References

* [Stacks Project, Lemma 66.6.6 (Tag 05Z1)](https://stacks.math.columbia.edu/tag/05Z1)
* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of global functions of `X` to an étale chart. -/
def globalFunctionsChartRestriction (X : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS X.1) :
    globalFunctions B S hS X.1 →+*
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V), ⊤) := by
  let F := structurePresheaf B S hS X.1 ⋙ forget₂ CommRingCat RingCat
  change _ →+* ↑(F.obj (op V))
  exact (Pi.evalRingHom (fun j ↦ ↑(F.obj j)) (op V)).comp (RingCat.sectionsSubring F).subtype

/-- The restriction of global functions to étale charts is compatible with morphisms of charts. -/
lemma globalFunctionsChartRestriction_naturality (X : AlgebraicSpaces B S hS)
    {V W : SmallEtale B S hS X.1} (g : V ⟶ W) :
    (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map g)))) ∘
      globalFunctionsChartRestriction B S hS X W =
        globalFunctionsChartRestriction B S hS X V := by
  funext s
  let F := structurePresheaf B S hS X.1 ⋙ forget₂ CommRingCat RingCat
  change F.map g.op (s.1 (op W)) = s.1 (op V)
  have hs : Functor.sections (F ⋙ forget RingCat) s.1 := s.2
  exact hs g.op

/-- The morphism from an étale chart `V` of `X` to the affine scheme `T` given by a ring
homomorphism `Γ(T, 𝒪_T) ⟶ Γ(X, 𝒪_X)` and restriction to `V`. -/
def affineChartMap (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (_hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1)
    (V : SmallEtale B S hS X.1) :
    (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V) ⟶
      (BigFppfOver.toScheme B S hS).obj T :=
  letI U := (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V)
  letI R := (BigFppfOver.toScheme B S hS).obj T
  ΓSpec.adjunction.homEquiv U (op (CommRingCat.of Γ(R, ⊤)))
      (CommRingCat.ofHom ((globalFunctionsChartRestriction B S hS X V).comp φ)).op ≫
    (Scheme.isoSpec R).inv

/-- On global functions, `affineChartMap` is the given homomorphism followed by restriction to the
chart. -/
lemma affineChartMap_appTop (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1)
    (V : SmallEtale B S hS X.1) :
    Scheme.Hom.appTop (affineChartMap B S hS X T hterminal φ V) =
      CommRingCat.ofHom ((globalFunctionsChartRestriction B S hS X V).comp φ) := by
  let U := (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V)
  let R := (BigFppfOver.toScheme B S hS).obj T
  change Scheme.Hom.appTop
    (ΓSpec.adjunction.homEquiv U (op (CommRingCat.of Γ(R, ⊤)))
      (CommRingCat.ofHom ((globalFunctionsChartRestriction B S hS X V).comp φ)).op ≫
      (Scheme.isoSpec R).inv) = _
  rw [Scheme.Hom.comp_appTop, DCAG.RelativeSpec.isoSpec_inv_appTop,
    ΓSpec_adjunction_homEquiv_eq]
  change (Scheme.ΓSpecIso Γ(R, ⊤)).inv ≫ (Scheme.ΓSpecIso Γ(R, ⊤)).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

/-- A morphism of schemes between objects of the site over a terminal scheme `S`, as a morphism over
`S`. -/
def overMapOfSchemeHom (hterminal : IsTerminal S) (U T : BigFppfOver B S hS)
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ (BigFppfOver.toScheme B S hS).obj T) : U ⟶ T :=
  Over.homMk (B.inclusion.preimage g)
    (B.inclusion.map_injective (hterminal.hom_ext _ _))

/-- The morphisms `affineChartMap` are compatible with morphisms of charts. -/
lemma affineChartMap_comp (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1)
    {V W : SmallEtale B S hS X.1} (g : V ⟶ W) :
    (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map g) ≫
        affineChartMap B S hS X T hterminal φ W =
      affineChartMap B S hS X T hterminal φ V := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, affineChartMap_appTop, affineChartMap_appTop]
  apply CommRingCat.hom_ext
  ext s
  exact congrFun (globalFunctionsChartRestriction_naturality B S hS X g) (φ s)

/-- An étale morphism from a scheme to `X`, as an object of the small étale site. -/
def chartFromEtaleHom (X : AlgebraicSpaces B S hS) (U : BigFppfOver B S hS)
    (f : yoneda.obj U ⟶ X.1)
    (hf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f) :
    SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk f, hf⟩

/-- The composite of an étale morphism of schemes and an étale chart is an étale chart. -/
theorem chart_preimage_etale (X : AlgebraicSpaces B S hS) {U V : BigFppfOver B S hS}
    (f : yoneda.obj U ⟶ X.1)
    (hf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f)
    (g : V ⟶ U)
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) g) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
      (yoneda.map g ≫ f) := by
  let P := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)
  have hbc : P.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS inferInstance
  have hsc : P.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS AlgebraicGeometry.etale_isStableUnderComposition
  have hcomp : (P.relative yoneda).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition P
  exact (P.relative yoneda).comp_mem (yoneda.map g) f (MorphismProperty.relative_map hg) hf

/-- An algebraic space has a surjective étale morphism from a scheme `U`, and `U ×_X U` is a scheme
with étale projections to `U`. -/
theorem exists_atlasKernelPair (X : AlgebraicSpaces B S hS) :
    ∃ (U R : BigFppfOver B S hS) (f : yoneda.obj U ⟶ X.1) (t s : R ⟶ U),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) f ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f ∧
      IsPullback (yoneda.map t) (yoneda.map s) f f ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) t ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)) s := by
  obtain ⟨U, f, hsurj, hetale⟩ := X.property.exists_atlas
  let hrep : yoneda.relativelyRepresentable f := hetale.1
  let t := hrep.fst' f
  let s := hrep.snd f
  have hpb : IsPullback (yoneda.map t) (yoneda.map s) f f := hrep.isPullback' f
  exact ⟨U, hrep.pullback f, f, t, s, hsurj, hetale, hpb,
    hetale.2 f (yoneda.map s) t hpb.flip, hetale.2 f (hrep.fst f) s (hrep.isPullback f)⟩

/-- A surjective étale morphism from a scheme `U` to `X` together with the scheme `R = U ×_X U`. -/
structure AtlasKernelPairData (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) where
  /-- The object of the site carrying the atlas. -/
  U : BigFppfOver B S hS
  /-- The object of the site representing the kernel pair. -/
  R : BigFppfOver B S hS
  /-- The atlas. -/
  f : yoneda.obj U ⟶ X.1
  /-- The first projection of the kernel pair. -/
  t : R ⟶ U
  /-- The second projection of the kernel pair. -/
  s : R ⟶ U
  /-- The atlas is surjective after every representable base change. -/
  surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f
  /-- The atlas is étale after every representable base change. -/
  etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) f
  /-- The two projections exhibit `R` as the kernel pair of the atlas. -/
  pullback : IsPullback (yoneda.map t) (yoneda.map s) f f
  /-- The first projection is étale. -/
  tEtale : MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS) t
  /-- The second projection is étale. -/
  sEtale : MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS) s

/-- A choice of a surjective étale morphism from a scheme to `X`. -/
def chosenAtlasKernelPair (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) : AtlasKernelPairData B S hS X := by
  choose U R f t s h using exists_atlasKernelPair B S hS X
  obtain ⟨hsurj, hetale, hpb, htEtale, hsEtale⟩ := h
  exact ⟨U, R, f, t, s, hsurj, hetale, hpb, htEtale, hsEtale⟩

/-- Compatible morphisms from the étale charts of an algebraic space `X` to a sheaf `Q` come from a
morphism `X ⟶ Q`. -/
theorem exists_hom_of_smallEtale_family (X : AlgebraicSpaces B S hS)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Q)
    (k : ∀ V : SmallEtale B S hS X.1, yoneda.obj V.1.left ⟶ Q)
    (hk : ∀ {V W : SmallEtale B S hS X.1} (g : V ⟶ W), yoneda.map g.hom.left ≫ k W = k V) :
    ∃ p : X.1 ⟶ Q, ∀ V : SmallEtale B S hS X.1, V.1.hom ≫ p = k V := by
  obtain ⟨U, f, hsurj, het⟩ := X.property.exists_atlas
  let A : SmallEtale B S hS X.1 := chartFromEtaleHom B S hS X U f het
  obtain ⟨p, hp, -⟩ := existsUnique_hom_of_atlas_invariant B S hS X.property.isSheaf hQ f hsurj het
    (k A) fun R s t h ↦ by
      let R' : SmallEtale B S hS X.1 := chartFromEtaleHom B S hS X R (yoneda.map s ≫ f)
        (chart_preimage_etale B S hS X f het s (het.2 f (yoneda.map t) s h.flip))
      let sC : R' ⟶ A := ObjectProperty.homMk (CostructuredArrow.homMk s rfl)
      let tC : R' ⟶ A := ObjectProperty.homMk (CostructuredArrow.homMk t h.w.symm)
      exact (hk sC).trans (hk tC).symm
  refine ⟨p, fun V ↦ ?_⟩
  let i := het.1.fst' V.1.hom
  let j := het.1.snd V.1.hom
  have h : IsPullback (yoneda.map i) (yoneda.map j) f V.1.hom := het.1.isPullback' V.1.hom
  have hj := het.property V.1.hom (yoneda.map i) j h
  let W : SmallEtale B S hS X.1 := chartFromEtaleHom B S hS X _ (yoneda.map j ≫ V.1.hom)
    (chart_preimage_etale B S hS X V.1.hom V.2 j hj)
  let iC : W ⟶ A := ObjectProperty.homMk (CostructuredArrow.homMk i h.w)
  let jC : W ⟶ V := ObjectProperty.homMk (CostructuredArrow.homMk j rfl)
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Surjective.{u}) inferInstance
  have := inverseImage_isStableUnderBaseChange B S hS (P := @Etale.{u}) inferInstance
  refine hom_ext_of_etale_atlas B S hS (isAlgebraicSpace_yoneda B S hS _).isSheaf hQ (yoneda.map j)
    (MorphismProperty.relative_map (hsurj.property V.1.hom (yoneda.map i) j h))
    (MorphismProperty.relative_map hj) ?_
  rw [← Category.assoc, ← h.w, Category.assoc, hp]
  exact (hk iC).trans (hk jC).symm

/-- A ring homomorphism `Γ(T, 𝒪_T) ⟶ Γ(X, 𝒪_X)` gives a morphism `X ⟶ T` that is `affineChartMap` on
every étale chart. -/
theorem exists_hom_forall_eq_affineChartMap (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1) :
    ∃ f : X ⟶ schemeSpace T, ∀ V : SmallEtale B S hS X.1,
      (BigFppfOver.toScheme B S hS).map (yoneda.preimage (V.1.hom ≫ f.hom)) =
        affineChartMap B S hS X T hterminal φ V := by
  let k (V : SmallEtale B S hS X.1) : V.1.left ⟶ T :=
    overMapOfSchemeHom B S hS hterminal V.1.left T (affineChartMap B S hS X T hterminal φ V)
  have hk (V : SmallEtale B S hS X.1) :
      (BigFppfOver.toScheme B S hS).map (k V) = affineChartMap B S hS X T hterminal φ V :=
    B.inclusion.map_preimage _
  obtain ⟨p, hp⟩ := exists_hom_of_smallEtale_family B S hS X
    (isAlgebraicSpace_yoneda B S hS T).isSheaf (fun V ↦ yoneda.map (k V)) fun {V W} g ↦ by
      refine (yoneda.map_comp _ _).symm.trans
        (congrArg (yoneda.map ·) ((BigFppfOver.toScheme B S hS).map_injective ?_))
      rw [Functor.map_comp, hk, hk]
      exact affineChartMap_comp B S hS X T hterminal φ g
  refine ⟨ObjectProperty.homMk p, fun V ↦ ?_⟩
  exact (congrArg (fun q ↦ (BigFppfOver.toScheme B S hS).map (yoneda.preimage q)) (hp V)).trans
    ((congrArg _ (yoneda.preimage_map _)).trans (hk V))

/-- The restrictions of a morphism `f : X ⟶ T` to the étale charts of `X` are compatible with the
morphisms of charts. -/
private theorem left_comp_preimage_hom_comp (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (f : X ⟶ schemeSpace T) {V W : SmallEtale B S hS X.1} (g : W ⟶ V) :
    g.hom.left ≫ yoneda.preimage (V.1.hom ≫ f.hom) = yoneda.preimage (W.1.hom ≫ f.hom) := by
  apply yoneda.map_injective
  refine (yoneda.map_comp _ _).trans ((congrArg (_ ≫ ·) (yoneda.map_preimage _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (yoneda.map_preimage _).symm)
  exact congrArg (· ≫ f.hom) (CostructuredArrow.w g.hom)

/-- The pullbacks of a function on `T` to the étale charts of `X` are compatible with the morphisms
of charts. -/
private theorem Γ_map_left_apply (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (f : X ⟶ schemeSpace T) {V W : SmallEtale B S hS X.1} (g : W ⟶ V)
    (r : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map g.hom.left))
        ((Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
          (yoneda.preimage (V.1.hom ≫ f.hom))))).hom r) =
      (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage (W.1.hom ≫ f.hom))))).hom r := by
  refine Eq.trans ?_ (congrArg
    (fun q ↦ (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map q))).hom r)
    (left_comp_preimage_hom_comp B S hS X T f g))
  exact (congrArg (fun q ↦ q.hom r) (((BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ).map_comp
    (yoneda.preimage (V.1.hom ≫ f.hom)).op g.hom.left.op)).symm

/-- The pullback of functions `Γ(T, 𝒪_T) ⟶ Γ(X, 𝒪_X)` along a morphism from an algebraic space `X`
to a scheme `T` of the site. -/
def pullbackToGlobalFunctions (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (f : X ⟶ schemeSpace T) :
    Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1 :=
  letI P : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* ∀ V : (SmallEtale B S hS X.1)ᵒᵖ,
      Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V.unop), ⊤) :=
    RingHom.pi fun V ↦ (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
      (yoneda.preimage (V.unop.1.hom ≫ f.hom))))).hom
  P.codRestrict (RingCat.sectionsSubring
      (structurePresheaf B S hS X.1 ⋙ forget₂ CommRingCat RingCat)) fun r ↦ by
    change (P r) ∈ Functor.sections
      (structurePresheaf B S hS X.1 ⋙ forget₂ CommRingCat RingCat ⋙ forget RingCat)
    exact fun {V W} g ↦ Γ_map_left_apply B S hS X T f g.unop r

/-- The value of a pulled back function on an étale chart. -/
lemma pullbackToGlobalFunctions_apply_chart (X : AlgebraicSpaces B S hS)
    (T : BigFppfOver B S hS) (f : X ⟶ schemeSpace T) (V : SmallEtale B S hS X.1)
    (s : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    ((pullbackToGlobalFunctions B S hS X T f) s).1 (op V) =
      Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
        (yoneda.preimage (V.1.hom ≫ f.hom)))) s := rfl

/-- For a morphism `f : X ⟶ T`, the morphisms `affineChartMap` of the pullback of functions along
`f` are the restrictions of `f` to the étale charts. -/
lemma affineChartMap_eq_pullback (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (f : X ⟶ schemeSpace T) (V : SmallEtale B S hS X.1) :
    affineChartMap B S hS X T hterminal (pullbackToGlobalFunctions B S hS X T f) V =
      (BigFppfOver.toScheme B S hS).map (yoneda.preimage (V.1.hom ≫ f.hom)) := by
  apply ext_of_isAffine
  rw [affineChartMap_appTop]
  apply CommRingCat.hom_ext
  ext s
  rfl

/-- The pullback of functions along morphisms from an algebraic space to an affine scheme is
injective. -/
theorem pullbackToGlobalFunctions_injective (X : AlgebraicSpaces B S hS)
    (T : BigFppfOver B S hS) (hterminal : IsTerminal S)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    Function.Injective (pullbackToGlobalFunctions B S hS X T) := by
  intro f f' h
  obtain ⟨U, a, hsurj, het⟩ := X.property.exists_atlas
  let A : SmallEtale B S hS X.1 := chartFromEtaleHom B S hS X U a het
  have hA : yoneda.preimage (A.1.hom ≫ f.hom) = yoneda.preimage (A.1.hom ≫ f'.hom) := by
    apply (BigFppfOver.toScheme B S hS).map_injective
    rw [← affineChartMap_eq_pullback B S hS X T hterminal f A, h,
      affineChartMap_eq_pullback B S hS X T hterminal f' A]
  exact ObjectProperty.hom_ext _ (hom_ext_of_etale_atlas B S hS X.property.isSheaf
    (isAlgebraicSpace_yoneda B S hS T).isSheaf a hsurj het ((yoneda.map_preimage _).symm.trans
      ((congrArg yoneda.map hA).trans (yoneda.map_preimage _))))

/-- Every ring homomorphism from the functions on an affine scheme `T` to those on an algebraic
space `X` is the pullback along a morphism `X ⟶ T`. -/
theorem pullbackToGlobalFunctions_surjective (X : AlgebraicSpaces B S hS)
    (T : BigFppfOver B S hS) (hterminal : IsTerminal S)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    Function.Surjective (pullbackToGlobalFunctions B S hS X T) := by
  intro φ
  obtain ⟨f, hf⟩ := exists_hom_forall_eq_affineChartMap B S hS X T hterminal φ
  refine ⟨f, RingHom.ext fun s ↦ Subtype.ext (funext fun V ↦ ?_)⟩
  rw [pullbackToGlobalFunctions_apply_chart, hf V.unop]
  exact congrArg (fun q ↦ q.hom s) (affineChartMap_appTop B S hS X T hterminal φ V.unop)

/-- Pullback of functions is a bijection between the morphisms from an algebraic space `X` to an
affine scheme `T` and the ring homomorphisms `Γ(T, 𝒪_T) ⟶ Γ(X, 𝒪_X)` (Stacks 05Z1). On an étale
chart `U` of `X` the bijection is the pullback of functions along `U ⟶ T`. -/
@[stacks 05Z1, ega "II 1.2.7" "absolute case S=Spec ℤ", ega "I 2.2.4"]
def morphismToAffineEquiv (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)
    (hterminal : IsTerminal S) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    { e : (X ⟶ schemeSpace T) ≃
        (Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* globalFunctions B S hS X.1) //
      ∀ (f : X ⟶ schemeSpace T) (U : SmallEtale B S hS X.1)
        (s : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)),
        ((e f) s).1 (op U) = Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map
          (yoneda.preimage (U.1.hom ≫ f.hom)))) s } :=
  ⟨Equiv.ofBijective (pullbackToGlobalFunctions B S hS X T)
      ⟨pullbackToGlobalFunctions_injective B S hS X T hterminal,
        pullbackToGlobalFunctions_surjective B S hS X T hterminal⟩,
    fun f U s ↦ pullbackToGlobalFunctions_apply_chart B S hS X T f U s⟩

end AlgebraicGeometry.Space

end
