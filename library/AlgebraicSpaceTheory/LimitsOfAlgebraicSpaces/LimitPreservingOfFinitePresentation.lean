/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/LimitPreservingOfFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuotientPresheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Representable
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SheafifyRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent

/-!
# Morphisms locally of finite presentation are relatively limit preserving

## Main definitions

* `AlgebraicGeometry.sectionFiberMap`: the map of presheaves of lifts of a morphism over the target.

## Main results

* `AlgebraicGeometry.relativelyLimitPreserving_of_isLocallyOfFinitePresentation`: a morphism of
  algebraic spaces locally of finite presentation is relatively limit preserving.

## References

* [Stacks Project, Tag 04AK](https://stacks.math.columbia.edu/tag/04AK)
* [Stacks Project, Tag 049J](https://stacks.math.columbia.edu/tag/049J)
* [Stacks Project, Tag 049O](https://stacks.math.columbia.edu/tag/049O)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of a lift is the restriction of its section. -/
@[simp]
theorem sectionFiber_map_coe {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (X : BigFppfOver B S hS) (y : G.obj (op X)) {W W' : (Over X)ᵒᵖ} (f : W ⟶ W')
    (x : (sectionFiber B S hS a X y).obj W) :
    (((sectionFiber B S hS a X y).map f) x).1 = F.map f.unop.left.op x.1 := by
  simp [sectionFiber]

section SectionFiberMap

variable {F₁ F₂ G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a₁ : F₁ ⟶ G} {a₂ : F₂ ⟶ G}

/-- If `g ≫ a₂ = a₁`, then `a₂ (g x) = a₁ x`. -/
private theorem app_comp_eq_of_comp_eq (g : F₁ ⟶ F₂) (hg : g ≫ a₂ = a₁) (X : (BigFppfOver B S hS)ᵒᵖ)
    (x : F₁.obj X) : a₂.app X (g.app X x) = a₁.app X x := by
  rw [← NatTrans.comp_app_apply, hg]

/-- A morphism over the target sends lifts of `y` to lifts of `y`. -/
theorem app_mem_sectionFiber (g : F₁ ⟶ F₂) (hg : g ≫ a₂ = a₁) (X : BigFppfOver B S hS)
    (y : G.obj (op X)) (W : (Over X)ᵒᵖ) (x : (sectionFiber B S hS a₁ X y).obj W) :
    a₂.app (op W.unop.left) (g.app (op W.unop.left) x.1) = G.map W.unop.hom.op y :=
  (app_comp_eq_of_comp_eq B S hS g hg _ _).trans x.2

/-- The map of the presheaves of lifts of `y` given by a morphism over the target. -/
def sectionFiberMap (g : F₁ ⟶ F₂) (hg : g ≫ a₂ = a₁) (X : BigFppfOver B S hS)
    (y : G.obj (op X)) :
    sectionFiber B S hS a₁ X y ⟶ sectionFiber B S hS a₂ X y where
  app W := ↾fun x ↦ ⟨g.app (op W.unop.left) x.1, app_mem_sectionFiber B S hS g hg X y W x⟩
  naturality W W' f := by
    ext x
    refine Subtype.ext ?_
    simp [sectionFiber]

/-- `sectionFiberMap` is `g` on sections. -/
@[simp]
theorem sectionFiberMap_app_coe (g : F₁ ⟶ F₂) (hg : g ≫ a₂ = a₁) (X : BigFppfOver B S hS)
    (y : G.obj (op X)) (W : (Over X)ᵒᵖ) (x : (sectionFiber B S hS a₁ X y).obj W) :
    ((sectionFiberMap B S hS g hg X y).app W x).1 = g.app (op W.unop.left) x.1 := by
  simp [sectionFiberMap]

/-- A locally surjective morphism over the target gives locally surjective maps of the presheaves
of lifts. -/
theorem isLocallySurjective_sectionFiberMap (g : F₁ ⟶ F₂) (hg : g ≫ a₂ = a₁)
    (X : BigFppfOver B S hS) (y : G.obj (op X))
    (hgsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) g) :
    Presheaf.IsLocallySurjective ((BigFppfOver.topology B S hS).over X)
      (sectionFiberMap B S hS g hg X y) := by
  refine ⟨fun {W} x ↦ ?_⟩
  refine ((BigFppfOver.topology B S hS).over X).superset_covering ?_
    ((BigFppfOver.topology B S hS).overEquiv_symm_mem_over W _
      (Presheaf.imageSieve_mem (BigFppfOver.topology B S hS) g (U := op W.left) x.1))
  intro Z f hf
  rw [Sieve.overEquiv_symm_iff] at hf
  obtain ⟨t, ht⟩ := hf
  have hx : a₂.app (op W.left) x.1 = G.map W.hom.op y := x.2
  have h₂ : a₂.app (op Z.left) (F₂.map f.left.op x.1) = G.map Z.hom.op y := by
    rw [NatTrans.naturality_apply a₂ f.left.op x.1, hx, ← Functor.map_comp_apply, ← op_comp,
      Over.w f]
  have hcond : a₁.app (op Z.left) t = G.map Z.hom.op y := by
    rw [← app_comp_eq_of_comp_eq B S hS g hg, ht, h₂]
  refine ⟨⟨t, hcond⟩, Subtype.ext ?_⟩
  simpa only [sectionFiberMap_app_coe, sectionFiber_map_coe, unop_op,
    Quiver.Hom.unop_op] using ht

end SectionFiberMap

/-- Two morphisms to `U` that agree in `F` factor through the kernel pair of `p : U ⟶ F`. -/
private theorem exists_comp_eq_of_isPullback_yoneda {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U R W : BigFppfOver B S hS} {p : yoneda.obj U ⟶ F} {r₁ r₂ : R ⟶ U}
    (hpb : IsPullback (yoneda.map r₁) (yoneda.map r₂) p p) {x₁ x₂ : W ⟶ U}
    (h : p.app (op W) x₁ = p.app (op W) x₂) : ∃ w : W ⟶ R, w ≫ r₁ = x₁ ∧ w ≫ r₂ = x₂ := by
  have hl : yoneda.map x₁ ≫ p = yoneda.map x₂ ≫ p := by
    apply yonedaEquiv.injective
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
  refine ⟨yoneda.preimage (hpb.lift _ _ hl), yoneda.map_injective ?_, yoneda.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, hpb.lift_fst]
  · rw [Functor.map_comp, Functor.map_preimage, hpb.lift_snd]

section Atlas

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G} {U R : BigFppfOver B S hS}
  {p : yoneda.obj U ⟶ F} (r₁ r₂ : R ⟶ U) (hpb : IsPullback (yoneda.map r₁) (yoneda.map r₂) p p)
  (X : BigFppfOver B S hS) (y : G.obj (op X))

/-- The first projection of the kernel pair on lifts. -/
private abbrev kernelPairFst : sectionFiber B S hS ((yoneda.map r₁ ≫ p) ≫ a) X y ⟶
    sectionFiber B S hS (p ≫ a) X y :=
  sectionFiberMap B S hS (yoneda.map r₁) (Category.assoc _ _ _).symm X y

include hpb in
/-- The second projection of the kernel pair on lifts. -/
private abbrev kernelPairSnd : sectionFiber B S hS ((yoneda.map r₁ ≫ p) ≫ a) X y ⟶
    sectionFiber B S hS (p ≫ a) X y :=
  sectionFiberMap B S hS (yoneda.map r₂) (by rw [← Category.assoc, hpb.w]) X y

/-- The map from the coequalizer of the two projections to the lifts through `a`. -/
private noncomputable def coequalizerDesc :
    (coequalizer (kernelPairFst (a := a) B S hS r₁ X y)
        (kernelPairSnd (a := a) B S hS r₁ r₂ hpb X y) :
      (Over X)ᵒᵖ ⥤ Type u) ⟶ sectionFiber B S hS a X y :=
  coequalizer.desc (sectionFiberMap B S hS (a₁ := p ≫ a) (a₂ := a) p rfl X y) (by
    ext W x
    refine Subtype.ext ?_
    have h := congrArg (fun φ : yoneda.obj R ⟶ F ↦ φ.app (op W.unop.left) x.1) hpb.w
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, TypeCat.Fun.toFun_apply,
      sectionFiberMap_app_coe] using h)

/-- The map from the coequalizer on the class of a lift through `p ≫ a`. -/
private theorem coequalizerDesc_app_π (W : (Over X)ᵒᵖ)
    (x : (sectionFiber B S hS (p ≫ a) X y).obj W) :
    (coequalizerDesc B S hS r₁ r₂ hpb X y).app W ((coequalizer.π
      (kernelPairFst (a := a) B S hS r₁ X y)
      (kernelPairSnd (a := a) B S hS r₁ r₂ hpb X y)).app W x) =
      (sectionFiberMap B S hS (a₁ := p ≫ a) (a₂ := a) p rfl X y).app W x := by
  rw [← NatTrans.comp_app_apply, coequalizerDesc, coequalizer.π_desc]

/-- The map from the coequalizer is injective. -/
private theorem injective_coequalizerDesc_app (W : (Over X)ᵒᵖ) :
    Function.Injective ((coequalizerDesc (a := a) B S hS r₁ r₂ hpb X y).app W) := by
  intro z₁ z₂ hz
  obtain ⟨x₁, rfl⟩ := surjective_of_epi ((coequalizer.π
    (kernelPairFst (a := a) B S hS r₁ X y) (kernelPairSnd (a := a) B S hS r₁ r₂ hpb X y)).app W) z₁
  obtain ⟨x₂, rfl⟩ := surjective_of_epi ((coequalizer.π
    (kernelPairFst (a := a) B S hS r₁ X y) (kernelPairSnd (a := a) B S hS r₁ r₂ hpb X y)).app W) z₂
  rw [coequalizerDesc_app_π, coequalizerDesc_app_π] at hz
  obtain ⟨w, hw₁, hw₂⟩ := exists_comp_eq_of_isPullback_yoneda B S hS hpb
    (x₁ := x₁.1) (x₂ := x₂.1)
    (by simpa only [sectionFiberMap_app_coe] using congrArg Subtype.val hz)
  have h₁ : (yoneda.map r₁).app (op W.unop.left) w = x₁.1 := by simpa using hw₁
  have h₂ : (yoneda.map r₂).app (op W.unop.left) w = x₂.1 := by simpa using hw₂
  let w' : (sectionFiber B S hS ((yoneda.map r₁ ≫ p) ≫ a) X y).obj W := ⟨w, by
    rw [← app_comp_eq_of_comp_eq B S hS (yoneda.map r₁) (a₁ := (yoneda.map r₁ ≫ p) ≫ a)
      (a₂ := p ≫ a) (Category.assoc _ _ _).symm, h₁]
    exact x₁.2⟩
  have hs : (kernelPairFst B S hS r₁ X y).app W w' = x₁ := Subtype.ext (by
    simpa only [sectionFiberMap_app_coe] using h₁)
  have ht : (kernelPairSnd B S hS r₁ r₂ hpb X y).app W w' = x₂ := Subtype.ext (by
    simpa only [sectionFiberMap_app_coe] using h₂)
  rw [← hs, ← ht, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coequalizer.condition]

include hpb in
/-- The presheaf of lifts through `a : F ⟶ G` is limit preserving if `F` has an atlas `U` with
kernel pair `R` such that `U ⟶ G` and `R ⟶ G` are relatively limit preserving. -/
private theorem limitPreserving_sectionFiber_of_atlas
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hpsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) p)
    (hLPR : RelativelyLimitPreserving.{u, u, u, u} B S hS ((yoneda.map r₁ ≫ p) ≫ a))
    (hLPU : RelativelyLimitPreserving.{u, u, u, u} B S hS (p ≫ a)) :
    LimitPreserving.{u, u, u, u, u + 1} (Over.forget X ⋙ BigFppfOver.toScheme B S hS)
      (sectionFiber B S hS a X y) := by
  let s := kernelPairFst (p := p) (a := a) B S hS r₁ X y
  let t := kernelPairSnd (a := a) B S hS r₁ r₂ hpb X y
  have : Presheaf.IsLocallySurjective ((BigFppfOver.topology B S hS).over X)
      (sectionFiberMap B S hS (a₁ := p ≫ a) (a₂ := a) p rfl X y) :=
    isLocallySurjective_sectionFiberMap B S hS p rfl X y hpsurj
  have : Presheaf.IsLocallySurjective ((BigFppfOver.topology B S hS).over X)
      (coequalizerDesc (a := a) B S hS r₁ r₂ hpb X y) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ (coequalizer.π_desc _ _)
  have : Presheaf.IsLocallyInjective ((BigFppfOver.topology B S hS).over X)
      (coequalizerDesc (a := a) B S hS r₁ r₂ hpb X y) :=
    Presheaf.isLocallyInjective_of_injective _ _
      (injective_coequalizerDesc_app B S hS r₁ r₂ hpb X y)
  exact limitPreserving_sectionFiber_of_isLocallyBijective B S hS a hF.isSheaf hG.isSheaf X y
    (coequalizerDesc (a := a) B S hS r₁ r₂ hpb X y)
    (DCAG.Groupoids.limitPreserving_of_isColimit_cofork _ s t (coequalizer.π s t)
      (fun W ↦ NatTrans.congr_app (coequalizer.condition s t) W)
      (fun W ↦ ⟨isColimitOfHasCoequalizerOfPreservesColimit
        ((evaluation ((Over X)ᵒᵖ) (Type u)).obj W) s t⟩)
      (hLPR X y) (hLPU X y))

end Atlas

/-- A morphism of algebraic spaces locally of finite presentation is relatively limit preserving. -/
@[stacks 04AK "locally of finite presentation implies relatively limit preserving"]
theorem relativelyLimitPreserving_of_isLocallyOfFinitePresentation
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    {a : F ⟶ G} (ha : Space.IsLocallyOfFinitePresentation B S hS a) :
    RelativelyLimitPreserving.{u, u, u, u} B S hS a := by
  intro X y
  obtain ⟨U, p, hpSurj, hpEtale⟩ := hF.exists_atlas
  obtain ⟨R, r₁, r₂, hpb⟩ := Space.exists_kernelPair_of_etale_atlas B S hS p hpEtale
  have hr₁ : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map r₁) :=
    hpEtale.property p (yoneda.map r₂) r₁ hpb.flip
  exact limitPreserving_sectionFiber_of_atlas B S hS r₁ r₂ hpb X y hF hG
    (isLocallySurjective_of_surjective_etale B S hS p hpSurj hpEtale)
    (relativelyLimitPreserving_comp_of_etale_chart B S hS hF hG ha (yoneda.map r₁ ≫ p)
      (Space.etale_comp_of_scheme B S hS r₁ p hr₁ hpEtale))
    (relativelyLimitPreserving_comp_of_etale_chart B S hS hF hG ha p hpEtale)

end AlgebraicGeometry
