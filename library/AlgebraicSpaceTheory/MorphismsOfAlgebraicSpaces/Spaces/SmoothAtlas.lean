/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmoothAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings

/-!
# Étale morphisms of algebraic spaces are smooth

## Main results

* `AlgebraicGeometry.Space.isSmooth_of_isEtale`: an étale morphism is smooth.
* `AlgebraicGeometry.Space.isFlat_of_isEtale`: an étale morphism is flat.
* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_isEtale`: an étale morphism is locally
  of finite presentation.
* `AlgebraicGeometry.Space.isEtaleCovering_atlas`: a surjective étale morphism from a scheme is an
  étale covering.

## References

* [Stacks Project, Tag 041E](https://stacks.math.columbia.edu/tag/041E)
* [Stacks Project, Tag 0467](https://stacks.math.columbia.edu/tag/0467)
* [Stacks Project, Tag 0468](https://stacks.math.columbia.edu/tag/0468)
* [Stacks Project, Tag 04XX](https://stacks.math.columbia.edu/tag/04XX)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- In a commutative square of étale charts of an étale morphism `f` of algebraic spaces over `S`
the morphism of schemes is étale. Only the target of `f` has to be an algebraic space. -/
theorem etale_of_etaleChart_square_of_isEtale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    {f : F ⟶ G} (hf : IsEtale B S hS f)
    {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V}
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hsq : yoneda.map h ≫ b = a ≫ f) :
    AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map h) := by
  have ha' : IsEtale B S hS a := (isEtale_iff_presheaf_of_yoneda B S hS a).2 ha
  have hb' : IsEtale B S hS b := (isEtale_iff_presheaf_of_yoneda B S hS b).2 hb
  have hcomp : IsEtale B S hS (yoneda.map h ≫ b) := by
    rw [hsq]
    exact isEtale_comp B S hS ha' hf
  have hmap : IsEtale B S hS (yoneda.map h) :=
    isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS V) hG (yoneda.map h) (yoneda.map h ≫ b) b hcomp hb' rfl
  exact (presheaf_yoneda_map_etale_iff B S hS h).1
    ((isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map h)).1 hmap)

/-- A property of morphisms of schemes implied by étaleness holds on every étale chart of an étale
morphism of algebraic spaces over `S`. -/
theorem holdsOnEveryEtaleChart_of_isEtale_hom
    (Q : MorphismProperty Scheme.{u})
    (hQ : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), AlgebraicGeometry.Etale g → Q g)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    {f : F ⟶ G} (hf : IsEtale B S hS f) :
    HoldsOnEveryEtaleChart B S hS Q f := fun _ _ _ _ _ ha hb hsq ↦
  hQ _ (etale_of_etaleChart_square_of_isEtale B S hS hG hf ha hb hsq)

/-- **Stacks 04XX.** An étale morphism of algebraic spaces over `S` is smooth. -/
@[stacks 04XX]
theorem isSmooth_of_isEtale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hG : IsAlgebraicSpace B S hS G)
    {f : F ⟶ G} (hf : IsEtale B S hS f) :
    IsSmooth B S hS f :=
  holdsOnEveryEtaleChart_of_isEtale_hom B S hS
    (@AlgebraicGeometry.Smooth.{u} : MorphismProperty Scheme.{u})
    (fun _ hg ↦ have := hg; inferInstance) hG hf

/-- **Stacks 0467.** An étale morphism of algebraic spaces over `S` is flat. -/
@[stacks 0467]
theorem isFlat_of_isEtale {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsEtale B S hS f) : IsFlat B S hS f := by
  intro U V a b h ha hb hcomm
  have : Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_comp_etale_chart B S hS (hf U a ha) hb hcomm
  infer_instance

/-- **Stacks 0468.** An étale morphism of algebraic spaces over `S` is locally of finite
presentation. -/
@[stacks 0468]
theorem isLocallyOfFinitePresentation_of_isEtale
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} (hf : IsEtale B S hS f) :
    IsLocallyOfFinitePresentation B S hS f := by
  intro U V a b h ha hb hcomm
  have : Etale ((BigFppfOver.toScheme B S hS).map h) :=
    etale_of_comp_etale_chart B S hS (hf U a ha) hb hcomm
  infer_instance

/-- The points of a surjective scheme atlas cover the points of the algebraic space. -/
private theorem iUnion_range_pointsMap_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    (⋃ _ : PUnit.{v + 1}, Set.range (pointsMap B S hS (yoneda.obj T) a)) = Set.univ := by
  rw [Set.iUnion_const]
  exact ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF T a).1 hsurj).range_eq

/-- A surjective étale morphism from a scheme to an algebraic space over `S` is an étale covering
([Stacks, Tag 041E]), as a family with one member. -/
theorem isEtaleCovering_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    IsEtaleCovering B S hS (fun _ : PUnit.{v + 1} ↦ yoneda.obj T) (fun _ ↦ a) := by
  have ha : IsEtale B S hS a := (isEtale_iff_presheaf_of_yoneda B S hS a).2 hetale
  exact ⟨hF, fun _ ↦ isAlgebraicSpace_yoneda B S hS T, fun _ ↦ ha,
    iUnion_range_pointsMap_atlas.{u, v} B S hS hF hsurj⟩

end AlgebraicGeometry.Space

end
