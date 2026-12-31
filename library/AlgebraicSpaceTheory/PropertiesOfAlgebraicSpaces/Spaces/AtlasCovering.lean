/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AtlasCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace

/-!
# An atlas of an algebraic space is an fppf covering

A surjective étale morphism from a scheme to an algebraic space over `S` is an fppf covering.  Hence
a property of morphisms of algebraic spaces which is fppf local on the target can be tested on an
atlas of the target.

## Main results

* `AlgebraicGeometry.Space.etale_of_etaleChart_square`: a morphism between étale charts over an
  étale morphism is étale.
* `AlgebraicGeometry.Space.isFppfCovering_atlas`,
  `AlgebraicGeometry.Space.ofArrows_atlas_mem_fppf_precoverage`: an atlas is an fppf covering.
* `AlgebraicGeometry.Space.prop_iff_pullbackSnd_atlas`: a property which is fppf local on the target
  can be tested on an atlas.
* `AlgebraicGeometry.Space.exists_etale_scheme_chart_through_point`: an étale morphism has an étale
  chart through every point of its source.

## References

* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Tag 03Y8](https://stacks.math.columbia.edu/tag/03Y8)
* [Stacks Project, Tag 03YH](https://stacks.math.columbia.edu/tag/03YH)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `a : yoneda.obj T ⟶ F` be an étale morphism to an algebraic space, and let `h : U ⟶ V` be a
morphism from an étale chart of `yoneda.obj T` to an étale chart of `F` over `a`.  Then `h` is
étale. -/
theorem etale_of_etaleChart_square
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F} (ha : IsEtale B S hS a)
    {U V : BigFppfOver B S hS} {a' : yoneda.obj U ⟶ yoneda.obj T} {b : yoneda.obj V ⟶ F}
    {h : U ⟶ V}
    (ha' : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a')
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hsq : yoneda.map h ≫ b = a' ≫ a) :
    AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map h) := by
  have ha'' : IsEtale B S hS a' := (isEtale_iff_presheaf_of_yoneda B S hS a').2 ha'
  have hb' : IsEtale B S hS b := (isEtale_iff_presheaf_of_yoneda B S hS b).2 hb
  have hcomp : IsEtale B S hS (yoneda.map h ≫ b) := by
    rw [hsq]
    exact isEtale_comp B S hS ha'' ha
  have hmap : IsEtale B S hS (yoneda.map h) :=
    isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS U)
      (isAlgebraicSpace_yoneda B S hS V) hF (yoneda.map h) (yoneda.map h ≫ b) b hcomp hb' rfl
  exact (presheaf_yoneda_map_etale_iff B S hS h).1
    ((isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map h)).1 hmap)

/-- A property of morphisms of schemes which every étale morphism has holds on every étale chart of
an étale morphism from a scheme to an algebraic space. -/
theorem holdsOnEveryEtaleChart_of_isEtale
    (Q : MorphismProperty Scheme.{u})
    (hQ : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y), AlgebraicGeometry.Etale g → Q g)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F} (ha : IsEtale B S hS a) :
    HoldsOnEveryEtaleChart B S hS Q a := fun _ _ _ _ _ ha' hb hsq ↦
  hQ _ (etale_of_etaleChart_square B S hS hF ha ha' hb hsq)

/-- An étale morphism from a scheme to an algebraic space is flat. -/
theorem isFlat_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F} (ha : IsEtale B S hS a) :
    IsFlat B S hS a :=
  holdsOnEveryEtaleChart_of_isEtale B S hS
    (@AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u})
    (fun _ hg ↦ have := hg; inferInstance) hF ha

/-- An étale morphism from a scheme to an algebraic space is locally of finite presentation. -/
theorem isLocallyOfFinitePresentation_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F} (ha : IsEtale B S hS a) :
    IsLocallyOfFinitePresentation B S hS a :=
  holdsOnEveryEtaleChart_of_isEtale B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    (fun _ hg ↦ have := hg; inferInstance) hF ha

/-- A surjective étale morphism from a scheme to an algebraic space over `S` is an fppf covering. -/
theorem isFppfCovering_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    IsFppfCovering B S hS (fun _ : PUnit.{v + 1} ↦ yoneda.obj T) (fun _ ↦ a) := by
  have ha : IsEtale B S hS a := (isEtale_iff_presheaf_of_yoneda B S hS a).2 hetale
  refine ⟨hF, fun _ ↦ isAlgebraicSpace_yoneda B S hS T, fun _ ↦ isFlat_atlas B S hS hF ha,
    fun _ ↦ isLocallyOfFinitePresentation_atlas B S hS hF ha, ?_⟩
  have hpoints : Function.Surjective (pointsMap B S hS (yoneda.obj T) a) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS F hF T a).1 hsurj
  simp only [Set.iUnion_const]
  exact hpoints.range_eq

/-- A surjective étale morphism from a scheme to an algebraic space over `S` is a covering of the
fppf precoverage. -/
theorem ofArrows_atlas_mem_fppf_precoverage
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ F}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    Presieve.ofArrows
        (fun _ : PUnit.{v + 1} ↦
          (schemeSpace T : AlgebraicSpaces B S hS))
        (fun _ ↦ (ObjectProperty.homMk a : schemeSpace T ⟶ ⟨F, hF⟩)) ∈
      (Topology.fppf.precoverage.{u, v} B S hS).coverings ⟨F, hF⟩ :=
  ⟨PUnit.{v + 1}, fun _ ↦ ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩,
    fun _ ↦ ObjectProperty.homMk a, rfl,
    hF, fun _ ↦ isAlgebraicSpace_yoneda B S hS T,
    isFppfCovering_atlas.{u, v} B S hS hF hsurj hetale⟩

/-- Let `P` be a property of morphisms of algebraic spaces over `S` which is fppf local on the
target.  Then `f : X ⟶ Y` has `P` if and only if its base change to an atlas of `Y` has `P`. -/
theorem prop_iff_pullbackSnd_atlas
    (P : MorphismProperty (AlgebraicSpaces B S hS))
    [P.IsLocalAtTarget (Topology.fppf.precoverage.{u, v} B S hS)]
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {T : BigFppfOver B S hS} {a : yoneda.obj T ⟶ Y.obj}
    (hsurj : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hetale : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    P f ↔ P (Limits.pullback.snd f (ObjectProperty.homMk a :
      (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Y)) := by
  have key := MorphismProperty.IsLocalAtTarget.iff_of_forall_pullbackSnd
    (P := P) (K := Topology.fppf.precoverage.{u, v} B S hS)
    (ofArrows_atlas_mem_fppf_precoverage.{u, v} B S hS Y.property hsurj hetale) (f := f)
  refine key.trans
    ⟨fun h ↦ h (ObjectProperty.homMk a :
        (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶ Y)
      (Presieve.ofArrows.mk PUnit.unit), ?_⟩
  intro h U g hpb hg
  cases hg
  exact h

/-! ### Étale charts through a point -/

/-- Let `f : X ⟶ Y` be an étale morphism from an algebraic space over `S`, and let `x` be a point of
`X`.  There are an étale morphism `a` from a scheme to `X` and a point `u` over `x`; the composite
`a ≫ f` is étale and maps `u` to the image of `x`. -/
theorem exists_etale_scheme_chart_through_point
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (f : X ⟶ Y) (hf : IsEtale B S hS f) (x : points B S hS X) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (u : points B S hS (yoneda.obj U)),
      IsEtale B S hS a ∧
      pointsMap B S hS (yoneda.obj U) a u = x ∧
      IsEtale B S hS (a ≫ f) ∧
      pointsMap B S hS (yoneda.obj U) (a ≫ f) u = pointsMap B S hS X f x := by
  obtain ⟨U, a, ha_surjective, ha_etale⟩ := hX.exists_atlas
  obtain ⟨u, hu⟩ :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp ha_surjective x
  refine ⟨U, a, u, (isEtale_iff_presheaf_of_yoneda B S hS a).2 ha_etale, hu,
    (isEtale_iff_presheaf_of_yoneda B S hS (a ≫ f)).2 (hf U a ha_etale), ?_⟩
  simp [pointsMap_comp, hu]

end AlgebraicGeometry.Space

end
