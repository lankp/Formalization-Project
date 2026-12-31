/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource

/-!
# Composition of étale-local properties of morphisms of algebraic spaces

A property of morphisms of schemes which is étale local on the source and target and stable under
composition induces a property of morphisms of algebraic spaces stable under composition.

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_comp`,
  `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_isStableUnderComposition`: the composition of two
  morphisms with the property has it.
* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_comp`: the case of morphisms locally of
  finite presentation.

## References

* [Stacks Project, Tag 03XQ](https://stacks.math.columbia.edu/tag/03XQ)
* [Stacks Project, Tag 0AML](https://stacks.math.columbia.edu/tag/0AML)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `P` be a property of morphisms of schemes which is étale local on the source and target and
stable under composition. If `P` holds on every étale chart of `f` and of `g`, it holds on every
étale chart of `f ≫ g`. -/
theorem holdsOnEveryEtaleChart_comp
    (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsStableUnderComposition]
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : HoldsOnEveryEtaleChart B S hS P f)
    (hg : HoldsOnEveryEtaleChart B S hS P g) :
    HoldsOnEveryEtaleChart B S hS P (f ≫ g) := by
  have := MorphismProperty.relative_isStableUnderComposition (F := yoneda)
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  obtain ⟨V, b, hbSurj, hbEtale⟩ := hG.exists_atlas
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hH.exists_atlas
  obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hF hG f V b hbSurj hbEtale
  obtain ⟨V', d, β, hβ, hdSurj, hdEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hG hH g W c hcSurj hcEtale
  let p := hdEtale.rep.fst' (yoneda.map α ≫ b)
  let q := hdEtale.rep.snd (yoneda.map α ≫ b)
  have sq : IsPullback (yoneda.map p) (yoneda.map q) d (yoneda.map α ≫ b) :=
    hdEtale.rep.isPullback' (yoneda.map α ≫ b)
  have hAEtale := etale_comp_of_scheme B S hS q a (hdEtale.property _ _ q sq) haEtale
  have hASurj := MorphismProperty.comp_mem _ _ _
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2
      (hdSurj.property _ _ q sq)) haSurj
  have hsq : yoneda.map p ≫ d = (yoneda.map q ≫ a) ≫ f := by rw [sq.w, Category.assoc, hα]
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP hF hH (f ≫ g)).mpr
    ⟨_, W, yoneda.map q ≫ a, c, p ≫ β, hAEtale, hcEtale, hASurj, ?_, ?_⟩
  · rw [Functor.map_comp, Category.assoc, ← hβ, ← Category.assoc, hsq]
    exact Category.assoc _ _ _
  · rw [Functor.map_comp]
    exact MorphismProperty.comp_mem P _ _ (hf _ V' _ d p hAEtale hdEtale hsq)
      (hg V' W d c β hdEtale hcEtale hβ.symm)

/-- **Stacks 0AML.** Let `P` be a property of morphisms of schemes which is étale local on the
source and target and stable under composition. Then the property of morphisms of algebraic spaces
over `S` that `P` holds on every étale chart is stable under composition. -/
@[stacks 0AML]
theorem holdsOnEveryEtaleChart_isStableUnderComposition
    (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P)
    [P.IsStableUnderComposition] :
    MorphismProperty.IsStableUnderComposition
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart B S hS P f.hom) :=
  ⟨fun {X Y Z} f g hf hg ↦ by
    simpa only [ObjectProperty.FullSubcategory.comp_hom] using
      holdsOnEveryEtaleChart_comp B S hS P hP X.property Y.property Z.property f.hom g.hom hf hg⟩

/-- **Stacks 03XQ, locally of finite presentation.** A composition of two morphisms of algebraic
spaces over `S` locally of finite presentation is locally of finite presentation. -/
@[stacks 03XQ "locally of finite presentation"]
theorem isLocallyOfFinitePresentation_comp
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hH : IsAlgebraicSpace B S hS H)
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsLocallyOfFinitePresentation B S hS f)
    (hg : IsLocallyOfFinitePresentation B S hS g) :
    IsLocallyOfFinitePresentation B S hS (f ≫ g) :=
  holdsOnEveryEtaleChart_comp B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hF hG hH f g hf hg

end AlgebraicGeometry.Space

end
