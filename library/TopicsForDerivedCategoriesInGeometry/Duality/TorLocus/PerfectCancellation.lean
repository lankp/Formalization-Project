/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartCovers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.SmoothTarget
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectBaseChange

/-!
# Cancelling a smooth morphism from a perfect composite, for algebraic spaces

If `f : X ⟶ Y` and `g : Y ⟶ Z` are morphisms of algebraic spaces with `g` smooth and `g ∘ f`
perfect, then `f` is perfect (`isPerfect_of_comp_of_isSmooth`).  This is AxiomMath's scheme
statement `AlgebraicGeometry.perfect_of_comp_of_smooth` (Stacks 068D) transported to algebraic
spaces along étale charts, as in AxiomMath's `isLocalCompleteIntersection_of_comp_of_isSmooth`.

In [Nee23], proof of Lemma 6.5, this is the step that, since `p` is smooth, the open subset on which
`f = p ∘ i` is of finite Tor-dimension is the one on which `i` is (for which [Nee23] cites its
reference [19, p. 246, 3.6]).

## Main results

* `isPerfect_of_comp_of_isSmooth`: Stacks 068D for algebraic spaces.

## References

* [Nee23] Lemma 6.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 068D.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces with `g` smooth and `g ∘ f`
perfect.  On étale charts `U ⟶ V` of `f` and `V ⟶ W` of `g`, the morphism of schemes `U ⟶ V` is
perfect (AxiomMath's `perfect_of_comp_of_smooth`). -/
theorem perfect_toScheme_map_of_isPerfect_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsSmooth B S hS g) (hfg : Space.IsPerfect B S hS (f ≫ g))
    {U V W : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y}
    {c : yoneda.obj W ⟶ Z} {p : U ⟶ V} {q : V ⟶ W}
    (ha : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hc : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hab : yoneda.map p ≫ b = a ≫ f) (hbc : yoneda.map q ≫ c = b ≫ g) :
    Perfect ((BigFppfOver.toScheme B S hS).map p) := by
  have : Smooth ((BigFppfOver.toScheme B S hS).map q) := hg V W b c q hb hc hbc
  have hpq : Perfect ((BigFppfOver.toScheme B S hS).map (p ≫ q)) := by
    refine hfg U W a c (p ≫ q) ha hc ?_
    rw [Functor.map_comp, Category.assoc, hbc, ← Category.assoc, hab, Category.assoc]
  rw [Functor.map_comp] at hpq
  exact perfect_of_comp_of_smooth _ ((BigFppfOver.toScheme B S hS).map q)

/-- The composition of a surjective morphism of schemes with a surjective morphism to a sheaf which
is representable by schemes is surjective. -/
private lemma presheaf_surjective_yoneda_map_comp {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Z U : BigFppfOver B S hS} (q : Z ⟶ U) {a : yoneda.obj U ⟶ X}
    (hq : AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map q))
    (ha : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a) :
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q ≫ a) := by
  have := inverseImage_isStableUnderComposition B S hS surjective_isStableUnderComposition.{u}
  have := MorphismProperty.relative_isStableUnderComposition (F := yoneda)
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))
  exact MorphismProperty.comp_mem _ _ _
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hq) ha

/-- **Stacks 068D for algebraic spaces**: if `g` is smooth and `g ∘ f` is
perfect, then `f` is perfect (for algebraic spaces; the scheme case is AxiomMath's
`perfect_of_comp_of_smooth`). -/
theorem isPerfect_of_comp_of_isSmooth {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : IsSmooth B S hS g)
    (hfg : Space.IsPerfect B S hS (f ≫ g)) : Space.IsPerfect B S hS f := by
  have hP : IsEtaleLocalOnSourceAndTarget (@AlgebraicGeometry.Perfect.{u}) :=
    Perfect.isEtaleLocalOnSourceAndTarget
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨V, b, hbSurj, hbEtale⟩ := hY.exists_atlas
  obtain ⟨W, c, hcSurj, hcEtale⟩ := hZ.exists_atlas
  obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V b hbSurj hbEtale
  obtain ⟨V', d, β, hβ, hdSurj, hdEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hY hZ g W c hcSurj hcEtale
  let aY : yoneda.obj U ⟶ Y := yoneda.map α ≫ b
  let Zp := hdEtale.rep.pullback aY
  let p : Zp ⟶ V' := hdEtale.rep.fst' aY
  let q : Zp ⟶ U := hdEtale.rep.snd aY
  let A : yoneda.obj Zp ⟶ X := yoneda.map q ≫ a
  have hsq := hdEtale.rep.isPullback' aY
  have hpb : yoneda.map p ≫ d = yoneda.map q ≫ aY := hsq.w
  have hqEtale : AlgebraicGeometry.Etale (T.map q) := hdEtale.property aY (yoneda.map p) q hsq
  have hqSurj : AlgebraicGeometry.Surjective (T.map q) := hdSurj.property aY (yoneda.map p) q hsq
  have hAEtale := etale_comp_of_scheme B S hS q a hqEtale haEtale
  have hASurj := presheaf_surjective_yoneda_map_comp q hqSurj haSurj
  have hAf : yoneda.map p ≫ d = A ≫ f := by
    rw [hpb]
    simp only [A, aY, ← hα, Category.assoc]
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _ hP hX hY f).mpr
    ⟨Zp, V', A, d, p, hAEtale, hdEtale, hASurj, hAf,
      perfect_toScheme_map_of_isPerfect_comp hg hfg hAEtale hdEtale hcEtale hAf hβ.symm⟩

end DCAG.Duality

#print axioms DCAG.Duality.isPerfect_of_comp_of_isSmooth
