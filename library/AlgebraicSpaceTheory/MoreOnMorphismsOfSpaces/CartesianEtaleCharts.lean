/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/Locus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts

/-!
# Étale charts of a cartesian square of algebraic spaces

## Main results

* `exists_etale_charts_of_isPullback`: a cartesian square of algebraic spaces is covered by a
  cartesian square of étale charts.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `W` be the fibre product of `f : X ⟶ Y` and `g : Y' ⟶ Y`.  There is a cartesian square of
schemes with étale morphisms to it, `U ⟶ X`, `V ⟶ Y`, `V' ⟶ Y'` and `U' ⟶ W`, the last one
surjective. -/
theorem exists_etale_charts_of_isPullback {X Y Y' : AlgebraicSpaces B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : W ⟶ X.1} {q : W ⟶ Y'.1} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback p q f.hom g.hom) :
    ∃ (U V U' V' : BigFppfOver B S hS) (h : U ⟶ V) (k : V' ⟶ V) (r : U' ⟶ U) (h' : U' ⟶ V')
      (a : yoneda.obj U ⟶ X.1) (b : yoneda.obj V ⟶ Y.1) (a' : yoneda.obj U' ⟶ W)
      (b' : yoneda.obj V' ⟶ Y'.1),
      IsPullback ((BigFppfOver.toScheme B S hS).map r) ((BigFppfOver.toScheme B S hS).map h')
        ((BigFppfOver.toScheme B S hS).map h) ((BigFppfOver.toScheme B S hS).map k) ∧
      yoneda.map h ≫ b = a ≫ f.hom ∧ yoneda.map k ≫ b = b' ≫ g.hom ∧
      yoneda.map h' ≫ b' = a' ≫ q ∧ a' ≫ p = yoneda.map r ≫ a ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf b ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf a' ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf b' ∧
      (MorphismProperty.inverseImage (@Surjective.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a' := by
  let E := MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)
  have : E.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS etale_isStableUnderComposition
  have : E.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS Etale.etale_isStableUnderBaseChange
  have := MorphismProperty.relative_isStableUnderComposition (F := yoneda) E
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) E
  obtain ⟨U, V, U', V', h, k, r, h', b, a, b', c, hsq, ha, hb, hc, hc', -, hE, -, hEa, -, hEb,
    hcS, hEc⟩ := exists_compatible_etale_charts B S hS f g
  refine ⟨U, V, U', V', h, k, r, h', a ≫ pullback.snd b f.hom, b, c ≫ sq.isoPullback.inv,
    b' ≫ pullback.snd b g.hom, hsq, ?_, ?_, ?_, ?_, ?_, hE, ?_, ?_, ?_⟩
  · rw [← ha, Category.assoc, Category.assoc, pullback.condition]
  · rw [← hb, Category.assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, sq.isoPullback_inv_snd, hc']
  · rw [Category.assoc, sq.isoPullback_inv_fst, hc]
  · exact MorphismProperty.comp_mem E.presheaf _ _ hEa
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback (.of_hasPullback b f.hom) hE)
  · exact MorphismProperty.RespectsIso.postcomp E.presheaf _ _ hEc
  · exact MorphismProperty.comp_mem E.presheaf _ _ hEb
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback (.of_hasPullback b g.hom) hE)
  · have : (MorphismProperty.inverseImage (@Surjective.{u})
        (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
      inverseImage_isStableUnderBaseChange B S hS inferInstance
    have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (MorphismProperty.inverseImage (@Surjective.{u}) (BigFppfOver.toScheme B S hS))
    exact MorphismProperty.RespectsIso.postcomp _ _ _ hcS

end AlgebraicGeometry.Space
