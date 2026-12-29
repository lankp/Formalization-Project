/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite

/-!
# Quasi-compactness, quasi-separatedness and a change of base scheme (Stacks 03HE, 03HL, 04SG)

Let `h : W ⟶ S` be a morphism of a big fppf site and let `Λ_h` be the lower-shriek extension
`CategoryTheory.OverShriek.relocalizePresheafFunctor h` of Stacks 03I5 part (2), which carries an
algebraic space over `W` to an algebraic space over `S` together with a morphism to the
representable algebraic space of `W`.

This file proves that **quasi-compactness** (Stacks 03HE) and **quasi-separatedness**
(Stacks 03HL, part (3)) of the structural morphism of an algebraic space over `W` do not depend
on the base it is read over: an algebraic space over `W`, viewed over `S` and then over a larger
base `S'`, has quasi-compact structural morphism over `S` as soon as it has one over `S'`, and
likewise for quasi-separatedness.

That is the step a separation condition needs in order to be transferred along Construction A of
Stacks 04X5, in the shape the quantifier of Stacks 04XB leaves it in. The
every-étale-chart conditions of Stacks 03MJ are already base-independent for an *arbitrary*
property of morphisms of schemes, by
`AlgebraicGeometry.Space.holdsOnEveryEtaleChart_spacesOverSmallerBaseFunctor_iff`; the two
conditions here are not of that shape — quasi-compactness quantifies over quasi-compact algebraic
spaces mapping to the target — so they need their own statements.

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_relocalizePresheafFunctor_obj` and
  `AlgebraicGeometry.Space.isQuasiCompactSpace_of_relocalize`: quasi-compactness of an algebraic
  space (**Stacks 03E3**) is unchanged by the lower-shriek extension.

## Implementation notes

The argument is the one direction of base-independence that needs no essential surjectivity, and
that is why it is stated as an implication rather than an equivalence. Reading the condition over
the *smaller* base `S` means quantifying over algebraic spaces over `S`; each of them can be
*pushed forward* to the larger base `S'` by `Λ_g`, which preserves algebraicity (Stacks 03I5
part (2)), preserves and reflects quasi-compactness (the two results above), and preserves fibre
products. The converse direction would need every algebraic space over `S'` mapping to the
representable of `W` to come from one over `S`, which is the essential surjectivity of the
equivalence of Stacks 04SG and is not needed here.

Quasi-compactness of an algebraic space is unchanged by `Λ_h` because every chart of `Λ_h F` is
the extension of a chart of `F` (`AlgebraicGeometry.exists_relocalizeChart`), corresponding
charts have the same underlying scheme, and being surjective or étale is unchanged
(`AlgebraicGeometry.presheaf_relocalizeChart_iff`, together with
`AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda` identifying étaleness of a chart as a
morphism of algebraic spaces with the relatively representable property).

Quasi-separatedness is quasi-compactness of the relative diagonal, so it is the quasi-compact
statement applied to the diagonal: the extension of the diagonal *is* the diagonal of the
extension, because the extension preserves fibre products and the diagonal is determined by its
two projections.

The passage from `CategoryTheory.OverShriek.relocalizeToYoneda h F` over `S` to
`CategoryTheory.OverShriek.relocalizeToYoneda (h ≫ g) F` over `S'` uses
`CategoryTheory.OverShriek.relocalizeToYoneda_comp_relocalizeYonedaComp`, and the passage to the
structural morphism that Stacks 04SG's forward functor produces uses
`AlgebraicGeometry.Space.relocalizeToYoneda_eq`; both are read through
`CategoryTheory.MorphismProperty.cancel_left_of_respectsIso`, quasi-compactness of morphisms of
presheaves being packaged as the morphism property
`AlgebraicGeometry.Space.quasiCompactPresheafProperty`, which is stable under base change and
therefore respects isomorphisms.

## References

* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] etale_scheme_respectsIso

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-! ### Quasi-compactness of an algebraic space and the lower-shriek extension -/

/-- **The lower-shriek extension reflects quasi-compactness of an algebraic space.** Every chart
of the extension is the extension of a chart, up to an isomorphism of the site which is the
identity on underlying schemes, so a quasi-compact surjective étale chart of the extension
descends to one of the original presheaf. -/
theorem Space.isQuasiCompactSpace_of_relocalize (X : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u)
    (hX : Space.IsQuasiCompactSpace B S hS
      ((OverShriek.relocalizePresheafFunctor h).obj X)) :
    Space.IsQuasiCompactSpace B W hW X := by
  obtain ⟨U', c', hcompact, hsurj, hetale⟩ := hX
  obtain ⟨ψ, hψ, c, hce⟩ := exists_relocalizeChart B W S hW hS h U' c'
  rw [Space.isEtale_iff_presheaf_of_yoneda] at hetale
  rw [hce] at hsurj hetale
  have key (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso]
      (hQ : (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
        (yoneda.map (relocalizeBaseHom B W S hW hS h hψ) ≫
          relocalizeChart B W S hW hS h c)) :
      (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B W hW)).presheaf c :=
    (presheaf_relocalizeChart_iff B W S hW hS h Q c).1
      ((MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hQ)
  refine ⟨Over.mk ψ, c, hcompact, key _ hsurj, ?_⟩
  rw [Space.isEtale_iff_presheaf_of_yoneda]
  exact key _ hetale

private instance : (Space.quasiCompactPresheafProperty B S hS).RespectsIso :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso

private instance : MorphismProperty.RespectsIso (@Space.IsQuasiSeparated B S hS) :=
  MorphismProperty.IsStableUnderBaseChange.respectsIso
    (P := (Space.quasiCompactPresheafProperty B S hS).diagonal)

end AlgebraicGeometry

end
