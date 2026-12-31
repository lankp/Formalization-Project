/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeComposite
public import Preliminaries.Topology.Sober.Defs

/-!
# Quasi-compactness over a smaller base

Let `W ⟶ S` be a morphism of schemes. An algebraic space over `W` is quasi-compact if it is
quasi-compact as an algebraic space over `S`.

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

attribute [local instance] etale_respectsIso

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- A presheaf over `W` is quasi-compact if its extension to `S` is quasi-compact. -/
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
