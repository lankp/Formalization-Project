/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ConstructionDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartCompactification
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CompactificationSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementObj
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import Preliminaries.MoreOnAlgebra.Spaces.AlternatingCech.ExteriorPower

/-!
# Projective compactifications of étale charts in the site

## Main results

* `AlgebraicGeometry.Space.locallyOfFiniteType_hom_of_isEtale`: an étale chart of an algebraic space
  locally of finite type over `S` is locally of finite type over `S`.
* `AlgebraicGeometry.Space.exists_compactificationObj_of_isAffine`: an affine scheme of finite type
  over `Spec A` is open in a projective scheme of the site.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale chart of an algebraic space locally of finite type over `S` is locally of finite type
over `S` as a scheme. -/
theorem locallyOfFiniteType_hom_of_isEtale
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X) (hc : IsEtale B S hS c)
    (hlft : IsLocallyOfFiniteType B S hS ((isTerminalYonedaTerminalObj B S hS).from X)) :
    LocallyOfFiniteType (B.inclusion.map W.hom) := by
  have hcomp : IsLocallyOfFiniteType B S hS
      (c ≫ (isTerminalYonedaTerminalObj B S hS).from X) :=
    isLocallyOfFiniteType_comp' B S hS c _ hX
      (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS))))
      (isLocallyOfFiniteType_of_isEtale' B S hS c hc) hlft
  rw [show c ≫ (isTerminalYonedaTerminalObj B S hS).from X =
      yoneda.map (Over.mkIdTerminal.from W) from
    (isTerminalYonedaTerminalObj B S hS).hom_ext _ _] at hcomp
  have h := (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget (Over.mkIdTerminal.from W)).1 hcomp
  rwa [toScheme_map_from_mkIdTerminal B S hS W] at h

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (A : CommRingCat.{u}) (hA : B.Contains (Spec A))

/-- An affine scheme of the site that is locally of finite type over `Spec A` is an open subscheme
of a scheme of the site that is H-projective over `Spec A`. -/
theorem exists_compactificationObj_of_isAffine (Wch : BigFppfOver B (Spec A) hA)
    (hW : IsAffine ((BigFppfOver.toScheme B (Spec A) hA).obj Wch))
    (hlft : LocallyOfFiniteType (B.inclusion.map Wch.hom)) :
    ∃ (Yo : BigFppfOver B (Spec A) hA) (j : Wch ⟶ Yo),
      _root_.AlgebraicGeometry.IsOpenImmersion
          ((BigFppfOver.toScheme B (Spec A) hA).map j) ∧
        IsProjectiveMorphism (B.inclusion.map Yo.hom) := by
  obtain ⟨Y, jsch, p, hj, hp, htri⟩ :=
    @exists_isOpenImmersion_isProjectiveMorphism_of_isAffine_toSpec A
      ((BigFppfOver.toScheme B (Spec A) hA).obj Wch) hW (B.inclusion.map Wch.hom) hlft
  have hYsite : B.Contains Y :=
    contains_of_isProjectiveMorphism B (Spec A) hA
      (D := Over.mk (𝟙 (B.obj hA))) p hp
  let Yo : BigFppfOver B (Spec A) hA :=
    Over.mk (B.inclusion.preimage (X := B.obj hYsite) (Y := B.obj hA) p)
  have hYohom : B.inclusion.map Yo.hom = p := B.inclusion.map_preimage _
  have hjs := B.inclusion.map_preimage (X := Wch.left) (Y := B.obj hYsite) jsch
  refine ⟨Yo, Over.homMk (B.inclusion.preimage (X := Wch.left) (Y := B.obj hYsite) jsch)
    (B.inclusion.map_injective ?_), hjs ▸ hj, hYohom ▸ hp⟩
  rw [Functor.map_comp, hjs, hYohom, htri]

end AlgebraicGeometry.Space

end
