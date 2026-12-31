/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ProperRefinedValuative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType

/-!
# Morphisms from quasi-projective schemes to algebraic spaces

Let `X'` be a scheme of the site that is H-quasi-projective over `S`, and `p : X' ⟶ X` a morphism
over `S`.

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_isHQuasiProjective_source`: `p` is separated.
* `AlgebraicGeometry.Space.isLocallyOfFiniteType_of_isHQuasiProjective_source`: `p` is locally of
  finite type if `X` is an algebraic space.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isHQuasiProjective_source`: `p` is quasi-compact if
  `X` is separated over `S`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (X' : BigFppfOver B S hS)

/-- The morphism from a represented presheaf to the final one comes from the structure morphism. -/
private theorem from_yoneda_obj_eq_yoneda_map :
    (isTerminalYonedaTerminalObj B S hS).from (yoneda.obj X') =
      yoneda.map (Over.mkIdTerminal.from X') :=
  (isTerminalYonedaTerminalObj B S hS).hom_ext _ _

/-- An H-quasi-projective scheme over `S` is separated over `S` as an algebraic space. -/
theorem isSeparated_toBase_yoneda_of_isHQuasiProjective
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from (yoneda.obj X')) := by
  rw [from_yoneda_obj_eq_yoneda_map]
  refine (isSeparated_yoneda_map_iff B S hS _).2 ?_
  rw [toScheme_map_from_mkIdTerminal]
  exact h.isSeparated

/-- An H-quasi-projective scheme over `S` is locally of finite type over `S` as an algebraic space.
-/
theorem isLocallyOfFiniteType_toBase_yoneda_of_isHQuasiProjective
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsLocallyOfFiniteType B S hS
      ((isTerminalYonedaTerminalObj B S hS).from (yoneda.obj X')) := by
  rw [from_yoneda_obj_eq_yoneda_map]
  refine (isLocallyOfFiniteType_yoneda_map_iff B S hS _).2 ?_
  rw [toScheme_map_from_mkIdTerminal]
  exact h.locallyOfFiniteType

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : yoneda.obj X' ⟶ X)

/-- Every morphism `X' ⟶ X` is a morphism over `S`. -/
private theorem comp_from_eq_from :
    p ≫ (isTerminalYonedaTerminalObj B S hS).from X =
      (isTerminalYonedaTerminalObj B S hS).from (yoneda.obj X') :=
  (isTerminalYonedaTerminalObj B S hS).hom_ext _ _

/-- A morphism from an H-quasi-projective scheme is separated. -/
theorem isSeparated_of_isHQuasiProjective_source
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsSeparated B S hS p := by
  refine isSeparated_of_comp B S hS p ((isTerminalYonedaTerminalObj B S hS).from X) ?_
  rw [comp_from_eq_from]
  exact isSeparated_toBase_yoneda_of_isHQuasiProjective B S hS X' h

/-- A morphism from an H-quasi-projective scheme is quasi-separated. -/
theorem isQuasiSeparated_of_isHQuasiProjective_source
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsQuasiSeparated B S hS p :=
  isQuasiSeparated_of_isSeparated B S hS
    (isSeparated_of_isHQuasiProjective_source B S hS X' p h)

/-- A morphism from an H-quasi-projective scheme to an algebraic space is locally of finite type. -/
theorem isLocallyOfFiniteType_of_isHQuasiProjective_source
    (hX : IsAlgebraicSpace B S hS X)
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsLocallyOfFiniteType B S hS p := by
  refine isLocallyOfFiniteType_of_comp B S hS (isAlgebraicSpace_yoneda B S hS X') hX
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS)))) p
    ((isTerminalYonedaTerminalObj B S hS).from X) ?_
  rw [comp_from_eq_from]
  exact isLocallyOfFiniteType_toBase_yoneda_of_isHQuasiProjective B S hS X' h

attribute [local instance] AlgebraicGeometry.preservesPullbacks_bigFppfOverToScheme

/-- A quasi-compact morphism of schemes of the site is a quasi-compact morphism of algebraic spaces.
-/
private theorem isQuasiCompact_yonedaMap_of_quasiCompact_toScheme
    {A T : BigFppfOver B S hS} (f : A ⟶ T)
    (hf : QuasiCompact ((BigFppfOver.toScheme B S hS).map f)) :
    IsQuasiCompact B S hS (yoneda.map f) := by
  have hstab : (MorphismProperty.inverseImage (@QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange := ⟨by
    intro _ _ _ _ _ _ _ _ hs hg
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @QuasiCompact) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS (MorphismProperty.relative_map hf)

/-- An H-quasi-projective scheme over `S` is quasi-compact over `S` as an algebraic space. -/
theorem isQuasiCompact_toBase_yoneda_of_isHQuasiProjective
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsQuasiCompact B S hS ((isTerminalYonedaTerminalObj B S hS).from (yoneda.obj X')) := by
  rw [from_yoneda_obj_eq_yoneda_map]
  refine isQuasiCompact_yonedaMap_of_quasiCompact_toScheme B S hS _ ?_
  rw [toScheme_map_from_mkIdTerminal]
  exact h.quasiCompact

/-- A morphism from an H-quasi-projective scheme to a presheaf that is separated over `S` is
quasi-compact. -/
theorem isQuasiCompact_of_isHQuasiProjective_source
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X))
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) :
    IsQuasiCompact B S hS p := by
  refine isQuasiCompact_of_comp_of_isQuasiSeparated B S hS p
    ((isTerminalYonedaTerminalObj B S hS).from X) (isAlgebraicSpace_yoneda B S hS X')
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS)))) ?_
    (isQuasiSeparated_of_isSeparated B S hS hXsep)
  rw [comp_from_eq_from]
  exact isQuasiCompact_toBase_yoneda_of_isHQuasiProjective B S hS X' h

/-- A morphism from a quasi-compact to a quasi-separated scheme of the site is a quasi-compact
morphism of algebraic spaces. -/
theorem isQuasiCompact_yoneda_map_of_compactSpace {A T : BigFppfOver B S hS} (f : A ⟶ T)
    (hA : CompactSpace ((BigFppfOver.toScheme B S hS).obj A))
    (hT : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T)) :
    IsQuasiCompact B S hS (yoneda.map f) :=
  isQuasiCompact_yonedaMap_of_quasiCompact_toScheme B S hS f
    (quasiCompact_of_compactSpace ((BigFppfOver.toScheme B S hS).map f))

/-- A valuative square for a morphism from an H-quasi-projective scheme has at most one lift. -/
theorem subsingleton_lift_of_isHQuasiProjective_source
    (h : IsHQuasiProjective (B.inclusion.map X'.hom)) (q : ValuativeSquare p) :
    Subsingleton q.Lift :=
  valuativeCriterion_uniqueness_of_isSeparated p
    (isSeparated_of_isHQuasiProjective_source B S hS X' p h) q

end AlgebraicGeometry.Space

end
