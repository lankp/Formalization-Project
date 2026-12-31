/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Etale.OpenImmersionCriterion
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Unramified morphisms and the diagonal

## Main results

* `AlgebraicGeometry.Space.isUnramified_of_isOpenImmersion_pullbackDiagonal`: **Stacks 05W1, (2)**,
  a morphism locally of finite type is unramified if its relative diagonal is an open immersion.

## References

* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 05W1, (2).** Let `f` be locally of finite type. If the relative diagonal of `f` is an
open immersion, then `f` is unramified. -/
@[stacks 05W1 "part (2)"]
theorem isUnramified_of_isOpenImmersion_pullbackDiagonal (f : X ⟶ Y)
    (hft : IsLocallyOfFiniteType B S hS f)
    (hdiag : IsOpenImmersion B S hS (pullback.diagonal f)) :
    IsUnramified B S hS f := by
  intro U V a b h ha hb hcomm
  let T := BigFppfOver.toScheme B S hS
  let P := (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) T).presheaf
  have : P.IsMultiplicative := isMultiplicative_presheaf_etale B S hS
  have : P.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hΔa : P.diagonal a := presheaf_etale_of_postcomp B S hS (P.pullback_fst a a ha)
    (P.id_mem _) (pullback.diagonal_fst a)
  have hΔf : P.diagonal f := presheaf_etale_of_isOpenImmersion B S hS hdiag
  have hΔ : P.diagonal (yoneda.map h ≫ b) := hcomm ▸ P.diagonal.comp_mem a f hΔa hΔf
  have hΔh : P (pullback.diagonal (yoneda.map h)) :=
    P.of_isPullback (pullback.diagonal_comp_isPullback (yoneda.map h) b) hΔ
  rw [← pullback.map_diagonal_comp_iso_hom yoneda h, P.cancel_right_of_respectsIso] at hΔh
  have := (presheaf_yoneda_map_etale_iff B S hS _).1 hΔh
  have : _root_.AlgebraicGeometry.LocallyOfFiniteType (T.map h) := hft U V a b h ha hb hcomm
  have : _root_.AlgebraicGeometry.Etale (pullback.diagonal (T.map h)) := by
    rw [← pullback.map_diagonal_comp_iso_hom T h]
    infer_instance
  have := _root_.AlgebraicGeometry.isOpenImmersion_of_etale_universallyInjective
    (pullback.diagonal (T.map h))
  exact _root_.AlgebraicGeometry.Unramified.of_isOpenImmersion_diagonal (T.map h)

end Space

end AlgebraicGeometry

end
