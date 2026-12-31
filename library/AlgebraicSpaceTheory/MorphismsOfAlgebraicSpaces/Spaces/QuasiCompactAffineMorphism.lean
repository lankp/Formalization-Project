/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactAffineMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget

/-!
# Affine morphisms of schemes are quasi-compact

An affine morphism of schemes is quasi-compact as a morphism of algebraic spaces.

## References

* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03KG](https://stacks.math.columbia.edu/tag/03KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An affine morphism of schemes is quasi-compact as a morphism of algebraic spaces. -/
theorem isQuasiCompact_yoneda_map_of_isAffineHom {U V : BigFppfOver B S hS} (g : U ⟶ V)
    (haff : AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map g)) :
    IsQuasiCompact B S hS (yoneda.map g) := by
  have hps : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  refine isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS
    (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS V) (yoneda.map g) ?_
  intro T hTaff h
  obtain ⟨h₀, hh⟩ : ∃ h₀ : T ⟶ V, yoneda.map h₀ = h :=
    ⟨Yoneda.fullyFaithful.preimage h, Yoneda.fullyFaithful.map_preimage _⟩
  subst hh
  have hsq : IsPullback (pullback.fst h₀ g) (pullback.snd h₀ g) h₀ g :=
    IsPullback.of_hasPullback _ _
  have hafffst : AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B S hS).map (pullback.fst h₀ g)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (hsq.map (BigFppfOver.toScheme B S hS)).flip haff
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hTaff
  have haffP : IsAffine ((BigFppfOver.toScheme B S hS).obj (Limits.pullback h₀ g)) :=
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map (pullback.fst h₀ g))
  exact isQuasiCompactSpace_of_iso B S hS
    ((hsq.map yoneda).isoIsPullback _ _
      (IsPullback.of_hasPullback (yoneda.map h₀) (yoneda.map g)))
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ haffP)

end AlgebraicGeometry.Space

end
