/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/QuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# Quasi-separated and quasi-compact representable spaces

The space represented by a scheme `T` of the site is quasi-separated if and only if the scheme `T`
is.  The image of a quasi-compact space on points is quasi-compact.

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace`: the case of
  a scheme (Stacks 03JX).

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The image on points of a morphism from a quasi-compact algebraic space is quasi-compact. -/
theorem pointsRange_isCompact {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G) (hqc : IsQuasiCompactSpace B S hS F) :
    @IsCompact _ (pointTopology B S hS G) (Set.range (pointsMap B S hS F f)) :=
  have := (isQuasiCompactSpace_iff_compactSpace_points B S hS F hF).1 hqc
  isCompact_range (continuous_pointsMap B S hS f)

/-- **Stacks 03JX, `(η) ∧ (θ) ⇔ (ι)`, for a representable space**.  The algebraic space represented
by a scheme `T` of the site is quasi-separated if and only if the scheme `T` is quasi-separated.
-/
theorem isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace (T : BigFppfOver B S hS) :
    IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T) ↔
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj T) := by
  refine ⟨fun h ↦ (quasiSeparatedSpace_iff_forall_affineOpens).2 fun U V ↦ ?_, fun hT ↦
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _
      ⟨T, hT, ⟨Functor.RepresentableBy.yoneda T⟩⟩⟩
  have hqc (W : ((BigFppfOver.toScheme B S hS).obj T).affineOpens) :
      IsQuasiCompactSpace B S hS (representableOpenSubobject B S hS T W).toFunctor :=
    representableOpenSubobject_isQuasiCompact B S hS T W
      (isCompact_iff_compactSpace.1 W.2.isCompact)
  let e := (Subfunctor.isPullback_homOfLe
    (representableOpenSubobject_inf B S hS T U.1 V.1)).isoPullback
  have := compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS (IsQuasiCompactSpace.of_iso B S hS
    (isQuasiCompactSpace_pullback B S hS _ _ (representableOpenSubobject_isOpen B S hS T U).1
      (isAlgebraicSpace_yoneda B S hS T) (hqc U) (hqc V) h)
    (e.symm ≪≫ (representableOpenSubobjectIso B S hS T _).symm))
  exact isCompact_iff_compactSpace.2 this

end AlgebraicGeometry.Space

end
