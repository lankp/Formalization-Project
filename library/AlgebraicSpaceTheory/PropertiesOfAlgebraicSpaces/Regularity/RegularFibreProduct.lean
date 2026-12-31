/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.Descent.QuasiAffineFlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.ResolutionOfSurfaces.ImpliedProperties.LocalDomain

/-!
# Regularity of the fibre product of representable algebraic spaces

The algebraic space of a scheme is regular if and only if the scheme is, and the fibre product of
the algebraic spaces of schemes is the algebraic space of the fibre product of the schemes.

## Main results

* `DCAG.AlgebraicSpace.isRegularSpace_yonedaSpace_iff`: regularity for a scheme.
* `DCAG.AlgebraicSpace.isRegularSpace_pullback_iff`: regularity for a fibre product of
  schemes.

## References

* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space of a scheme is regular if and only if the scheme is (Stacks, Tag 03E8). -/
theorem isRegularSpace_yonedaSpace_iff (U : BigFppfOver B S hS) :
    IsRegularSpace (yonedaSpace B S hS U) ↔ IsRegular ((BigFppfOver.toScheme B S hS).obj U) :=
  exists_atlas_iff_of_representable B S hS _ IsRegular U (Iso.refl _)

/-- Let `U ⟶ W` and `V ⟶ W` be morphisms of schemes over `S` and `P` a fibre product of the schemes.
The fibre product of the algebraic spaces of `U` and `V` over that of `W` is regular if and only if
`P` is. -/
theorem isRegularSpace_pullback_iff {U V W : BigFppfOver B S hS} (φ : U ⟶ W) (ψ : V ⟶ W)
    {P : Scheme.{u}} {p : P ⟶ (BigFppfOver.toScheme B S hS).obj U}
    {q : P ⟶ (BigFppfOver.toScheme B S hS).obj V}
    (sq : IsPullback p q ((BigFppfOver.toScheme B S hS).map φ)
      ((BigFppfOver.toScheme B S hS).map ψ)) :
    IsRegularSpace (pullback (representedSpaceMap B S hS φ) (representedSpaceMap B S hS ψ)) ↔
      IsRegular P := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have sq₁ := AlgebraicSpaces.isPullback_hom B S hS
    (IsPullback.of_hasPullback (representedSpaceMap B S hS φ) (representedSpaceMap B S hS ψ))
  have sq₂ : IsPullback (yoneda.map (pullback.fst φ ψ)) (yoneda.map (pullback.snd φ ψ))
      (representedSpaceMap B S hS φ).hom (representedSpaceMap B S hS ψ).hom :=
    (IsPullback.of_hasPullback φ ψ).map yoneda
  let e : (pullback (representedSpaceMap B S hS φ) (representedSpaceMap B S hS ψ)).1 ≅
      yoneda.obj (pullback φ ψ) := sq₁.isoIsPullback _ _ sq₂
  let e' : (BigFppfOver.toScheme B S hS).obj (pullback φ ψ) ≅ P :=
    ((IsPullback.of_hasPullback φ ψ).map (BigFppfOver.toScheme B S hS)).isoIsPullback _ _ sq
  exact (exists_atlas_iff_of_representable B S hS _ IsRegular _ e).trans
    ⟨IsRegular.of_iso e'.symm, IsRegular.of_iso e'⟩

end DCAG.AlgebraicSpace
