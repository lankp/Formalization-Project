/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceFieldSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFactorization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceUniqueness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Residual spaces that are spectra of fields

A residual space of an algebraic space `X` at a point `x` is the spectrum of a field if and only if
`x` is represented by a monomorphism from the spectrum of a field.  This holds at every point of a
decent algebraic space.

## Main results

* `AlgebraicGeometry.Space.exists_isIso_fieldMorphism_iff_hasMonomorphicFieldRepresentative`: the
  equivalence at a point (Stacks 0H1R).
* `AlgebraicGeometry.Space.exists_isIso_fieldMorphism_of_isDecentSpace`: the residual spaces of a
  decent algebraic space are spectra of fields (Stacks 0H1R).

## Implementation notes

That `Z` is the spectrum of a field is expressed by a field-valued point of `Z` whose morphism
`Spec k ⟶ Z` is an isomorphism.

## References

* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
* [Stacks Project, Tag 0H1R](https://stacks.math.columbia.edu/tag/0H1R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0H1R**, the equivalence.  A residual space `f : Z ⟶ X` of an algebraic space `X` at a
point `x` is the spectrum of a field if and only if `x` is represented by a monomorphism from the
spectrum of a field.

Such a monomorphism is a residual space at `x`, hence isomorphic to `Z` over `X`. -/
@[stacks 0H1R "the equivalence at a point"]
theorem exists_isIso_fieldMorphism_iff_hasMonomorphicFieldRepresentative
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X) (f : Z ⟶ X)
    (hf : IsResidualSpaceAt B S hS X x f) :
    (∃ q : FieldValuedPoint B S hS Z, IsIso (fieldMorphism B S hS Z q)) ↔
      HasMonomorphicFieldRepresentative B S hS X x := by
  constructor
  · rintro ⟨q, hq⟩
    have hm : Mono (fieldMorphism B S hS Z q) := IsIso.mono_of_iso _
    refine ⟨FieldValuedPoint.map B S hS Z f q, ?_, ?_⟩
    · rw [← pointsMap_class, hf.2.2.2.2.2.2]
    · rw [fieldMorphism_map]
      exact mono_comp' hm hf.2.1
  · rintro ⟨p, hpx, hp⟩
    obtain ⟨e, -, -⟩ := existsUnique_iso_of_isResidualSpaceAt B S hS hX f _ hf
      (isResidualSpaceAt_fieldMorphism_of_mono B S hS x p hpx hp)
    refine ⟨{ p with value := yonedaEquiv e.hom }, ?_⟩
    have : fieldMorphism B S hS Z { p with value := yonedaEquiv e.hom } = e.hom :=
      yonedaEquiv.symm_apply_apply e.hom
    rw [this]
    infer_instance

/-- **Stacks 0H1R**, the assertion for a decent algebraic space.  The residual spaces of a decent
algebraic space are spectra of fields. -/
@[stacks 0H1R "the assertion for a decent algebraic space"]
theorem exists_isIso_fieldMorphism_of_isDecentSpace (hX : IsAlgebraicSpace B S hS X)
    (hdecent : IsDecentSpace B S hS X) (x : points B S hS X) (f : Z ⟶ X)
    (hf : IsResidualSpaceAt B S hS X x f) :
    ∃ q : FieldValuedPoint B S hS Z, IsIso (fieldMorphism B S hS Z q) :=
  (exists_isIso_fieldMorphism_iff_hasMonomorphicFieldRepresentative B S hS hX x f hf).2
    (IsDecentSpace.hasMonomorphicFieldRepresentative B S hS X hdecent x)

end AlgebraicGeometry.Space

end
