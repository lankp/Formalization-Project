/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceExistence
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
# Uniqueness of the residual space at a point

Two residual spaces of an algebraic space `X` at a point `x` are isomorphic over `X`, by a unique
isomorphism.  With `AlgebraicGeometry.Space.exists_isResidualSpaceAt` this is Stacks 06QZ.

## Main results

* `AlgebraicGeometry.Space.existsUnique_iso_of_isResidualSpaceAt`: the uniqueness.

## References

* [Stacks Project, Tag 06QX](https://stacks.math.columbia.edu/tag/06QX)
* [Stacks Project, Tag 06QY](https://stacks.math.columbia.edu/tag/06QY)
* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The fiber product of two residual spaces at a point projects isomorphically to the first: the
projection is a monomorphism from a nonempty space (Stacks 06QX and 06QY). -/
private theorem isIso_pullback_fst_of_isResidualSpaceAt (hX : IsAlgebraicSpace B S hS X)
    {x : points B S hS X} {Z Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : Z ⟶ X} {f' : Z' ⟶ X}
    (hf : IsResidualSpaceAt B S hS X x f) (hf' : IsResidualSpaceAt B S hS X x f') :
    IsIso (pullback.fst f f') := by
  obtain ⟨hZ, -, hred, hnoeth, ⟨z⟩, hsub, hz⟩ := hf
  obtain ⟨hZ', _, -, -, ⟨z'⟩, -, hz'⟩ := hf'
  obtain ⟨w, -, -⟩ := exists_points_of_isPullback B S hS (IsPullback.of_hasPullback f f') z z'
    ((hz z).trans (hz' z').symm)
  have : Mono (pullback.fst f f') := pullback.fst_of_mono
  exact (isEmpty_points_or_isIso_of_mono_of_hasFinitePresentationCover B S hS
    (isAlgebraicSpace_pullback B S hS f f' hZ hZ' hX) hZ (pullback.fst f f')
    ((isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover B S hS Z hZ).1
      ⟨hred, hnoeth, ⟨z⟩, hsub⟩)).resolve_left fun h ↦ h.false w

/-- **Stacks 06QZ**, uniqueness.  Two residual spaces `f : Z ⟶ X` and `f' : Z' ⟶ X` of an algebraic
space `X` at a point `x` are isomorphic over `X`, by a unique isomorphism. -/
@[stacks 06QZ "uniqueness"]
theorem existsUnique_iso_of_isResidualSpaceAt (hX : IsAlgebraicSpace B S hS X)
    {x : points B S hS X} {Z Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Z ⟶ X) (f' : Z' ⟶ X)
    (hf : IsResidualSpaceAt B S hS X x f) (hf' : IsResidualSpaceAt B S hS X x f') :
    ∃! e : Z' ≅ Z, e.hom ≫ f = f' := by
  have := isIso_pullback_fst_of_isResidualSpaceAt B S hS hX hf hf'
  have := isIso_pullback_fst_of_isResidualSpaceAt B S hS hX hf' hf
  have : IsIso (pullback.snd f f') := by
    rw [← pullbackSymmetry_hom_comp_fst]
    infer_instance
  have : Mono f := hf.2.1
  have h : ((asIso (pullback.snd f f')).symm ≪≫ asIso (pullback.fst f f')).hom ≫ f = f' := by
    rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc, pullback.condition,
      IsIso.inv_hom_id_assoc]
  exact ⟨_, h, fun e he ↦ Iso.ext ((cancel_mono f).1 (he.trans h.symm))⟩

end AlgebraicGeometry.Space

end
