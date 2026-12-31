/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/IndQuasiAffineSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite

/-!
# Separated and quasi-finite morphisms are ind-quasi-affine

Mathlib's `AlgebraicGeometry.LocallyQuasiFinite` does not imply that a morphism is locally of finite
type, by `Spec ℚ ⟶ Spec ℤ`. So the statements assume both; together they are what the Stacks Project
calls locally quasi-finite ([Stacks, Tag 01TD]).

## Main results

* `AlgebraicGeometry.isQuasiAffine_of_isSeparated_of_locallyQuasiFinite`: a quasi-compact scheme
  that is separated and quasi-finite over an affine scheme is quasi-affine.
* `AlgebraicGeometry.isIndQuasiAffineHom_of_isSeparated_of_locallyQuasiFinite`: a separated and
  locally quasi-finite morphism is ind-quasi-affine.

## References

* [Stacks Project, Tag 0AP9](https://stacks.math.columbia.edu/tag/0AP9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A quasi-compact scheme that is separated and quasi-finite over an affine scheme is quasi-affine.
See also [EGA IV, 8.11.2], [EGA IV, 18.12.12], [SGA 1, VIII 6.2]. -/
theorem isQuasiAffine_of_isSeparated_of_locallyQuasiFinite {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsAffine Y] [CompactSpace X] [IsSeparated g] [LocallyQuasiFinite g]
    [LocallyOfFiniteType g] : Scheme.IsQuasiAffine X := by
  have hX : QuasiCompact (g ≫ terminal.from Y) := by
    rw [terminal.comp_from]
    exact (compactSpace_iff_quasiCompact X).mp ‹CompactSpace X›
  have : QuasiCompact g := QuasiCompact.of_comp g (terminal.from Y)
  have h : Scheme.IsQuasiAffine (⊤ : X.Opens).toScheme :=
    (isQuasiAffineHom_of_locallyQuasiFinite g).isQuasiAffine_preimage ⊤ (isAffineOpen_top Y)
  exact Scheme.IsQuasiAffine.of_isImmersion X.topIso.inv

/-- A separated morphism that is locally quasi-finite and locally of finite type is
ind-quasi-affine. -/
@[stacks 0AP9]
instance isIndQuasiAffineHom_of_isSeparated_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f] :
    IsIndQuasiAffineHom f := by
  refine ⟨fun U hU ↦ ⟨fun W hW ↦ ?_⟩⟩
  have : IsAffine U.toScheme := hU
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  exact isQuasiAffine_of_isSeparated_of_locallyQuasiFinite (W.ι ≫ f ∣_ U)

end AlgebraicGeometry
