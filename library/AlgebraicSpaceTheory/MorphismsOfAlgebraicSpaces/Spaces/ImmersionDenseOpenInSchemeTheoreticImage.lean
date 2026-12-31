/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ImmersionDenseOpenInSchemeTheoreticImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ImmersionSchemeTheoreticallyDenseOpen

/-!
# An immersion and its scheme-theoretic image

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced`: the
  source of an immersion that is quasi-compact or has reduced source is a dense open subspace of the
  scheme-theoretic image.

## References

* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-- Let $h \colon Z \to X$ be an immersion of algebraic spaces that is quasi-compact or has reduced
source, and let $\overline Z$ be its scheme-theoretic image.  The morphism from `Z` to $\overline Z$
is an open immersion and an isomorphism onto its range, its range is a scheme-theoretically dense
open subspace of $\overline Z$, and the points of `Z` are dense in those of $\overline Z$. -/
@[stacks 088G]
theorem isOpenImmersion_and_dense_toSchemeTheoreticImage_of_qc_or_reduced
    {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hZ : IsAlgebraicSpace B S hS Z)
    (hX : IsAlgebraicSpace B S hS X) (h : Z ⟶ X) (hh : IsImmersion B S hS h)
    (hq_or_hr : IsQuasiCompact B S hS h ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W)) :
    IsOpenImmersion B S hS (toSchemeTheoreticImage B S hS h) ∧
      IsIso (Subfunctor.toRange (toSchemeTheoreticImage B S hS h)) ∧
      IsOpenSubspace B S hS (Subfunctor.range (toSchemeTheoreticImage B S hS h)) ∧
      IsSchemeTheoreticallyDense B S hS (Subfunctor.range (toSchemeTheoreticImage B S hS h)) ∧
      DenseRange (pointsMap B S hS Z (toSchemeTheoreticImage B S hS h)) := by
  have hopen := isOpenImmersion_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hh hq_or_hr
  have : Mono (toSchemeTheoreticImage B S hS h) := mono_of_isOpenImmersion B S hS _ hopen
  exact ⟨hopen, inferInstance,
    isOpenSubspace_range_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hh hq_or_hr,
    isSchemeTheoreticallyDense_range_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hh
      hq_or_hr,
    denseRange_pointsMap_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hq_or_hr⟩

end AlgebraicGeometry.Space

end
