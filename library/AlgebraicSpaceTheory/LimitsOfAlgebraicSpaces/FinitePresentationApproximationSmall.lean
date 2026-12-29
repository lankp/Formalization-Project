/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationApproximationSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.NoetherianApproximationInduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeApproximationOfSmall
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeFinitePresentationApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints

/-!
# Approximation by spaces of finite presentation, for spaces with small atlases

Stacks 09NS writes a quasi-compact quasi-separated algebraic space `X` over a quasi-separated
algebraic space `Y` as a directed limit of algebraic spaces of finite presentation over `Y` with
affine transition morphisms. This file proves it when `X` and `Y` have étale atlases smaller than
the cofinality of the size cutoff of the site, which is what absolute Noetherian approximation
(`AlgebraicGeometry.Space.hasSmallNoetherianApproximation_of_etaleAtlas`) needs.

The proof is the one of the Stacks project: the image of `X` lies in a quasi-compact open subspace
`V` of `Y` (viewed over `Spec ℤ`); `X ⟶ V` is a limit of morphisms of quasi-separated algebraic
spaces of finite type over `Spec ℤ` (Stacks 0GS3, from the small approximations of `X` and `V`);
base changing the stages back to `Y` concludes
(`AlgebraicGeometry.Space.exists_isLimit_finitePresentation_of_hasRelativeApproximation`).

## Main results

* `AlgebraicGeometry.Space.exists_quasiCompact_openSubspace_factor`: a morphism from a
  quasi-compact algebraic space factors through a quasi-compact open subspace of the target.

## References

* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A morphism from a quasi-compact algebraic space factors through a quasi-compact open
subspace of the target.** The image of `|X|` in `|Y|` is compact; it is covered by finitely many
open compact subsets of `|Y|` (Stacks 03E4 and the local compactness of `|Y|`), whose union is
the point set of a quasi-compact open subspace (Stacks 03BZ), through which `f` factors by Stacks
03IE. -/
theorem exists_quasiCompact_openSubspace_factor {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hXqc : IsQuasiCompactSpace B S hS X) (f : X ⟶ Y) :
    ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧ (∃ fV : X ⟶ V.toFunctor, fV ≫ V.ι = f) ∧
      IsQuasiCompactSpace B S hS V.toFunctor := by
  classical
  let := pointTopology B S hS X
  let := pointTopology B S hS Y
  have _ : CompactSpace (points B S hS X) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS X hX).mp hXqc
  have hK : IsCompact (Set.range (pointsMap B S hS X f)) :=
    Set.image_univ ▸ isCompact_univ.image (continuous_pointsMap B S hS f)
  choose N hNo hNc hNy using fun y : points B S hS Y =>
    ((hasBasis_nhds_isOpen_isCompact B S hS Y hY y).mem_iff.mp Filter.univ_mem).imp fun _ h => h.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hNo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hNy y⟩)
  let W : Set (points B S hS Y) := ⋃ i ∈ t, N i
  have hWo : IsOpen W := isOpen_biUnion fun i _ => hNo i
  have hWc : IsCompact W := t.finite_toSet.isCompact_biUnion fun i _ => hNc i
  let V := openSubspaceOfPoints B S hS Y W
  have hV : IsOpenSubspace B S hS V := isOpenSubspace_openSubspaceOfPoints B S hS hY W hWo
  have hrange : Set.range (pointsMap B S hS V.toFunctor V.ι) = W :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS W
  exact ⟨V, hV, (factorsThrough_openSubspace_iff_points B S hS hY hX V hV f).mpr (hrange ▸ ht),
    isQuasiCompactSpace_of_isCompact_range B S hS hY hV (hrange ▸ hWc)⟩

end AlgebraicGeometry.Space

end
