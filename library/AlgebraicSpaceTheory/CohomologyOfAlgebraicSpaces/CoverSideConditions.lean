/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverSideConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedAffineBase

/-!
# Finiteness conditions over an affine base

## Main results

* `AlgebraicGeometry.Space.isReasonableSpace_of_isSeparated_toBase`: an algebraic space that is
  separated over an affine scheme is reasonable.
* `AlgebraicGeometry.Space.isQuasiCompact_of_compactSpace_source`: a morphism from a quasi-compact
  scheme to an algebraic space separated over a quasi-separated base is quasi-compact.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- A finite locally free scheme of rank zero over a field is empty. -/
theorem isEmpty_of_isFiniteLocallyFreeOfRank_zero_of_specTarget {K : Type u} [Field K]
    {Z : AlgebraicGeometry.Scheme.{u}} (f : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of K))
    (h : IsFiniteLocallyFreeOfRank f 0) : IsEmpty Z := by
  let _ : Algebra K ↑Γ(Z, ⊤) :=
    ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom.toAlgebra
  obtain ⟨_, _, hrank⟩ := (isFiniteLocallyFreeOfRank_iff_finrank_sections_eq f 0).1 h
  have hzero : ∀ x : ↑Γ(Z, ⊤), x = 0 := (finrank_zero_iff_forall_zero (K := K)).1 hrank
  have hsub : Subsingleton ↑Γ(Z, ⊤) := ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  have := AlgebraicGeometry.isAffine_of_isAffineHom f
  exact ⟨fun z ↦ (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hsub).elim (Z.isoSpec.hom.base z)⟩

end DCAG.Morphisms

namespace AlgebraicGeometry

end AlgebraicGeometry

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space that is separated over an affine scheme is reasonable. -/
theorem isReasonableSpace_of_isSeparated_toBase (hSaff : IsAffine S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X)) :
    IsReasonableSpace B S hS X := by
  have habs : IsAbsolutelySeparated B S hS X :=
    isAbsolutelySeparated_of_isSeparated_to_affine B S hS (Over.mk (𝟙 (B.obj hS))) hSaff
      ((isTerminalYonedaTerminalObj B S hS).from X) hXsep
  exact isReasonableSpace_of_isVeryReasonableSpace B S hS X hX
    (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS X hX
      (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS X hX
        (isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated B S hS X habs)))

/-- A morphism from a quasi-compact scheme to an algebraic space that is separated over the
quasi-separated scheme `S` is quasi-compact. -/
theorem isQuasiCompact_of_compactSpace_source [QuasiSeparatedSpace S]
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    (hWc : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X)) :
    IsQuasiCompact B S hS c := by
  have hbase : QuasiSeparatedSpace
      ((BigFppfOver.toScheme B S hS).obj (Over.mk (𝟙 (B.obj hS)))) :=
    inferInstanceAs (QuasiSeparatedSpace S)
  refine isQuasiCompact_of_comp_of_isQuasiSeparated B S hS c
    ((isTerminalYonedaTerminalObj B S hS).from X) (isAlgebraicSpace_yoneda B S hS W)
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS)))) ?_
    (isQuasiSeparated_of_isSeparated B S hS hXsep)
  rw [show c ≫ (isTerminalYonedaTerminalObj B S hS).from X =
      yoneda.map (Over.mkIdTerminal.from W) from
    (isTerminalYonedaTerminalObj B S hS).hom_ext _ _]
  exact isQuasiCompact_yoneda_map_of_compactSpace B S hS _ hWc hbase

end AlgebraicGeometry.Space

end
