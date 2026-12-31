/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IrreducibleDevissage/IntegralSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Support
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Irreducible closed subsets as integral closed subschemes

## Main results

* `IrreducibleDevissage.isIntegral_subscheme_vanishingIdeal_of_isIrreducible`: the reduced structure
  on an irreducible closed subset is integral.
* `DCAG.AlgebraicGeometry.IrreducibleDevissage.exists_isIntegral_isClosedImmersion_range_eq`: an
  irreducible closed subset is the image of a closed immersion of an integral scheme.
* `DCAG.AlgebraicGeometry.IrreducibleDevissage.exists_isZero_idealPowSmul`: a power of the ideal of
  a closed subset annihilates a coherent module supported in it.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01Y9](https://stacks.math.columbia.edu/tag/01Y9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.IrreducibleDevissage

variable {X : Scheme.{u}}

/-- The reduced structure on an irreducible closed subset is integral. -/
theorem isIntegral_subscheme_vanishingIdeal_of_isIrreducible (Z : Closeds X)
    (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  have hirr : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme X _
      (by rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]; exact hZ)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- An irreducible closed subset of a scheme is the image of a closed immersion of an integral
scheme. -/
theorem exists_isIntegral_isClosedImmersion_range_eq (Z : Closeds X)
    (hZ : IsIrreducible (Z : Set X)) :
    ∃ (W : Scheme.{u}) (i : W ⟶ X) (_ : IsClosedImmersion i) (_ : IsIntegral W),
      Set.range i.base = (Z : Set X) :=
  ⟨(Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
    (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι, inferInstance,
    isIntegral_subscheme_vanishingIdeal_of_isIrreducible Z hZ,
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z⟩

/-- Let `F` be a coherent module on a Noetherian scheme whose support is contained in a closed
subset `Z`, and let `I` be the ideal of `Z`.  Then `I ^ n F = 0` for some `n`. -/
theorem exists_isZero_idealPowSmul [IsNoetherian X] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsCoherent] (Z : Closeds X) (hZ : SheafOfModules.supp F ⊆ (Z : Set X)) :
    ∃ n : ℕ, IsZero
      (IdealPowerSmul.idealPowSmul (IdealPowerSmul.closedIdeal Z) n F).toSheafOfModules := by
  obtain ⟨n, hn⟩ := IdealPowerSmul.exists_supp_idealPowSmul_subset F ⊥ Z (by simpa using hZ)
  refine ⟨n, DevissageNoetherian.isZero_of_supp_eq_empty _ ?_⟩
  simpa using Set.subset_empty_iff.mp (by simpa using hn)

end DCAG.AlgebraicGeometry.IrreducibleDevissage

end
