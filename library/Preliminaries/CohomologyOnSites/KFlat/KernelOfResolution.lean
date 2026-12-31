/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionFactsOfSize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
import Preliminaries.ModulesOnSites.Sheaf.Abelian
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Preliminaries.CohomologyOnSites.KFlat.KFlatComplexesDefinition
public import Preliminaries.ModulesOnSites.Flat
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
import Preliminaries.ModulesOnSites.Sheaf.FlatCoverOfSize
import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree

/-!
# Truncations of complexes with flat terms, and the kernel of a K-flat resolution

Let `R` be a sheaf of commutative rings on a site. No universe of the site is related to that of the
sections of `R`.

## Main results

* `DCAG.SheafOfModules.KFlatResolution.isFlat_truncLE_X`: if a complex has flat terms and flat
  cycles, then its canonical truncations have flat terms.
* `DCAG.SheafOfModules.KFlatResolution.kernelSequence_shortExact_flat_kFlat_acyclic`: the kernel of
  a termwise surjective quasi-isomorphism between K-flat complexes with flat terms is an acyclic
  K-flat complex with flat terms.

## References

* [Stacks Project, Tag 0G7B](https://stacks.math.columbia.edu/tag/0G7B)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.SheafOfModules (IsFlat)

universe v u w

namespace DCAG.SheafOfModules.KFlatResolution

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

/-- A zero sheaf of modules is flat. -/
theorem isFlat_of_isZero {M : SheafOfModules.{w} (Tensor.ringSheaf R)} (hM : IsZero M) :
    IsFlat.{v, u, w, w} (O := R) M := by
  obtain ⟨Z, hZ, hflat⟩ := FlatCoproduct.containsZero_isFlat_ofSize R
  exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso R (hZ.iso hM) hflat

/-- If a complex `M` of sheaves of modules has flat terms and flat cycles, then the terms of its
canonical truncation `τ_{≤ n} M` are flat. -/
theorem isFlat_truncLE_X
    (M : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ)
    (hflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (M.X i))
    (hcyc : ∀ n : ℤ, IsFlat.{v, u, w, w} (O := R) (M.cycles n)) (n i : ℤ) :
    IsFlat.{v, u, w, w} (O := R) ((M.truncLE n).X i) := by
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso R (M.truncLEXIso n i hi).symm (hflat i)
  · exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso R (M.truncLEXIsoCycles i).symm (hcyc i)
  · exact isFlat_of_isZero R ((M.truncLE n).isZero_of_isStrictlyLE n i hi)

variable [(Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ M : SheafOfModules.{w} (Tensor.ringSheaf R),
    ((Tensor.sheafTensor.{_, _, _, w, w} R).obj M).Additive]
  [∀ K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ,
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- Let `α : L ⟶ K` be a termwise surjective quasi-isomorphism of K-flat complexes with flat terms.
Then `0 ⟶ Ker α ⟶ L ⟶ K ⟶ 0` is short exact, and `Ker α` is an acyclic K-flat complex with flat
terms. -/
theorem kernelSequence_shortExact_flat_kFlat_acyclic
    {K L : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf R)) ℤ}
    (hK : SheafOfModules.KFlat R K) (hflatK : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (K.X i))
    (hΛflat : ∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) (L.X i)) (hΛkflat : SheafOfModules.KFlat R L)
    (α : L ⟶ K) (hqis : QuasiIso α) (hαepi : Epi α) :
    (ShortComplex.kernelSequence α).ShortExact ∧
      (∀ i : ℤ, IsFlat.{v, u, w, w} (O := R) ((ShortComplex.kernelSequence α).X₁.X i)) ∧
      SheafOfModules.KFlat R (ShortComplex.kernelSequence α).X₁ ∧
      (ShortComplex.kernelSequence α).X₁.Acyclic := by
  have hS : (ShortComplex.kernelSequence α).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact α) inferInstance hαepi
  refine ⟨hS, fun i ↦ ?_, KFlatTwoOutOfThree.kFlat_left_of_shortExact R _ hS hflatK hΛkflat hK,
    hS.acyclic_X₁ hqis⟩
  exact FlatTwoOutOfThree.isFlat_left_of_shortExact R _
    (hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)) (hΛflat i) (hflatK i)

end DCAG.SheafOfModules.KFlatResolution

end
