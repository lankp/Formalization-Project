/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/KFlatIntoKInjectiveIsKInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex from a K-flat into a K-injective complex

Let `(C, O)` be a ringed site, `L` a K-flat and `I` a K-injective complex of `O`-modules. Then
`SheafHom(L, I)` is K-injective.

## Main results

* `AlgebraicGeometry.RingedSite.isKInjective_sheafHomComplex_of_isKFlat`: this statement.

## References

* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If `L` is K-flat and `I` is K-injective, then `SheafHom(L, I)` is K-injective. -/
@[stacks 0A96]
theorem isKInjective_sheafHomComplex_of_isKFlat
    (L I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) [I.IsKInjective] :
    (sheafHomComplex X L I).obj.IsKInjective := by
  refine ⟨fun {K} f hK ↦ ?_⟩
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _
    (IsKInjective.homotopyZero (curryHomEquiv X K L I f) (hL K hK))
  have h := curryCochainEquiv_delta X K L I (-1) ((curryCochainEquiv X K L I (-1)).symm z)
  rw [AddEquiv.apply_symm_apply] at h
  rw [Cochain.ofHom_zero, add_zero] at hz
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨(curryCochainEquiv X K L I (-1)).symm z, ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero]
  apply (curryCochainEquiv X K L I 0).injective
  exact (Cocycle.cochain_ofHom_homOf_eq_coe _).symm.trans (hz.trans h)

end AlgebraicGeometry.RingedSite

end
