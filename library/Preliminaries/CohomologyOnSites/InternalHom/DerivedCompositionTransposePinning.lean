/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionTransposePinning.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionAsTranspose
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingOnModels
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison

/-!
# Composition of derived internal Homs of complexes

Let `(C, O)` be a ringed site and `K`, `L`, `M` complexes of `O`-modules. The composition
`RSheafHom(L, M) ⊗ᴸ RSheafHom(K, L) ⟶ RSheafHom(K, M)` is compatible with the map
`Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` that corresponds under the tensor-Hom
adjunction to the double contraction.

## Main results

* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_composition_doubleContraction`: this
  statement.

## References

* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The composition of internal Hom complexes corresponds in `D(O)` to the double contraction. -/
theorem homComplexDerivedComposition_eq_curryHomEquiv_doubleContraction
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    homComplexDerivedComposition X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)
        K L M =
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).toTensor
          (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj ≫
        DerivedCategory.Q.map
          (curryHomEquiv X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj
            (sheafHomComplex X K M).obj (doubleContraction X K L M)) := by
  rw [homComplexDerivedComposition, curryHomEquiv_doubleContraction]

/-- The maps `σ : SheafHom(-, -) ⟶ RSheafHom(-, -)` are compatible with the composition:
`(σ ⊗ σ) ≫ comp` is the map `Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)` that corresponds
to the double contraction, followed by `σ`. -/
theorem strictlyPerfectHomComparison_composition_doubleContraction
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    derivedTensorMap X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)
          (strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) L M)
          (strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) K L) ≫
        derivedSheafHomComposition X (DCAG.SheafOfModules.canonicalDerivedTensorProduct X)
          (derivedInternalHomOfBifunctor X) (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).toTensor
          (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj ≫
        DerivedCategory.Q.map
          (curryHomEquiv X (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj
            (sheafHomComplex X K M).obj (doubleContraction X K L M)) ≫
          strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) K M := by
  rw [strictlyPerfectHomComparison_composition X
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X) (derivedInternalHomOfBifunctor X)
      K L M,
    homComplexDerivedComposition_eq_curryHomEquiv_doubleContraction X K L M, Category.assoc]

end AlgebraicGeometry.RingedSite

end
