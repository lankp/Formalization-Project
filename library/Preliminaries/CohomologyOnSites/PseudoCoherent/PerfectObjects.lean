/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherentSites/PerfectToPseudoCoherentGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; moved to this folder; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations

/-!
# Perfect objects are pseudo-coherent

Let `(C, O)` be a ringed site. A perfect object of `D(O)` is `m`-pseudo-coherent for every integer
`m`, for its local strictly perfect models are approximations in all degrees.

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentComplexFrom_of_isPerfectComplex`
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isPerfect`

## References

* [Stacks Project, Tag 08G8](https://stacks.math.columbia.edu/tag/08G8)
-/

@[expose] public section

open CategoryTheory
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A perfect complex is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentComplexFrom_of_isPerfectComplex
    {K : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (hK : X.IsPerfectComplex K)
      (m : ℤ) :
    X.IsPseudoCoherentComplexFrom K m := fun U ↦
  let ⟨S, hS, h⟩ := hK U
  ⟨S, hS, fun _ f hf ↦ let ⟨P, hP, q, _⟩ := h f hf
    ⟨P, hP, q, CochainComplex.isApproximation_of_quasiIso q m⟩⟩

/-- A perfect object of `D(O)` is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentFrom_of_isPerfect [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]
    {E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))} (hE : X.IsPerfect E) (m : ℤ) :
    X.IsPseudoCoherentFrom E m :=
  let ⟨K, hK, e⟩ := hE
  ⟨K, X.isPseudoCoherentComplexFrom_of_isPerfectComplex hK m, e⟩

end AlgebraicGeometry.RingedSite

end
