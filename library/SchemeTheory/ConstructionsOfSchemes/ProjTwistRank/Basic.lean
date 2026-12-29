/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistRank/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.TensorProductRightExact
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.ConstructionsOfSchemes.ProjTrivialization.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic

/-!
# The line bundles on projective space have rank one

Let `R` be a commutative ring and write `ℙⁿ_R = Proj R[T₀, …, Tₙ]` for the total-degree grading.
The Serre twist `𝒪(d)` is invertible for every `d : ℤ`, because the standard opens `D₊(Tᵢ)` are
attached to the degree-one elements `Tᵢ` and cover `ℙⁿ_R`; on a scheme an invertible sheaf of
modules is finite locally free of rank one, the stalks of a scheme being local rings. The same
rank-one statement for the structure sheaf `𝒪` is the free sheaf on a one-element index type.

The point of the file is the *spelling*: rank-one-ness is recorded as
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`, which is the class the
exterior-power machinery consumes. With it the exterior powers `⋀^q 𝒪(d)` above the rank vanish:
the rank of `⋀^q` of a rank-one sheaf is `binom(1, q) = 0` for `q ≥ 2`, a sheaf of rank zero has
one-element stalks, and a sheaf of modules with one-element stalks has vanishing identity, hence
is a zero object.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading`: the standard opens of
  `ℙⁿ_R` are attached to elements of degree one, the hypothesis under which the twists are
  invertible.

## Implementation notes

The two rank-one facts are plain theorems, not instances. Finite local freeness of a fixed rank
quantifies over the objects of the site through its local-generator data, so declaring it as an
instance makes instance search traverse the site; the vanishing statements below therefore name
it as a local hypothesis, as
`library/SchemeTheory/CohomologyOfSchemes/ProjKoszulComplex/LocallyFree.lean`
records.

Those local hypotheses carry an explicit `R :=` ascription, because the sheaf of rings of
`ℙⁿ_R` has three definitionally equal spellings — the `sheafCompose` of the `Proj` structure
sheaf that `twistingSheaf` is indexed by, `AlgebraicGeometry.Scheme.ringCatSheaf`, and
`CategoryTheory.Sheaf.toRingCat` — and instance search matches the head syntactically. This is
the discipline of `StacksFrontier/AlgebraicGeometry/DeRham/KunnethDegreewise.lean`.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjTwistRank

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjTrivialization

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The standard opens `D₊(Tᵢ)` of `ℙⁿ_R` are attached to elements of degree one**, so `ℙⁿ_R`
satisfies the hypothesis of [Stacks, Tag 01MT] under which the Serre twists are invertible. -/
theorem degreeOneCover_polyGrading :
    DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.DegreeOneCover (polyGrading R n) := by
  refine top_le_iff.1 ?_
  rw [← iSup_basicOpen_X_eq_top R n]
  exact iSup_le fun i => le_iSup_of_le ⟨MvPolynomial.X i, X_mem_one R n i⟩ le_rfl

end DCAG.AlgebraicGeometry.ProjTwistRank

end
