/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwistedDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.TwistDegreeOne
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.Tags.StacksAttribute

/-!
# Direct sums of a sheaf with no higher cohomology

Let `X` be a quasi-compact quasi-separated scheme and let `ℱ` be an `𝒪_X`-module whose
cohomology vanishes in positive degrees. Cohomology of such an `X` commutes with arbitrary
direct sums, so the same vanishing holds for `⨁_{j ∈ J} ℱ`, and therefore every such direct sum
is right acyclic for `Γ(X, -)`, with global sections `⨁_{j ∈ J} Γ(X, ℱ)`.

On the blowup `X = Proj(⨁_{n ≥ 0} Iⁿ)` of an affine scheme `Spec A` in an ideal `I` this applies
to the twists `𝒪_X(q)`: for `q` above the threshold of [Stacks, Tag 0AG7] the twist has no
higher cohomology, so every direct sum of copies of `𝒪_X(q)` is right acyclic for `Γ(X, -)`, and
the identification of [Stacks, Tag 0AG6] turns the resulting module of sections into a direct
sum of copies of `Iⁿ`.

## Implementation notes

The vanishing hypothesis is stated for the `ℤ`-indexed `CategoryTheory.Functor.rightDerivedPlus`,
which is the indexing `CategoryTheory.Functor.rightAcyclic` is defined against, while the
preservation of direct sums is available for the `ℕ`-indexed
`CategoryTheory.Functor.rightDerived`; `DCAG.DerivedIndexing.rightDerivedIso` carries the
statement between the two.

The two topological hypotheses of the direct-sum theorem are already discharged for a scheme, so
quasi-compactness and quasi-separatedness of the space are the only hypotheses here. For the
affine blowup both are available: quasi-compactness because the blowup of a Noetherian affine
scheme is proper over its base, and quasi-separatedness because it is separated over an affine
base.

## References

* [Stacks Project, Tag 01AI](https://stacks.math.columbia.edu/tag/01AI)
* [Stacks Project, Tag 01FF](https://stacks.math.columbia.edu/tag/01FF)
* [Stacks Project, Tag 0AG6](https://stacks.math.columbia.edu/tag/0AG6)
* [Stacks Project, Tag 0AG7](https://stacks.math.columbia.edu/tag/0AG7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry DCAG.AlgebraicGeometry.TopDegreeBaseChange

universe u

namespace DCAG.Blowup

attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- **The affine blowup is quasi-separated**: it is separated over an affine, hence
quasi-separated, base. -/
instance quasiSeparatedSpace_blowUpSpec : QuasiSeparatedSpace (blowUpSpec I) :=
  quasiSeparatedSpace_of_quasiSeparated (toSpec I)

/-- The twist `𝒪_X(q)` on the affine blowup `X = Proj(⨁_{n ≥ 0} Iⁿ)`, with its type declared at
`X.Modules`. -/
abbrev blowUpTwist (q : ℤ) : (blowUpSpec I).Modules :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (reesGrading I) q

end DCAG.Blowup

end
