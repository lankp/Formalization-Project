/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PointDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkPseudoCoherent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Detecting zero perfect complexes by maps into residue-field skyscrapers

Let `X` be a Noetherian scheme and `K` a perfect object of `D(𝒪_X)`. If
`Hom(K, 𝒪_x[i]) = 0` for every closed point `x` and every `i ∈ ℤ`, where `𝒪_x` is the skyscraper
sheaf at `x` with value `κ(x)`, then `K = 0`. This is the global consequence of
[Stacks, Tag 0G03] part (4) that the criterion [Stacks, Tag 0G24] consumes (its hypothesis (3)).

The proof: the stalk functor at `x` is left adjoint to the skyscraper functor at `x`, both exact,
so `Hom(K, 𝒪_x[i]) = Hom(K_x, κ(x)[i])` in `D(𝒪_{X,x})`. The derived stalk `K_x` is
pseudo-coherent, so bounded above with finite cohomology; if it is nonzero its top cohomology
module is a nonzero finite module over the local ring `𝒪_{X,x}`, which has a nonzero map to
`κ(x)` by Nakayama's lemma, and that map gives a nonzero morphism `K_x ⟶ κ(x)[-t]`. Hence every
cohomology sheaf of `K` has zero stalk at every closed point; a nonzero coherent sheaf on a
quasi-compact scheme has a closed point in its support, so `K = 0`.

## References

* [Stacks Project, Tag 0G03](https://stacks.math.columbia.edu/tag/0G03)
* [Stacks Project, Tag 0G24](https://stacks.math.columbia.edu/tag/0G24)
* [Stacks Project, Tag 0GWZ](https://stacks.math.columbia.edu/tag/0GWZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Local algebra -/

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

variable (A)

/-- The residue field `κ = A_𝔪 / 𝔪A_𝔪` of a local ring, as an object of `Mod_A`. -/
abbrev residueFieldObj : ModuleCat.{u} A := residueFieldModuleCat (IsLocalRing.maximalIdeal A)

end Local

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

end
