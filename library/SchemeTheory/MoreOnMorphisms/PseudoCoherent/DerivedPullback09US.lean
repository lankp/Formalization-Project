/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPullback09US.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.SideCondition
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentSummand
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.CohomologyOfSheaves.RelativeTorIndependentBaseChange
import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion
import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineOpenSideCondition
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
import Preliminaries.MoreOnAlgebra.Absolute
import Preliminaries.MoreOnAlgebra.Flat
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived pullback of a relatively pseudo-coherent complex

Let `f : X ⟶ Y` be a pseudo-coherent morphism of schemes, let `g : Y ⟶ S` be locally of finite
type and let `E` be an object of `D(𝒪_Y)` which is `m`-pseudo-coherent relative to `S`. Then the
derived pullback `Lf^*E` is `m`-pseudo-coherent relative to `S`.

## Implementation notes

The proof is affine-local and runs, on a chain `U ⟶ V ⟶ W` of affine charts, over the
factorization of `U ⟶ V` through a closed immersion into an affine space `𝔸ⁿ_V`, which is the base
change of `𝔸ⁿ_W` along `V ⟶ W`. Stacks 09UR carries the hypothesis on `E` to that base change,
Stacks 09UT crosses the flat projection `𝔸ⁿ_V ⟶ V`, and Stacks 09UU replaces the conclusion on
`U` by one on `𝔸ⁿ_V` for the derived pushforward along the closed immersion `i`. What is left is
the one step of the source that is not formal: the projection formula identifies `Ri_*Li^*G` with
`Ri_*𝒪_U ⊗^𝐋 G`, the sheaf `Ri_*𝒪_U` is the sheafification of the pseudo-coherent
`Γ(Z, ⊤)`-module `Γ(U, ⊤)`, and the dévissage of
`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_map_of_modulePseudoCoherent` over a
bounded-above finite free resolution of that module reduces the claim to `𝒪_Z ⊗^𝐋 G = G`.

The boundedness input of the dévissage is unconditional: the derived tensor product of a scheme
adds cohomological bounds with no flatness hypothesis
(`AlgebraicGeometry.Scheme.Modules.isLE_derivedTensorProduct`), so the auxiliary property that
the dévissage carries on the terms of the resolution may be taken to be trivial.

**The flat case of Stacks 0E23, proved here.** The one step of the source that is not internal
to relative pseudo-coherence is the base change of Stacks 09UR, and the only thing Stacks 09UR
needs beyond its own covers is Stacks 0E23 at the chart square. Every square at which that
happens in this proof has its horizontal morphism FLAT: it is
`AlgebraicGeometry.AffineSpace.map` of a restriction of the flat projection `𝔸ᵈ_W ⟶ W`. For a
flat square the Tor independence of 0E23 is automatic and the derived statement collapses onto an
underived one, because all four functors are then derived functors of exact functors — `Ri_*`
and `Ri'_*` by Stacks 08KS, `Lf^*` and `Lg^*` by Stacks 02N4. The section "Flat base change
along a closed immersion" below carries this out in four steps:

* `AlgebraicGeometry.kernelAnnihilatesPullbackPushforward_of_isPullback`: the kernel of the
  comorphism of the base-changed immersion `i'` annihilates `f^*(i_*M)` section by section —
  geometrically, the base-changed closed subscheme is cut out by the pulled-back ideal. A section
  is zero iff all its germs are; `DCAG.ModuleSkyscraper.pullbackStalkIso` presents the stalk of
  `f^*(i_*M)` at `x'` as `𝒪_{X',x'} ⊗_{𝒪_{X,f x'}} (i_*M)_{f x'}`; off the image of `i'` the
  second factor vanishes because `Set.range i' = f⁻¹(Set.range i)`; on the image, at `x' = i' w`,
  the germ lies in `ker(𝒪_{X',i'w} ⟶ 𝒪_{Z',w})`, which
  `DCAG.Flatness.ker_stalkMap_of_isPullback` identifies with the ideal generated by the image
  of `ker(𝒪_{X,i(gw)} ⟶ 𝒪_{Z,gw})`, and a generator `φ c` moves across a decomposable element as
  `φ c • (s ⊗ₜ p) = s ⊗ₜ (c • p)`, with `c • p = 0` by
  `AlgebraicGeometry.smul_stalk_pushforward_eq_zero` — the kernel of a germ map of a closed
  immersion kills the stalk of a pushforward, by
  `DCAG.Flatness.ker_stalkMap_eq_map_germ` and Stacks 08KS.
* `AlgebraicGeometry.baseChangeIsoOfKernelAnnihilates`: the underived isomorphism
  `i_* ⋙ f^* ≅ g^* ⋙ i'_*`, from that annihilation through the unit and counit of Stacks 08KS.
* `AlgebraicGeometry.derivedBaseChangeIsoOfIso`: the derived isomorphism
  `Ri_* ⋙ Lf^* ≅ Lg^* ⋙ Ri'_*` obtained from it, since `Functor.mapDerivedCategory` is a functor
  of the exact functor.
* `AlgebraicGeometry.nonempty_derivedPullbackPushforwardIso`: the conclusion in the shape
  Stacks 09UR consumes. The conclusion is an isomorphism rather than invertibility of the
  canonical base change map of Stacks 08HY, because
  `AlgebraicGeometry.isPseudoCoherentFromAfterPushforward_baseChange_of_iso` uses that map only
  through `CategoryTheory.asIso`.

`AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback_of_flat` is then Stacks 09UR
with its Tor independence hypothesis replaced by flatness of the base change morphism, and
Stacks 09US below needs no hypothesis beyond those of the source.

Only the flat case of Stacks 0E23 is treated: the hypothesis of Stacks 0E23 is Tor independence
of `Z` and `X'` over `X`, not flatness of `f`.

**Boundedness above is reflected, not constructed.** Relative pseudo-coherence bounds the
cohomology of an object only after pushforward along a closed immersion into an affine space,
where `AlgebraicGeometry.exists_isLE_of_isPseudoCoherentFrom` applies; the bound comes back
because that pushforward is faithful and exact.

The derived categories are the ones provided by `CategoryTheory.HasDerivedCategory.standard`,
which is made a local instance; there is no global instance, so a user of these results makes the
same declaration.

## References

* [The Stacks Project, Lemma 37.59.16 (09US)](https://stacks.math.columbia.edu/tag/09US)
* [The Stacks Project, Lemma 37.59.15 (09UR)](https://stacks.math.columbia.edu/tag/09UR)
* [The Stacks Project, Lemma 37.59.11 (09UT)](https://stacks.math.columbia.edu/tag/09UT)
* [The Stacks Project, Lemma 37.59.12 (09UU)](https://stacks.math.columbia.edu/tag/09UU)
* [The Stacks Project, Lemma 36.22.9 (0E23)](https://stacks.math.columbia.edu/tag/0E23)
* [The Stacks Project, Lemma 20.47.6 (0B55)](https://stacks.math.columbia.edu/tag/0B55)
* [The Stacks Project, Lemma 26.4.1 (01QO)](https://stacks.math.columbia.edu/tag/01QO)
* [The Stacks Project, Lemma 29.2.1 (08KS)](https://stacks.math.columbia.edu/tag/08KS)
* [The Stacks Project, Lemma 26.21.1 (02N4)](https://stacks.math.columbia.edu/tag/02N4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.AffineTilde (tildeOf)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPullback)
open DCAG.DerivedTensor.RingedSite (canonicalDerivedTensorProduct)

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Flat base change along a closed immersion -/

section FlatBaseChange

open RingedSpaceModuleAdjunction
open DCAG.Cohomology.PerfectComplexTriangles
  (mapDerivedCategoryCompIso mapDerivedCategoryIsoOfNatIso)

/-- Degreewise pullback along a flat morphism of schemes is left exact: flatness of a morphism of
schemes is flatness of its germ maps, which is the hypothesis of Stacks 02N4. -/
public alias preservesFiniteLimits_pullback_of_flat :=
  preservesFiniteLimits_modulesPullback_of_flat

end FlatBaseChange

end AlgebraicGeometry

end
