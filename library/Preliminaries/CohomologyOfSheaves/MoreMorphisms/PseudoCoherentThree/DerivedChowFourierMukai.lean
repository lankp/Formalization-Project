/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentThree/DerivedChowFourierMukai.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.Topology.Noetherian.Retrocompact
public import SchemeTheory.MorphismsOfSchemes.HProjectiveProper.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentModule
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity

/-!
# The Fourier–Mukai transform attached to a derived Chow datum

Let `p : T ⟶ X` and `q : T ⟶ P` be two morphisms out of a scheme `T` — in the situation of
Chow's lemma in the derived category, `T = X ×_A ℙⁿ_A` and `p`, `q` are its two projections —
let `iZ : Z ⟶ T` be a closed subscheme with projections `b = iZ ≫ p` and `c = iZ ≫ q`, and let
`U ⊆ X` and `V ⊆ P` be opens such that `b` is an isomorphism over `U`, `c` is a closed immersion
over `V`, and `b ⁻¹ᵁ U = c ⁻¹ᵁ V`.  The morphism

`c ∘ (b|_U)⁻¹ : U ⟶ V`

is then a closed immersion, and it is of finite presentation as soon as `U` and `V` are of finite
presentation over the base.  This file constructs that morphism, proves those two properties, and
proves the comparison of [Stacks, Tag 0CSK]: for `K ∈ D(𝒪_X)` and `E ∈ D(𝒪_T)`,

`Rq_*(Lp^*K ⊗^𝐋 E)|_V ≅ R(c ∘ (b|_U)⁻¹)_*(K|_U)`.

## Main results

* `AlgebraicGeometry.chowDatumMorphism`: the morphism `c ∘ (b|_U)⁻¹ : U ⟶ V`.
* `AlgebraicGeometry.chowDatumGraphIso`: the isomorphism `W ≅ U` induced by `b|_U`, where
  `W = b ⁻¹ᵁ U = c ⁻¹ᵁ V` is read as the part of `Z` lying over the open `q ⁻¹ᵁ V` of `T`; its
  two factorization identities `chowDatumGraphIso_comp_chowDatumMorphism` and
  `chowDatumGraphIso_comp_ι` are the whole geometric input of the comparison.
* `AlgebraicGeometry.DerivedChow.derivedPushforwardRestrictOpenIso`: **[Stacks, Tag 08FE]** for
  the standard derived direct image and the standard derived pullback, at an open of the target
  of a morphism of schemes.  This is the step of the source proof that "forming the total direct
  image commutes with localization".

[Stacks, Tag 0CSK] itself, at the source's hypothesis `K ∈ D_QCoh(𝒪_X)` and with every clause
of its conclusion, is `AlgebraicGeometry.chowDatum_fourierMukai`, in
`DerivedChowFourierMukaiQCoh.lean` of
`StacksFrontier/AlgebraicGeometry/MoreMorphisms/PseudoCoherentThree/`;
the derived comparison there is
`AlgebraicGeometry.chowDatum_derivedPushforward_tensor_restrict_iso_of_isDQCoh`, which supplies
both arguments of the chain below.

## The two steps taken as arguments

`AlgebraicGeometry.chowDatum_derivedPushforward_tensor_restrict_iso` is stated for an arbitrary
`K ∈ D(𝒪_X)`, and two steps of the source proof enter it as arguments; both are proved in the
library at the source's hypotheses, in `DerivedChowFourierMukaiQCoh`.

*The projection formula,* `hproj`.  The source's step 4 is [Stacks, Tag 08EU] at the closed
immersion `i : W ⟶ q ⁻¹ᵁ V`: `M ⊗^𝐋 Ri_*𝒪_W ≅ Ri_*(Li^*M)` with `M` the restriction of `Lp^*K`.
For `K ∈ D_QCoh(𝒪_X)` this is `AlgebraicGeometry.derivedProjectionFormulaUnitRightIso`, built
from `DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh` and the
commutativity and unit constraints of [Stacks, Tag 0FPT].

*Clause (5) of [Stacks, Tag 0CSJ] in its restricted form,* `hE`: `Lj^*E ≅ Ri_*𝒪_W[0]`.  From
clause (5) as [Stacks, Tag 0CSJ] states it this is
`AlgebraicGeometry.DerivedChow.pushforwardUnitRestrictIso`, which composes
[Stacks, Tag 08FE], the identification of direct image along an affine morphism with its derived
direct image, and the unit comparison
`DCAG.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso`.

The chain uses the quasi-coherence of `K` nowhere else, which is why it is stated for an
arbitrary `K`.

## Implementation notes

Everything derived is read in the ringed-space spelling of [Stacks, Tag 079W]:
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward` and `derivedPullback`,
applied to `f.toLRSHom.toShHom`.  For a morphism of schemes this agrees with the scheme-level
functors on the nose — `DCAG.ProjectionFormula.modulePushforward_eq_schemePushforward` and its
pullback companion are `rfl` — and it is the spelling in which the composition isomorphisms of
[Stacks, Tag 0D5S] and [Stacks, Tag 0D5T], the monoidality of [Stacks, Tag 079U] and
[Stacks, Tag 08FE] are all stated.  `HasDerivedCategory.standard` is seated at a raised priority
for the same reason as in `DerivedChowLemma`: the import closure carries the locally small model
as a global instance, and the coherences of [Stacks, Tag 0D5S] are baked at the standard one.

The two morphism-equality transports are paid by dependent pattern matching
(`AlgebraicGeometry.DerivedChow.derivedPullbackFactorIso` and
`AlgebraicGeometry.DerivedChow.derivedPushforwardFactorIso`) rather than by `eqToIso`, so that
no `eqToHom` survives in the composite isomorphism.

## References

* [Stacks Project, Tag 0CSK](https://stacks.math.columbia.edu/tag/0CSK)
* [Stacks Project, Tag 0CSJ](https://stacks.math.columbia.edu/tag/0CSJ)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 02FV](https://stacks.math.columbia.edu/tag/02FV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

namespace DerivedChow

/-- The morphism of ringed spaces underlying a morphism of schemes. -/
abbrev ofScheme {X Y : Scheme.{u}} (f : X ⟶ Y) : X.toRingedSpace ⟶ Y.toRingedSpace :=
  f.toLRSHom.toShHom

/-- The inclusion of an open subscheme, as a morphism of ringed spaces, is an open immersion of
ringed spaces. -/
instance {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    SheafedSpace.IsOpenImmersion (ofScheme f) :=
  inferInstanceAs (SheafedSpace.IsOpenImmersion f.toLRSHom.toShHom)

/-! ### [Stacks, Tag 08FE] for the standard derived functors

The library's [Stacks, Tag 08FE] is stated for arbitrary choices of right derived functors of
direct image and of pullback.  Along an open immersion the degreewise pullback is exact, so the
*left* derived pullback of [Stacks, Tag 079W] is also a right derived functor of it, and the
statement specializes to the standard four functors. -/

end DerivedChow

end AlgebraicGeometry

end
