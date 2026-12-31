/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairComparison
import Preliminaries.Tags.StacksAttribute

/-!
# Relative pseudo-coherence is tested on all pairs of affine opens

Let `f : X ⟶ S` be locally of finite type. An object of `D(𝒪_X)` is `m`-pseudo-coherent relative to
`S` if and only if the local condition holds on every pair of affine opens `U ⊆ f⁻¹(V)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_forall_affinePair`

## References

* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09UJ](https://stacks.math.columbia.edu/tag/09UJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Affine space over an open subscheme is an open subscheme of affine space -/

/-- For an open immersion `S ⟶ T`, the morphism `𝔸ⁿ_S ⟶ 𝔸ⁿ_T` is an open immersion. -/
public instance isOpenImmersion_affineSpace_map {n : Type u} {S T : Scheme.{u}} (b : S ⟶ T)
    [IsOpenImmersion b] : IsOpenImmersion (AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) b).flip ‹IsOpenImmersion b›

/-- For an isomorphism `S ⟶ T`, the morphism `𝔸ⁿ_S ⟶ 𝔸ⁿ_T` is an isomorphism. -/
public instance isIso_affineSpace_map {n : Type u} {S T : Scheme.{u}} (b : S ⟶ T) [IsIso b] :
    IsIso (AffineSpace.map n b) :=
  MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) b).flip ‹IsIso b›

attribute [local instance] HasDerivedCategory.standard

/-! ### Relative pseudo-coherence -/

namespace Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Let `f : X ⟶ S` be locally of finite type. An object `E` of `D(𝒪_X)` is `m`-pseudo-coherent
relative to `S` if and only if the local condition holds on every pair of affine opens `U ⊆ f⁻¹(V)`.
-/
@[stacks 09UJ "affine-open characterization"]
public theorem isPseudoCoherentFrom_iff_forall_affinePair [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) : AffinePairComparison f E m :=
  ⟨fun hE ↦ isPseudoCoherentFromOnAffinePair_of_isPseudoCoherentFrom f hE,
    isPseudoCoherentFrom_of_forall_affinePair f E m⟩

end Scheme.Hom

end AlgebraicGeometry

end
