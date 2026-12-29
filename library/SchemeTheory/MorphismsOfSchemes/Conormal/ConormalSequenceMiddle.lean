/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/ConormalSequenceMiddle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import SchemeTheory.MorphismsOfSchemes.Conormal.IdealLift
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOfModules.Exactness

/-!
# Affine charts of a chain of immersions

Let `Z --i--→ Y --j--→ X` be immersions of schemes. This file collects the local material
needed to read the conormal sheaves of `i`, of `j` and of `i ≫ j` simultaneously: a notion of
*chart* for the chain, the fact that the charts of a chain cover, the affine formula of
[Stacks Project, Tag 01R4] for the left-hand map of the conormal sequence over a chart, and the
commutative-algebra exactness statement that the conormal sequence is an instance of.

## Implementation notes

`DCAG.Immersion.iso_inv_hom_apply` and `DCAG.Immersion.iso_hom_inv_apply` record the round
trips of an isomorphism of modules on elements; injectivity of the inverse is
`DCAG.ConormalSequenceTwoImmersions.injective_iso_inv`. They are stated separately because the
isomorphisms they are used at —
the affine identifications of [Stacks Project, Tag 01R3] part (2) — have very large types, and
the round trip has to be proved once, generically, rather than unfolded at each use.

The three ideals of a chart are not parameters: they are the kernels of the maps on sections of
the three immersions over the chart, which is what makes them comparable to one another. The
affine models are parameters, because [Stacks Project, Tag 01R3] part (2) takes one.

Exactness of a complex of sheaves of modules is detected on stalks
(`AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact`), and a germ at a point
of `Z` is represented over the preimage of a chart because the charts refine any open of `X`
and every open of `Z` is the preimage of one.

## References

* [Stacks Project, Tag 062S](https://stacks.math.columbia.edu/tag/062S)
* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction 
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.ClosedImmersion DCAG.ClosedImmersion.AffineConormal
open DCAG.ClosedImmersion.IdealSheafAffine

universe u

/-! ### The adjunction along an identity -/

namespace DCAG.Immersion

variable {Z Y X : Scheme.{u}}

/-! ### Affine models over an open inside the coborder -/

/-- **An affine open inside the coborder of the range of an immersion carries an affine model.**
The scheme-theoretic intersection of the source with the open is the spectrum of a quotient of
the ring of functions on the open, compatibly with `AlgebraicGeometry.IsAffineOpen.isoSpec`,
because over such an open the immersion restricts to a closed immersion. -/
theorem exists_affineModel_of_le_coborderRange (f : Z ⟶ X) [IsImmersion f] (U : X.Opens)
    (hU : IsAffineOpen U) (hUc : U ≤ f.coborderRange) :
    ∃ (I : Ideal Γ(X, U)) (e : pullback f U.ι ≅ Spec (quotRing I)),
      pullback.snd f U.ι ≫ hU.isoSpec.hom = e.hom ≫ quotImmersion Γ(X, U) I :=
  DCAG.Conormal.exists_affineModel_of_resLE f U hU
    (isClosedImmersion_resLE_of_le_coborderRange f U hUc)

end DCAG.Immersion

end
