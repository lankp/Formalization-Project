/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Preliminaries.Tags.StacksAttribute

/-!
# The sheaf of differentials of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`.  Stacks 03G8 attaches to
`f` a morphism of the small étale ringed topoi, `AlgebraicGeometry.Space.smallEtaleRingedToposHom`,
whose structure map in inverse-image form is a homomorphism `f♯ : f⁻¹𝒪_Y ⟶ 𝒪_X` of sheaves of
commutative rings on the small étale site of `X`.  The *sheaf of differentials* `Ω_{X/Y}` of
Stacks 04CT is the module of differentials of that homomorphism in the sense of Stacks 04BN,
together with its universal `Y`-derivation `d_{X/Y} : 𝒪_X ⟶ Ω_{X/Y}`; a `Y`-derivation is by
definition an `f♯`-derivation.

The module of differentials is constructed, not chosen: it is the associated sheaf of modules of
the presheaf whose sections on an étale chart `U` are the Kähler differentials of `𝒪_X(U)` over
`(f⁻¹𝒪_Y)(U)`, and `universalDerivation_isUniversal` proves that it corepresents the functor of
`Y`-derivations, which is the property Stacks 04BN names it by.

## Main definitions

* `AlgebraicGeometry.Space.inverseImageStructureSheaf` is `f⁻¹𝒪_Y`, the inverse image of the
  structure sheaf of the target, as a sheaf of commutative rings on the small étale site of `X`.
* `AlgebraicGeometry.Space.structureSharpInverseImage` is the inverse-image form
  `f♯ : f⁻¹𝒪_Y ⟶ 𝒪_X` of the structure map of `f`.
* `AlgebraicGeometry.Space.sheafOfDifferentials` is the sheaf of differentials `Ω_{X/Y}`, and
  `AlgebraicGeometry.Space.universalDerivation` is its universal `Y`-derivation `d_{X/Y}`.
* `AlgebraicGeometry.Space.universalDerivationHom` is `d_{X/Y}` as a morphism of the underlying
  sheaves of sets, and `AlgebraicGeometry.Space.pushforwardUniversalDerivationHom` is the
  composite `𝒪_X ⟶ f_*𝒪_{X'} ⟶ f_*Ω_{X'/Y'}` of Stacks 04CX for a commutative square.

## Implementation notes

The small étale site of an algebraic space has its objects one universe above its morphisms and
its structure rings, `RingedSite.{u + 1, u, u}`.  The module of differentials of a homomorphism
of sheaves of commutative rings on a *small* site is
`DCAG.Sheaves.Differentials.moduleOfDifferentials`, and it does not apply here: that site is
`C : Type u` with `Category.{u} C`.  The construction below is the same formula — sheafify the
presheaf of sectionwise Kähler differentials — assembled from Mathlib's
`PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'` and
`PresheafOfModules.sheafification`, both of which are universe-polymorphic.  For the same reason
the universal property is proved from Mathlib's
`PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'` through the sheafification
bijection
rather than read off the small-site statement.

The instance `smallEtaleRingedSite_hasWeakSheafify` restates one of the two sheafification
hypotheses of the small étale site for the projections of
`AlgebraicGeometry.Space.smallEtaleRingedSite`, which instance search does not unfold; this is
the pattern their `∀`-quantified slice versions in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/RingedSite.lean` already follow.
The other hypothesis,
`AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective`, is restated the same way
in `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesAbelian.lean`, which this
module re-exports.

## References

* [Stacks Project, Tag 04CT](https://stacks.math.columbia.edu/tag/04CT)
* [Stacks Project, Tag 04BQ](https://stacks.math.columbia.edu/tag/04BQ), the sheaf of
  differentials of a morphism of ringed topoi.
* [Stacks Project, Tag 04BN](https://stacks.math.columbia.edu/tag/04BN) and
  [Tag 04BL](https://stacks.math.columbia.edu/tag/04BL), the module of differentials of a
  homomorphism of sheaves of rings and its universal property.
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the morphism of small
  étale ringed topoi of a morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory

universe u v₁ u₁ w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves of abelian groups on the small étale site of an algebraic space admit
sheafification, stated for the topology of
`AlgebraicGeometry.Space.smallEtaleRingedSite`, which instance search does not unfold. -/
instance smallEtaleRingedSite_hasWeakSheafify (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    HasWeakSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u} := by
  change HasWeakSheafify (SmallEtale.topology B S hS F) AddCommGrpCat.{u}
  infer_instance

end AlgebraicGeometry.Space

end
