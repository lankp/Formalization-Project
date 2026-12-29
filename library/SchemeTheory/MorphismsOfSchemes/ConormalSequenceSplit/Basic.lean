/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalSequenceSplit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
import Preliminaries.Tags.StacksAttribute

/-!
# A left inverse splits the second arrow of the conormal sequence

For an immersion `i : Z ⟶ X` of schemes over `S`, [Stacks, Tag 0474] asserts that the canonical
sequence `0 ⟶ 𝒞_{Z/X} ⟶ i^*Ω_{X/S} ⟶ Ω_{Z/S} ⟶ 0` of [Stacks, Tag 01UZ] is *(locally) split
exact* when `i` *(locally) has a left inverse*, and that for a section `s : S ⟶ X` of `X ⟶ S` the
first arrow `𝒞_{S/X} ⟶ s^*Ω_{X/S}` is an isomorphism.

This file proves the splitting of the *second* arrow, which is the step the source's proof
performs with `i^*c_g`: if `g : X ⟶ Z` is a left inverse of `i` over `S`, then
`i^*Ω_{X/S} ⟶ Ω_{Z/S}` is a split epimorphism, globally if `g` is global and over an open
neighbourhood of every point of `Z` if `g` is only local.

## Main results

All names are in the namespace `DCAG.ConormalSequenceSplit`.

## Route

Everything rests on the functoriality of [Stacks, Tag 01UV] in the *source* morphism, which is
`AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap.comp`, together with its two companions
`AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap.congr_left` and
`AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_id`, and on the uniqueness
`AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap.unique` of the canonical map.

Write `q : Z ⟶ S` for the structure morphism of `Z`, `b : i^*Ω_{X/S} ⟶ Ω_{Z/S}` for the canonical
map of `i` and `c : g^*Ω_{Z/S} ⟶ Ω_{X/S}` for the canonical map of a left inverse `g` — the
source's `c_g`. Composition of canonical maps in the source direction identifies
`i^*c ∘ b` with the canonical map of `i ≫ g`; transporting along `i ≫ g = 𝟙 Z` and using that
the canonical map of an identity is the comparison isomorphism `(𝟙 Z)^*Ω_{Z/S} ≅ Ω_{Z/S}`, the
composite `Ω_{Z/S} ≅ (𝟙 Z)^*Ω_{Z/S} ≅ i^*g^*Ω_{Z/S} ⟶ i^*Ω_{X/S}` is a right inverse of `b`.
That is the source's "`i^*c_g` gives a right inverse", and no affine chart is used.

For the local statement the same argument is run for the restricted morphism `j : V ⟶ U`, and the
canonical map of `V ↪ Z ↪ X` is computed twice by the same composition law: once through `U` and
once through `Z`. The two factors that are not `b` are isomorphisms — the pullback comparison
isomorphisms and, by
`AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_id_base`, the canonical maps of the
open immersions `U.ι` and `V.ι` — so splitness transfers between `b` restricted to `V` and the
canonical map of `j`.

## What is not done here

[Stacks, Tag 0474] speaks of the full sequence, and this file only touches its second arrow.
The rest of the tag is in
`StacksFrontier.AlgebraicGeometry.ConormalSequenceSplit.ShortExact`, which is where the
three-term sequence `DCAG.ConormalSequenceRight.conormalShortComplex` of [Stacks, Tag 01UZ] —
whose first arrow is `DCAG.ConormalSequenceRight.conormalDifferential` — is shown to be split
short exact under a *global* left inverse, and where the source's final assertion about
`𝒞_{S/X} ⟶ s^*Ω_{X/S}` for a section is proved.

* **Split exactness of the three-term sequence is not stated here**, only splitness of its
  second arrow; see the file above. The first arrow `𝒞_{Z/X} ⟶ i^*Ω_{X/S}` is
  `DCAG.ConormalSequenceRight.conormalDifferential`.
* **The local clause is split between the two files.** What is below is the local splitting of
  the second arrow; short exactness under the same local hypothesis is
  `DCAG.ConormalSequenceSplit.conormalShortComplex_shortExact_of_localRetraction`, and the
  `CategoryTheory.ShortComplex.Splitting` of the sequence *restricted* to such a neighbourhood
  that the two combine into is
  `DCAG.ConormalSequenceSplit.forall_exists_nonempty_splitting_restrict_of_localRetraction`.
  The exactness of restriction along an open immersion that this uses is
  `AlgebraicGeometry.Scheme.Modules.shortExact_map_restrictFunctor`.
* **The affine route is not used.** The source deduces local split exactness from
  [Stacks, Tag 02HP] in the affine case; the splitting of the second arrow here comes from the
  left inverse in every case, so nothing in this file is proved under a hypothesis weaker than
  the existence of a local left inverse. (The *injectivity* half, in the file above, does go
  through [Stacks, Tag 02HP], at the local rings rather than on an affine chart.)

## References

* [Stacks Project, Tag 0474](https://stacks.math.columbia.edu/tag/0474)
* [Stacks Project, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ)
* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ConormalSequenceSplit

open AlgebraicGeometry.Scheme.Hom

variable {Z X S : Scheme.{u}}

/-- A section of a morphism of schemes is an immersion: [Stacks, Tag 01KT], in the form in which
`DCAG.ConormalSequenceSplit.isSplitEpi_relativeDifferentialsMap_of_section` instantiates
`DCAG.ConormalSequenceSplit.isSplitEpi_differentialsMapOver_of_retraction`. -/
@[ega "IV 16.2.3" "partial"]
theorem isImmersion_of_section (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) : IsImmersion s := by
  have : IsImmersion (s ≫ p) := by
    rw [hs]
    infer_instance
  exact IsImmersion.of_comp s p

end DCAG.ConormalSequenceSplit

end
