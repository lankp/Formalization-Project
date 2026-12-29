/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionCoherentEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentIrreducibleIdealInjection
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePushforwardFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent modules on a closed subspace of a locally Noetherian algebraic space

Let `i : Z ⟶ X` be a closed immersion of locally Noetherian algebraic spaces over a scheme `S`
contained in a big fppf site `B`, and let `ℐ = ker(i♯) ⊆ 𝒪_X` be the quasi-coherent sheaf of
ideals cutting out `Z`.  **Stacks 08AM** asserts that direct image along `i` induces an
equivalence between the category of coherent `𝒪_Z`-modules and the category of coherent
`𝒪_X`-modules annihilated by `ℐ`.  This file proves it.

The source's direction is the one realized here: `i_*` goes *from* the coherent `𝒪_Z`-modules
*to* the coherent `𝒪_X`-modules annihilated by `ℐ`, and the equivalence
`AlgebraicGeometry.Space.pushforwardCoherentEquivalence` has
`AlgebraicGeometry.Space.pushforwardCoherent` for its functor — which composed with the
inclusion of the full subcategory *is* `AlgebraicGeometry.Space.modulePushforward`, by
`AlgebraicGeometry.Space.pushforwardCoherentCompIso`, so the equivalence is `i_*` and not an
abstract replacement for it.

## Main results

* `AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isClosedImmersion`: the direct image
  of a coherent module along a closed immersion into a locally Noetherian algebraic space is
  coherent.  This is what makes the target of the functor the *coherent* annihilated modules.
* `AlgebraicGeometry.Space.exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal`:
  a coherent `𝒪_X`-module annihilated by `ℐ` is the direct image of a coherent `𝒪_Z`-module.

## The proof

**Direct image preserves coherence.**  A closed immersion is finite (Stacks 081Y), hence
representable, so Stacks 060Z
(`AlgebraicGeometry.Space.isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite`)
applies to the quasi-coherent module `𝒢`: it is of finite type exactly when its base-change
direct image is, and that functor is `AlgebraicGeometry.Space.modulePushforward` by
`AlgebraicGeometry.Space.modulePushforwardChartIso`.  So `i_*𝒢` is of finite type; it is
quasi-coherent by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion`, the
closed-immersion case of Stacks 03M9; and on a locally Noetherian algebraic space quasi-coherent
plus finite type is coherent, which is Stacks 07UB, conditions (1) and (2).

This route does **not** pass through an étale scheme chart, so it owes no chart case of
Stacks 03DW — the input that
`AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isFinite_of_chartCase` carries as a
hypothesis for a general finite morphism.  Stacks 060Z replaces it: there the chart comparison is
performed on the *sections* over affine charts, where quasi-coherence supplies the base change
property of Descent, Proposition 03DX (2) directly.  The implementation notes of
`MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionModulePushforward.lean` record the chart
case as the obstruction to the coherent target; it is not one.

**Essential surjectivity.**  Let `ℱ` be a coherent `𝒪_X`-module annihilated by `ℐ`.  The
essential-image clause of Stacks 08KS for algebraic spaces,
`AlgebraicGeometry.Space.essImage_modulePushforward_of_annihilatedByKerIdeal`, puts `ℱ` in the
essential image of `i_*` on *all* modules, and in the unit form
`AlgebraicGeometry.Space.essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit`
that says the unit `ℱ ⟶ i_*i^*ℱ` of the adjunction of Stacks 03LU is an isomorphism.  So the
module on `Z` may be taken to be `i^*ℱ` itself, and `i^*ℱ` is coherent because `Z` is locally
Noetherian, by `AlgebraicGeometry.Space.isCoherent_modulePullback`.  Nothing further about the
inverse image is needed: the source instead writes `ℱ = i_*𝒢` for a quasi-coherent `𝒢` by
Stacks 04CJ and then checks coherence of `𝒢` étale-locally, which for this particular `𝒢` is
the coherence of a pullback.

## Implementation notes

The hypotheses `hX` and `hZ` are local Noetherianity of `X` and of `Z`, in the étale-local form
of Stacks 03E6.  Both are hypotheses of the source.  `hZ` is not derived from `hX`, although it
could be — a closed immersion is locally of finite type, so
`AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType`
would supply it — because the source states both and the derivation would add a dependency
without strengthening anything.

**Relation to the weaker statements already carried.**
`MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionModulePushforward.lean` carries
`@[stacks 08AM]` on two declarations whose target is the *larger* category of all `𝒪_X`-modules
annihilated by `ℐ`, with essential surjectivity not proved:
`AlgebraicGeometry.Space.coherentModulePushforward` and
`AlgebraicGeometry.Space.fullyFaithfulCoherentModulePushforward`.  Those statements are true and
are left as they stand; the full tag is stated here, by
`AlgebraicGeometry.Space.pushforwardCoherentEquivalence`, which is the only declaration in the
tree stating 08AM whole.

Full faithfulness is not reproved: the functor below composed with the inclusion of the full
subcategory is `AlgebraicGeometry.Space.modulePushforward` on the nose, which is fully faithful
by `AlgebraicGeometry.Space.fullyFaithfulModulePushforward` — Stacks 04CJ, part (2), the
`67.14.1` of the source's proof — and a full subcategory inclusion is fully faithful.

The scheme-level analogue, Stacks 087T, is formalized as
`DCAG.ClosedImmersion.pushforwardCohEquivalence`, and the assembly of the equivalence here
follows it.  It is *not* transported along the étale charts: coherence is not known to transfer
across `AlgebraicGeometry.Space.representedAssociatedModule`, so the case of schemes is not used
at all.

## References

* [Stacks Project, Lemma 69.12.8 (Tag 08AM)](https://stacks.math.columbia.edu/tag/08AM)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 081Y](https://stacks.math.columbia.edu/tag/081Y)
* [Stacks Project, Tag 060Z](https://stacks.math.columbia.edu/tag/060Z)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 087T](https://stacks.math.columbia.edu/tag/087T)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-! ### Direct image preserves coherence -/

/-- **The direct image of a coherent module along a closed immersion is coherent.**  Let
`i : Z ⟶ X` be a closed immersion of algebraic spaces over `S` with `X` locally Noetherian and
let `𝒢` be a coherent `𝒪_Z`-module.  Then `i_*𝒢` is a coherent `𝒪_X`-module.

A closed immersion is finite by Stacks 081Y, so Stacks 060Z makes `i_*𝒢` of finite type — the
base-change direct image of that tag being `AlgebraicGeometry.Space.modulePushforward` by
`AlgebraicGeometry.Space.modulePushforwardChartIso` — and it is quasi-coherent by the
closed-immersion case of Stacks 03M9.  Quasi-coherent plus finite type is coherent on a locally
Noetherian algebraic space, by Stacks 07UB, conditions (1) and (2).

This is the case of a closed immersion of the coherence assertion of Stacks 07UH, which is
stated there for an arbitrary finite morphism and carries a chart case as a hypothesis; no
`@[stacks 07UH]` attribute is claimed. -/
theorem isCoherent_modulePushforward_of_isClosedImmersion
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (G : Modules.{u, u} B S hS Z.1 Z.2) (hG : IsCoherent B S hS Z.1 Z.2 G) :
    IsCoherent B S hS X.1 X.2 ((modulePushforward B S hS i).obj G) := by
  have hfin : IsFinite B S hS i.hom := isFinite_of_isClosedImmersion B S hS i.hom hi
  have hrep := relativelyRepresentable_hom_of_isFinite B S hS i hfin
  have _ : SheafOfModules.IsCoherentOnSite G := hG.toIsCoherentOnSite
  have hbc : ((smallBaseChangeModulePushforward.{u, u} B S hS i hrep).obj G).IsFiniteType :=
    (isFiniteType_iff_smallBaseChangePushforward_of_isQuasicoherentOnSite B S hS i hfin G
      hG.toIsQuasicoherentOnSite).1 inferInstance
  have hft : ((modulePushforward B S hS i).obj G).IsFiniteType :=
    DCAG.SheafOfModules.Intrinsic.isFiniteType_of_iso
      ((modulePushforwardChartIso B S hS i hrep).app G).symm hbc
  have _ : Fact (HasEtaleLocalProperty B S hS X.1
    (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨hX⟩
  refine (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2
    ((modulePushforward B S hS i).obj G)).2 ⟨?_, ?_⟩
  · exact isQuasicoherentOnSite_modulePushforward_of_isClosedImmersion B S hS i hi G
      hG.toIsQuasicoherentOnSite
  · exact DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteType _ hft

/-! ### Essential surjectivity -/

/-- **A coherent `𝒪_X`-module annihilated by the ideal cutting out `Z` is the direct image of a
coherent `𝒪_Z`-module.**

The module on `Z` is `i^*ℱ`.  That `i_*i^*ℱ ≅ ℱ` is the essential-image clause of Stacks 08KS
for algebraic spaces read through the unit of the adjunction of Stacks 03LU, and `i^*ℱ` is
coherent because `Z` is locally Noetherian. -/
theorem exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal
    (hZ : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (hann : AnnihilatedByKerIdeal B S hS i F) :
    ∃ G : Modules.{u, u} B S hS Z.1 Z.2, IsCoherent B S hS Z.1 Z.2 G ∧
      Nonempty ((modulePushforward B S hS i).obj G ≅ F) := by
  have _ : Fact (HasEtaleLocalProperty B S hS Z.1
    (fun V : Scheme.{u} => IsLocallyNoetherian V)) := ⟨hZ⟩
  have _ : IsIso ((modulePullbackAdjunction B S hS i).unit.app F) :=
    (essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit B S hS i hi F).1
      (essImage_modulePushforward_of_annihilatedByKerIdeal B S hS i hi F hann)
  exact ⟨(modulePullback B S hS i).obj F, isCoherent_modulePullback B S hS i F hF,
    ⟨(asIso ((modulePullbackAdjunction B S hS i).unit.app F)).symm⟩⟩

end AlgebraicGeometry.Space

end
