/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Pullback
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality

/-!
# Derived reflexivity and étale pullback

A complex `E` is derived `A`-reflexive if `Ls^*E` is derived `Ls^*A`-reflexive for an étale
surjective morphism `s`.  The other conditions equivalent to derived reflexivity ([GL26, Lemma 8.3])
are in `library/TopicsForDerivedCategoriesInGeometry/Reflexivity/EtaleLocalCriterion.lean`
(`Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull`).

## Main results

* `IsBoundedPseudoCoherent.pull`: flat pullback preserves bounded pseudo-coherent complexes.
* `isDerivedReflexive_of_pull`: derived reflexivity descends along an étale surjective morphism.

## Implementation notes

`R𝓗om` commutes with étale pullback (`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`), so
the canonical morphism of `E` pulls back to that of `Ls^*E`; and `Ls^*` reflects isomorphisms of
`D_qc`.

## References

* [GL26] Lemmas 2.14 and 8.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08JB.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Space

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Flat pullback and bounded pseudo-coherence -/

section Pull

/-- Flat pullback preserves bounded pseudo-coherence (Stacks 08H4 for pseudo-coherence). -/
theorem IsBoundedPseudoCoherent.pull {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) {E : D B S hS X} (h : IsBoundedPseudoCoherent E) :
    IsBoundedPseudoCoherent ((pull f).obj E) :=
  isBoundedPseudoCoherent_iff.2 ⟨isBounded_pull_of_isFlat f hf h.isBounded,
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E
      h.isPseudoCoherent⟩

/-- **Lemma 8.3, (4) ⇒ (1)**: for an étale surjective `s : Y ⟶ X`, `E ∈ D_qc(X)`,
`A ∈ D^+_qc(X)`, and `E`, `R𝓗om(E, A)` bounded pseudo-coherent, if `Ls^*E` is derived
`Ls^*A`-reflexive then `E` is derived `A`-reflexive (Lemma 2.14). -/
theorem isDerivedReflexive_of_pull {X Y : AlgebraicSpaces B S hS} (s : Y ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) {E A : D B S hS X}
    (hE : Dqc X E) (hA : DplusQc X A) (hEb : IsBoundedPseudoCoherent E)
    (hDb : IsBoundedPseudoCoherent (sheafHomObj E A))
    (h : IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)) : IsDerivedReflexive E A := by
  have := h.isIso_reflexMap
  have hpull := (isIso_pull_map_reflexMap_iff s hs E A).2 inferInstance
  have hDD : Dqc X (sheafHomObj (sheafHomObj E A) A) :=
    sheafHomObj_mem_Dqc_of_isPseudoCoherent hDb.isPseudoCoherent hA
  exact ⟨AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective s
      (isFlat_of_isEtale B S hS hs)
    hsurj (reflexMap E A) hE hDD hpull, hEb, hDb⟩

end Pull

end DCAG.Reflexivity
