/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Conservative.Flat
public import FourierMukai.BaseChange.PullPush
public import FourierMukai.Reflexivity.Pullback
public import FourierMukai.RelativelyPerfect.Locality
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso

/-!
# Derived reflexivity and étale pullback

For GL26 **Lemma 8.3** (`lem:derived_reflexive_by_covers`), which is
`Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull`
(`FourierMukai/Reflexivity/EtaleLocalCriterion.lean`).

## Main results

* `IsBoundedPseudoCoherent.pull`: flat pullback preserves bounded pseudo-coherent complexes.
* `isDerivedReflexive_of_pull`: derived reflexivity descends along an étale surjective morphism
  ((4) ⇒ (1) of Lemma 8.3).

## Implementation notes

### Proof

By Stacks 08JB via 04LX
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`) and the
compatibility of the canonical morphism with pullback (`pull_map_reflexMap_comp`), `Ls^*δ_E` is
invertible iff `δ_{Ls^*E}` is (`isIso_pull_map_reflexMap_iff`).  `Ls^*` preserves pseudo-coherence
(Stacks 08H4) and, `s` being flat, boundedness.  For `s` surjective, `δ_E` is invertible by **Lemma
2.14** (`AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`): its source `E` and its
target `R𝓗om(R𝓗om(E, A), A)` lie in `D_qc(X)`, the latter by Stacks 0A8A.

The proofs use Lemma 2.14 and AxiomMath's
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`,
`AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback` and
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`.

## References

* [GL26] Lemmas 2.14 and 8.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08H4, 08JB, 0A8A.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Space hiding yonedaSpace

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Flat pullback and bounded pseudo-coherence -/

section Pull

/-- Flat pullback preserves boundedness of cohomology (`Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`). -/
theorem isBounded_pull_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    {E : D B S hS X} (h : DerivedCategoryB.IsBounded E) :
    DerivedCategoryB.IsBounded ((pull f).obj E) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have := AlgebraicSpace.additive_modulePullback f
  exact ⟨⟨a, fun i hi ↦ ((modulePullback B S hS f).map_isZero (ha i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩,
    ⟨b, fun i hi ↦ ((modulePullback B S hS f).map_isZero (hb i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩⟩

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

end FourierMukai.Reflexivity
