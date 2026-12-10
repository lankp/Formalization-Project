/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.CategoricalPreliminaries.Discharge
import FourierMukai.WeakApproximability.GluingNonVacuity
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration

/-!
# Non-vacuity of the sum-universe notions on AxiomMath's `D(𝒪_X)`

Sources: Lank--Pauwels (LP26), Theorem 1.1 (`thm:glueing_weak_approx`), §2.1.2; GL26 Lemma A.9
(`lem:preferred_eq_class`).

AxiomMath's derived category `D(𝒪_X)` of an algebraic space (`Spaces.D`, at
`HasDerivedCategory.standard`) has morphisms in `Type (u + 1)` and direct sums indexed by
`Type u`.  The notions of `FourierMukai/WeakApproximability/SumUniverse.lean` at `w = u` are the
ones that fit it. This file checks CLAUDE.md verification step 5 for them at `w = u`, `v = u + 1`.

## What is proved

* `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D`: every hypothesis of
  `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ` at `w = u` holds for the trivial
  recollement of the zero subcategory of `D(𝒪_X)`, a category with morphisms in `Type (u + 1)`; no
  input is used.
* `isCompactAb_zero_D`: `0 : D(𝒪_X)` is compact for `Type u`-indexed sums.
* `lemma_A_9_sumUniverse`: for `X` quasi-compact quasi-separated and `T ⊆ |X|` closed with
  quasi-compact complement, `D_{qc,T}(X)` (morphisms in `Type (u + 1)`) has `Type u`-indexed direct
  sums (AxiomMath's, Stacks 08F3) and a single generator `P` that is compact in the sense of
  `SumUniverse.IsCompactAb.{u}`, detects zero objects through its shifts, and classically generates
  the compact objects (`SumUniverse.IsClassicalGeneratorOnCompacts.{u}`).  From
  `Spaces.Supported.dqcZ_compactlyGenerated` through the bridges of
  `FourierMukai/CategoricalPreliminaries/StacksBridges.lean`.
* `lemma_A_9_sumUniverse_affine`: at an affine `X = h_{T₀}` and `T = |X|`, with every
  hypothesis discharged, `D_{qc}(X)` has `Type u`-indexed direct sums and an
  `IsCompactAb.{u}` object (the perfect generator).
* `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_zero`,
  `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero`: every hypothesis of LP26
  Theorem 1.1 holds for the trivial recollement `0 → ZeroSub C → ZeroSub C`, for every
  triangulated `C` (any Hom universe `v`, any coproduct universe `w`).
* `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_affine`: the same for the trivial
  recollement `0 → D(A) → D(A)` of the small-Hom derived category of a commutative ring `A`, with
  `G'` the regular module; an example at `A = ℤ`.

## Assumptions

`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D` and `isCompactAb_zero_D`: none.
`lemma_A_9_sumUniverse` and `lemma_A_9_sumUniverse_affine`: the tagged AxiomMath inputs of
`FourierMukai/AlgebraicSpace/Supported/Inputs.lean` and
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory` already used by
`Spaces.Supported.dqcZ_compactlyGenerated` (08F3, 0AEC, 0AED, 0GFD, the two remarks preceding 0AED,
03JX, `BigFppfSite.contains_terminal`), all AxiomMath theorems discharged in `FourierMukaiFull` or
to be.  No new input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox
open scoped ZeroObject

namespace RelativeFM.Spaces.Stacks

universe w v u

/-! ### The trivial recollements -/

section TrivialRecollement

open RelativeWeakApprox.PaperM2

/-- **LP26 Theorem 1.1** (`thm:glueing_weak_approx`), non-vacuity: for every triangulated `C`, the
trivial recollement `0 → ZeroSub C → ZeroSub C` meets every hypothesis of
`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement`
(`PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_zeroSub`). -/
theorem satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_zero (C : Type u) [Category.{v} C]
    [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] :
    SatisfiesPaperWA (PaperHypothesesW6.NonVacuity.ZeroSub C) ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (⟨0, isZero_zero C⟩ : PaperHypothesesW6.NonVacuity.ZeroSub C) ⟶
        (⟨0, isZero_zero C⟩ : PaperHypothesesW6.NonVacuity.ZeroSub C)⟦n⟧, f = 0 :=
  PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_zeroSub C

/-- **LP26 Theorem 1.1** for a coproduct universe `w`
(`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ`), non-vacuity: for every triangulated
`C`, with **any** Hom universe `v` and any coproduct universe `w`, the trivial recollement
`0 → ZeroSub C → ZeroSub C` meets every hypothesis of
`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ` at `w` (`ZeroSub C` has `w`-small
morphism types, `Type w`-indexed coproducts, and is weakly approximable for `w`).  At `C = D(𝒪_X)`,
`v = u + 1`, `w = u`: `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D`
(`FourierMukai/CategoricalPreliminaries/UniverseNonVacuity.lean`). -/
theorem satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero (C : Type u) [Category.{v}
    C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] :
    SumUniverse.SatisfiesPaperWA.{w} (PaperHypothesesW6.NonVacuity.ZeroSub C) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (⟨0, isZero_zero C⟩ : PaperHypothesesW6.NonVacuity.ZeroSub C) ⟶
          (⟨0, isZero_zero C⟩ : PaperHypothesesW6.NonVacuity.ZeroSub C)⟦n⟧, f = 0 :=
  satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ.{w}
    (PaperHypothesesW6.NonVacuity.trivialRecollement (PaperHypothesesW6.NonVacuity.ZeroSub C))
    (PaperHypothesesW6.NonVacuity.zeroSub_satisfiesPaperWA_univ _)
    (PaperHypothesesW6.NonVacuity.zeroSub_satisfiesPaperWA_univ C) _
    (SumUniverse.isCompactAb_of_isZero (PaperHypothesesW6.NonVacuity.zeroSub_isZero _))
    (fun {E} _ => PaperHypothesesW6.NonVacuity.zeroSub_isZero E)

/-- **LP26 Theorem 1.1** (`thm:glueing_weak_approx`), non-vacuity with a nonzero middle term: for
every commutative ring `A`, the trivial recollement `0 → D(A) → D(A)` of the small-Hom derived
category `D(A-Mod)`, with `G'` the regular module, meets every hypothesis of
`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement`.  This is
`PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_smallAffineD` with its hypothesis, Stacks 09SR
for `D(A)`, discharged by AxiomMath. -/
theorem satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_affine (A : Type u) [CommRing A] :
    SatisfiesPaperWA
        (RelativeFM.SmallAffineD A (RelativeFM.Spaltenstein.affineSpaltensteinInput A)) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData A
            (RelativeFM.Spaltenstein.affineSpaltensteinInput A)).G ⟶
          (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData A
            (RelativeFM.Spaltenstein.affineSpaltensteinInput A)).G⟦n⟧, f = 0 := by
  have : HasCoproducts.{u}
      (RelativeFM.SmallAffineD A (RelativeFM.Spaltenstein.affineSpaltensteinInput A)) :=
    RelativeFM.smallAffineHasCoproductsOfUnivLE A _
  exact PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_smallAffineD A (tag09SR_paperForm _)

/-- Non-vacuity at a concrete ring: `satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_affine`
over `ℤ`. -/
example : SatisfiesPaperWA
      (RelativeFM.SmallAffineD ℤ (RelativeFM.Spaltenstein.affineSpaltensteinInput ℤ)) ↔
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData ℤ
          (RelativeFM.Spaltenstein.affineSpaltensteinInput ℤ)).G ⟶
        (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData ℤ
          (RelativeFM.Spaltenstein.affineSpaltensteinInput ℤ)).G⟦n⟧, f = 0 :=
  satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_affine ℤ

end TrivialRecollement

section D

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **LP26 Theorem 1.1** for a coproduct universe `w`
(`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ`), non-vacuity at `w = u` on
AxiomMath's `D(𝒪_X)`, whose morphisms are in `Type (u + 1)`: the trivial recollement
`0 → ZeroSub D(𝒪_X) → ZeroSub D(𝒪_X)` meets every hypothesis
(`satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero`). -/
theorem satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D (X : AlgebraicSpaces B S
    hS) :
    SumUniverse.SatisfiesPaperWA.{u}
        (PaperHypothesesW6.NonVacuity.ZeroSub (Spaces.D B S hS X)) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (⟨0, isZero_zero _⟩ : PaperHypothesesW6.NonVacuity.ZeroSub (Spaces.D B S hS X)) ⟶
          (⟨0, isZero_zero _⟩ : PaperHypothesesW6.NonVacuity.ZeroSub (Spaces.D B S hS X))⟦n⟧,
          f = 0 :=
  satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero.{u} (Spaces.D B S hS X)

/-- The zero object of AxiomMath's `D(𝒪_X)` is compact for `Type u`-indexed direct sums
(`SumUniverse.IsCompactAb.{u}`), equivalently AxiomMath's `IsCompactObject.{u}`. -/
theorem isCompactAb_zero_D (X : AlgebraicSpaces B S hS) :
    SumUniverse.IsCompactAb.{u} (0 : Spaces.D B S hS X) ∧
      IsCompactObject.{u} (0 : Spaces.D B S hS X) :=
  ⟨SumUniverse.isCompactAb_of_isZero (isZero_zero _),
    (isCompactObject_iff_sumUniverse_isCompactAb _).2
      (SumUniverse.isCompactAb_of_isZero (isZero_zero _))⟩

end D

section Supported

open RelativeFM.Spaces.Supported

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **GL26 Lemma A.9** (`lem:preferred_eq_class`), generation part, in the notions of
`FourierMukai/WeakApproximability/SumUniverse.lean` at `w = u`: for `X` quasi-compact
quasi-separated and `T ⊆ |X|` closed with `|X| ∖ T` quasi-compact, `D_{qc,T}(X)` (morphisms in `Type
(u + 1)`) has `Type u`-indexed direct sums and a generator `P` that is compact for those sums
(`SumUniverse.IsCompactAb.{u}`), detects zero objects through its shifts, and classically
generates the compact objects (`SumUniverse.IsClassicalGeneratorOnCompacts.{u}`).  From
`Spaces.Supported.dqcZ_compactlyGenerated` (Stacks 08F3, 0AEC, 0AED, 0GFD) and the bridges
`isCompactObject_iff_sumUniverse_isCompactAb`,
`isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq_univ`.  The preferred-class clause of
Lemma A.9 is not included (`FourierMukai/AlgebraicSpace/Supported/CompactGeneration.lean`). -/
theorem lemma_A_9_sumUniverse (h08F3 : Tag08F3Input B S hS)
    (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
    (X : AlgebraicSpaces B S hS) [(qcohDerived X).IsTriangulated]
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ) :
    HasCoproducts.{u} (DqcZ X T) ∧
      ∃ P : DqcZ X T, SumUniverse.IsCompactAb.{u} P ∧ IsPaperGenerator P ∧
        SumUniverse.IsClassicalGeneratorOnCompacts.{u} P := by
  obtain ⟨hcop, ⟨P, -, hPc, hPg, htri⟩, -⟩ :=
    dqcZ_compactlyGenerated h08F3 hsum h0AEC h0AED h0GFD X hXqc hZ hXqs T hT hTc
  have := hcop
  have hPc' := (isCompactObject_iff_sumUniverse_isCompactAb P).1 hPc
  exact ⟨hcop, P, hPc', hPg,
    (isClassicalGeneratorOnCompacts_iff_triangEnvelope_eq_univ P hPc').2 htri⟩

/-- Non-vacuity of `lemma_A_9_sumUniverse`: at an affine `X = h_{T₀}` and `T = |X|`, every
hypothesis is discharged (from the inputs only, the two instance arguments by 06UQ and
`SupportTriangulatedInput`), so `D_{qc}(X)`, a category with morphisms in `Type (u + 1)`, has
`Type u`-indexed direct sums and a `SumUniverse.IsCompactAb.{u}` object, the perfect generator
of `lemma_A_9_sumUniverse` (its generation clauses need the triangulated structure in the
statement, which the inputs only supply inside the proof; they are those of
`lemma_A_9_sumUniverse`). -/
theorem lemma_A_9_sumUniverse_affine
    (hsupp : SupportTriangulatedInput B S hS)
    (h08F3 : Tag08F3Input B S hS) (hsum : SupportedDirectSumsInput B S hS)
    (h0AEC : Tag0AECInput B S hS) (h0AED : Tag0AEDInput B S hS) (h0GFD : Tag0GFDInput B S hS)
    (hqs : AffineQuasiSeparatedInput B S hS) (hterm : ContainsTerminalInput.{u})
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    HasCoproducts.{u} (DqcZ (representedSpace T₀) Set.univ) ∧
      ∃ P : DqcZ (representedSpace T₀) Set.univ, SumUniverse.IsCompactAb.{u} P := by
  have := isTriangulated_qcohDerived (representedSpace T₀)
  have := isTriangulated_support hsupp (representedSpace T₀) Set.univ
  obtain ⟨hqc, hqs', hcl, hco⟩ := nonVacuity_affine_univ hqs (hterm B) T₀ hT₀
  obtain ⟨hcop, P, hP, -⟩ := lemma_A_9_sumUniverse h08F3 hsum h0AEC h0AED h0GFD
    (representedSpace T₀) hqc (hterm B) hqs' Set.univ hcl hco
  exact ⟨hcop, P, hP⟩

end Supported

end RelativeFM.Spaces.Stacks

#print axioms
  RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero_D
#print axioms RelativeFM.Spaces.Stacks.isCompactAb_zero_D
#print axioms RelativeFM.Spaces.Stacks.lemma_A_9_sumUniverse
#print axioms RelativeFM.Spaces.Stacks.lemma_A_9_sumUniverse_affine
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_zero
#print axioms
  RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ_zero
#print axioms RelativeFM.Spaces.Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_affine
