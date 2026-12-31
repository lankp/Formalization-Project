/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineArtinian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedAbove
public import DerivedCategoriesInGeometry.AlgebraicSpace.PreferredEquivalence.Qcqs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# Boundedness of complexes tested by a compact generator

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`), **Lemma 6.1**
(`lem:boundedness_via_coaisle`; cf. Stacks 0GFH, 0GFI).  Let `X` be a quasi-compact
quasi-separated algebraic space, `Z ⊆ |X|` closed with quasi-compact complement, and `G` a compact
generator of `D_{qc,Z}(X)`.  For `E ∈ D_{qc,Z}(X)` the following are equivalent:

1. `E ∈ D^+_{qc,Z}(X)`;
2. there is `i ≥ 0` with `Hom(G[t], E) = 0` for all `t ≥ i`.

For `Z = |X|`: `E ∈ D^-_qc(X)` iff there is `i ≥ 0` with `Hom(G[-t], E) = 0` for all `t ≥ i`.

## Main results

* `exists_isGE_iff_hom_shift_eq_zero`: the equivalence (1) ⇔ (2), for **every** closed `Z` with
  quasi-compact complement, as stated.
* `exists_isLE_iff_hom_shift_neg_eq_zero`: the `D^-` clause, for `Z = |X|`.

## Implementation notes

The proof uses AxiomMath's `exists_isLE_of_highHomVanishingOnCompact`.

### Formal statements

* `Hom(G[t], E) ≅ 0` is rendered as "every morphism `G[t] ⟶ E` is zero".
* `D_{qc,Z}(X)` is `Supported.DqcZ X Z` with its standard `t`-structure
  `WeakApproximability.standardTStructure`; a compact generator is a compact object
  (`IsCompactObject.{u}`) that detects zero objects by shifts (`IsZeroDetecting`).
* The `D^-` clause is stated for `Z = |X|`, that is for `D^-_qc(X)`.

## References

* [GL26], Lemmas 6.1 and A.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09MB, 0AED, 0GFD, 0GFH, 0GFI.

## Tags

bounded complex, compact generator, t-structure, algebraic spaces
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space DCAG.WeakApproximability

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

universe w v u

/-! ### Vanishing of high negative shifts, as a triangulated subcategory -/

section Abstract

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (E : C)

/-- If `Hom(G[-t], E) = 0` for `t ≫ 0`, the same holds for every `H` in the triangulated envelope
of `G`. -/
lemma triangEnvelope_le_highHomVanishing {G : C} (hG : highHomVanishing E G) :
    (ObjectProperty.singleton G).triangEnvelope ≤ highHomVanishing E := by
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact hG

end Abstract

/-! ### Morphisms from the shifts of a compact generator -/

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS)
  (T : Set (points B S hS X.1))

/-- **A bounded below complex receives no morphisms from high shifts**: if `G ∈ D^{≤ b}` and
`E ∈ D^{≥ a}`, then there is `i ≥ 0` with `Hom(G[t], E) = 0` for all `t ≥ i` ((1) ⇒ (2) of [GL26,
Lemma 6.1]). -/
theorem homShift_eq_zero_of_isGE (G E : DqcZ X T) (a b : ℤ)
    (hG : (WeakApproximability.standardTStructure X T).IsLE G b)
    (hE : (WeakApproximability.standardTStructure X T).IsGE E a) :
    ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ E, f = 0 := by
  refine ⟨max 0 (b - a + 1), le_max_left _ _, fun t ht f ↦ ?_⟩
  have : (WeakApproximability.standardTStructure X T).IsLE (G⟦t⟧) (b - t) :=
    (WeakApproximability.standardTStructure X T).isLE_shift G b t (b - t) (by lia)
  have : (WeakApproximability.standardTStructure X T).IsLE (G⟦t⟧) (a - 1) :=
    (WeakApproximability.standardTStructure X T).isLE_of_le _ (b - t) (a - 1)
      (by have := le_max_right 0 (b - a + 1); lia)
  exact (WeakApproximability.standardTStructure X T).zero f (a - 1) a (by lia)

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`; cf. Stacks 0GFH, 0GFI): let `X` be a quasi-compact
quasi-separated algebraic space, `Z ⊆ |X|` closed with quasi-compact complement and `G` a compact
generator of `D_{qc,Z}(X)`.  For `E ∈ D_{qc,Z}(X)`: `E ∈ D^+_{qc,Z}(X)` iff there is `i ≥ 0` with
`Hom(G[t], E) = 0` for every `t ≥ i`.

Source statement: "Let $X$ be a quasi-compact quasi-separated algebraic space. Consider a closed
subset $Z\subseteq |X|$ with quasi-compact complement. Fix a compact generator $G$ for
$D_{\operatorname{qc},Z}(X)$. For any $E\in D_{\operatorname{qc},Z}(X)$, the following are
equivalent: (1) $E\in D^+_{\operatorname{qc},Z}(X)$ (2) there exists $i\geq 0$ such that
$\operatorname{Hom}(G[t],E)\cong 0$ if $t\geq i$. Moreover, if $Z=|X|$, then $E\in
D^-_{\operatorname{qc}}(X)$ if, and only if, there exists $i\geq 0$ such that
$\operatorname{Hom}(G[-t],E)\cong 0$ if $t\geq i$."  "$\operatorname{Hom}(G[t],E)\cong 0$" is
rendered as: every morphism `G[t] ⟶ E` is zero; `E ∈ D^+` as `E` bounded below for the standard
t-structure of `D_{qc,Z}(X)`. -/
@[paper GL26 "lem:boundedness_via_coaisle" "(main claim)"]
theorem exists_isGE_iff_hom_shift_eq_zero
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) (E : DqcZ X T) :
    (∃ a : ℤ, (WeakApproximability.standardTStructure X T).IsGE E a) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ E, f = 0 := by
  -- the `t`-structure generated by `G`; it is equivalent to the standard one (`pec_of_qcqs`)
  have hGc' := (CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).1 hGc
  have : HasCoproducts.{u} (DqcZ X T) := hasCoproducts X T hT
  have : LocallySmall.{u} (DqcZ X T) := WeakApproximability.locallySmall_dqcZ X T
  obtain ⟨tG, htG⟩ := PreferredEquivalence.exists_tStructure_le_zero_eq_coprod.{u} G hGc'
  have hstd : WeakApproximability.TStructureEquivalent (WeakApproximability.standardTStructure X T)
    tG :=
    (PreferredEquivalence.pec_of_qcqs X hXqc hXqs).stdInPreferredClass hXqs T hT hTc G hGc hGg
      tG
      (WeakApproximability.ge_one_iff_of_compactlyGenerated G tG htG)
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨N, -, -, hN⟩ := hstd
    have hG : tG.le 0 G := by
      rw [htG]
      exact .of_mem _ ⟨0, le_rfl, ⟨(shiftFunctorZero _ ℤ).symm.app G⟩⟩
    exact homShift_eq_zero_of_isGE X T G E a N ⟨hN G hG⟩ ha
  · rintro ⟨i, -, hi⟩
    obtain ⟨A, hA⟩ := PreferredEquivalence.detectsBelowUniformly_of_tStructureEquivalent
      (WeakApproximability.standardTStructure X T) tG G htG hstd
    have hY : genCoaisle G (E⟦-i⟧) := fun n hn f ↦
      eq_zero_of_shift G E n (-i) (fun g ↦ hi (n - -i) (by lia) g) f
    have h1 : (WeakApproximability.standardTStructure X T).IsGE (E⟦-i⟧) A := hA _ hY
    have h2 : (WeakApproximability.standardTStructure X T).IsGE (E⟦-i⟧⟦i⟧) (A - i) :=
      (WeakApproximability.standardTStructure X T).isGE_shift (E⟦-i⟧) A i (A - i) (by lia)
    have : (WeakApproximability.standardTStructure X T).IsGE
        ((shiftFunctor _ (-i) ⋙ shiftFunctor _ i).obj E) (A - i) := h2
    exact ⟨A - i, (WeakApproximability.standardTStructure X T).isGE_of_iso
      ((shiftFunctorCompIsoId _ (-i) i (by lia)).app E) (A - i)⟩

/-- **(1) ⇒ (2) of the `D^-` clause**: for `G` compact in `D_qc(X)` (as `D_{qc,|X|}(X)`) and
`E ∈ D^{≤ b}`, there is `i ≥ 0` with `Hom(G[-t], E) = 0` for all `t ≥ i`.  By Stacks 09MB
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`) there is `N` with `Hom(G, L) = 0`
for every `L ∈ D_qc(X) ∩ D^{≤ -N}`, and `i = max 0 (b + N)` will do, since `E[t] ∈ D^{≤ b - t}`. -/
theorem homShiftNeg_eq_zero_of_isLE
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (G E : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (b : ℤ)
    (hE : (WeakApproximability.standardTStructure X Set.univ).IsLE E b) :
    ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦-t⟧ ⟶ E, f = 0 := by
  have hGc' : IsCompactObject.{u} G.obj :=
    (isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι G).1 hGc
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject X hXqc hXqs G.obj
    hGc'
  refine ⟨max 0 (b + N), le_max_left _ _, fun t ht f ↦ ?_⟩
  have h1 : (WeakApproximability.standardTStructure X Set.univ).IsLE (E⟦t⟧) (b - t) :=
    (WeakApproximability.standardTStructure X Set.univ).isLE_shift E b t (b - t) (by lia)
  have h1' : ((ιZ X Set.univ).obj (E⟦t⟧)).IsLE (b - t) :=
    (WeakApproximability.standardTStructure_isLE_iff X Set.univ _ _).1 h1
  have h2 : ((ιZ X Set.univ).obj (E⟦t⟧)).IsLE (-N) :=
    DerivedCategory.TStructure.t.isLE_of_le _ (b - t) (-N)
      (by have := le_max_right 0 (b + N); lia)
  let e : G⟦-t⟧⟦t⟧ ≅ G := (shiftFunctorCompIsoId _ (-t) t (by lia)).app G
  have hg : e.inv ≫ f⟦t⟧' = 0 :=
    (ιZ X Set.univ).map_injective (by
      rw [Functor.map_zero]
      exact hN _ (E⟦t⟧).obj.property h2 _)
  have hf : f⟦t⟧' = 0 := by
    rw [← cancel_epi e.inv, hg, comp_zero]
  exact (shiftFunctor _ t).map_injective (by rw [hf, Functor.map_zero])

/-- **Lemma 6.1, the `D^-` clause** (`lem:boundedness_via_coaisle`, last sentence; cf. [Stacks, Tag
0GFH]): for `X` quasi-compact quasi-separated, `G` a compact generator of `D_qc(X)` (as
`D_{qc,|X|}(X)`) and `E ∈ D_qc(X)`: `E ∈ D^-_qc(X)` iff there is `i ≥ 0` with `Hom(G[-t], E) = 0`
for every `t ≥ i`.  The perfect complex `G` has no morphisms into complexes in sufficiently negative
degrees; the converse is `AlgebraicGeometry.Space.tfae_isLE_of_isPerfect_generator`.

Source statement: "Let $X$ be a quasi-compact quasi-separated algebraic space. Consider a closed
subset $Z\subseteq |X|$ with quasi-compact complement. Fix a compact generator $G$ for
$D_{\operatorname{qc},Z}(X)$. For any $E\in D_{\operatorname{qc},Z}(X)$, the following are
equivalent: (1) $E\in D^+_{\operatorname{qc},Z}(X)$ (2) there exists $i\geq 0$ such that
$\operatorname{Hom}(G[t],E)\cong 0$ if $t\geq i$. Moreover, if $Z=|X|$, then $E\in
D^-_{\operatorname{qc}}(X)$ if, and only if, there exists $i\geq 0$ such that
$\operatorname{Hom}(G[-t],E)\cong 0$ if $t\geq i$."  The last sentence is the statement here. -/
@[paper GL26 "lem:boundedness_via_coaisle" "(last claim)"]
theorem exists_isLE_iff_hom_shift_neg_eq_zero
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (G : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G)
    (E : DqcZ X Set.univ) :
    (∃ b : ℤ, (WeakApproximability.standardTStructure X Set.univ).IsLE E b) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦-t⟧ ⟶ E, f = 0 := by
  have hT : IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  have hGp := (AlgebraicSpace.isCompactObject_iff_isPerfect X hXqc hXqs Set.univ hT hTc G).1 hGc
  constructor
  · rintro ⟨b, hb⟩
    exact homShiftNeg_eq_zero_of_isLE X hXqc hXqs G E hGc b hb
  · rintro ⟨i, -, hi⟩
    have henv := triangEnvelope_singleton_eq_isCompactObject X hXqc hXqs
      Set.univ hT hTc G hGp hGg
    have hle := triangEnvelope_le_highHomVanishing E (G := G)
      ⟨i, fun t ht ↦ ⟨fun f g ↦ (hi t ht f).trans (hi t ht g).symm⟩⟩
    let ι := quasicoherentDerivedSupportedOnι X Set.univ
    have hι := Functor.FullyFaithful.ofFullyFaithful ι
    obtain ⟨b, hb⟩ := Space.exists_isLE_of_highHomVanishingOnCompact X hXqc hXqs E.obj fun P hP ↦
      by
      let P' : DqcZ X Set.univ := ⟨P, fun _ ↦ Set.subset_univ _⟩
      have hP' : IsCompactObject.{u} P' :=
        (isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι
          P').2 hP
      have hPenv : (ObjectProperty.singleton G).triangEnvelope P' := by rw [henv]; exact hP'
      obtain ⟨N, hN⟩ := hle P' hPenv
      refine ⟨N, fun t ht ↦ ⟨fun x y ↦ ?_⟩⟩
      have key : ∀ z : P.obj⟦-t⟧ ⟶ E.obj.obj, z = 0 := fun z ↦ by
        have h0 := (hN t ht).elim (hι.preimage ((ι.commShiftIso (-t)).hom.app P' ≫ z)) 0
        have h1 := congrArg ι.map h0
        rw [hι.map_preimage, Functor.map_zero] at h1
        rw [← cancel_epi ((ι.commShiftIso (-t)).hom.app P'), h1, comp_zero]
      rw [key x, key y]
    exact ⟨b, (WeakApproximability.standardTStructure_isLE_iff X Set.univ E b).2 hb⟩

end DCAG.BaseChange
