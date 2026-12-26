/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.PreferredEquivalence.Qcqs
import FourierMukai.RelativelyQuasiPerfect.TensorPerfect
import FourierMukai.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.AffineArtinian
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.DescendingFiniteTypeLimitImage
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedAbove

/-!
# GL26 Lemma 6.1 (`lem:boundedness_via_coaisle`) over algebraic spaces

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`), **Lemma 6.1**
(`lem:boundedness_via_coaisle`; cf. Stacks 0GFH, 0GFI).  Let `X` be a quasi-compact
quasi-separated algebraic space, `Z ⊆ |X|` closed with quasi-compact complement, and `G` a compact
generator of `D_{qc,Z}(X)`.  For `E ∈ D_{qc,Z}(X)` the following are equivalent:

1. `E ∈ D^+_{qc,Z}(X)`;
2. there is `i ≥ 0` with `Hom(G[t], E) = 0` for all `t ≥ i`.

"A similar argument holds for objects in `D^-_qc(X)` where we take `[-t]`": `E ∈ D^-_qc(X)` iff
there is `i ≥ 0` with `Hom(G[-t], E) = 0` for all `t ≥ i`.

## What is proved

* `exists_isGE_iff_hom_shift_eq_zero`: the equivalence (1) ⇔ (2), for **every** closed `Z` with
  quasi-compact complement, as stated.
* `exists_isLE_iff_hom_shift_neg_eq_zero`: the `D^-` clause, for `Z = |X|` (GL26 writes
  `D^-_qc(X)`).

## Proofs

By [GL26, Lemma A.9] the standard `t`-structure of `D_{qc,Z}(X)` is equivalent to the one generated
by `G`: the aisle `𝒰` of the latter satisfies `D^{≤ -N} ⊆ 𝒰 ⊆ D^{≤ N}` for some `N`.

*(1) ⇒ (2)*, `D^+`: `G ∈ 𝒰 ⊆ D^{≤ N}`, and `Hom(D^{≤ a - 1}, D^{≥ a}) = 0`.  `D^-`:
`Hom(G[-t], E) ≅ Hom(G, E[t])` and `E[t] ∈ D^{≤ b - t}`; a compact `G` admits no nonzero map to
`D_qc ∩ D^{≤ -N}` for some `N` (Stacks 09MB).

*(2) ⇒ (1)*, `D^+`: `E[-i]` lies in the coaisle `{Y | Hom(G[n], Y) = 0, n ≥ 0}` of `𝒰`, so it is
right orthogonal to `D^{≤ -N}`, that is, it lies in `D^{≥ 1 - N}`.

*(2) ⇒ (1)*, `D^-`: the objects `H` with `Hom(H[-t], E) = 0` for `t ≫ 0` form a triangulated
subcategory (`highHomVanishing`), so it contains the thick envelope of `G`, which is every compact
object (Stacks 0GFD with 0AED); then Stacks 0GFH ((7) ⇒ (1),
`AlgebraicGeometry.Space.exists_isLE_of_highHomVanishingOnCompact`) gives `E ∈ D^-`.

## Rendering

* `Hom(G[t], E) ≅ 0` is rendered as "every morphism `G[t] ⟶ E` is zero".
* `D_{qc,Z}(X)` is `Supported.DqcZ X Z` with its standard `t`-structure
  `WeakApproximability.standardTStructure`; a compact generator is a compact object
  (`IsCompactObject.{u}`) that detects zero objects by shifts (`IsZeroDetecting`), as in GL26 §2.1.
* The `D^-` clause is proved for `Z = |X|`, as GL26 states it (`D^-_qc(X)`).

## References

* [GL26], Lemmas 6.1 and A.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09MB, 0AED, 0GFD, 0GFH, 0GFI.

## Tags

bounded complex, compact generator, t-structure, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space FourierMukai.WeakApproximability

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

universe w v u

/-! ### Vanishing of high negative shifts, as a triangulated subcategory -/

section Abstract

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For a fixed `E`, the objects `H` with `Hom(H[-t], E) = 0` for all `t ≫ 0`. -/
def highHomVanishing (E : C) : ObjectProperty C := fun H =>
  ∃ N : ℤ, ∀ t : ℤ, N ≤ t → ∀ f : H⟦-t⟧ ⟶ E, f = 0

variable (E : C)

instance : (highHomVanishing E).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun t ht f => ?_⟩
    rw [← cancel_epi ((shiftFunctor C (-t)).mapIso e).hom, comp_zero]
    exact hN t ht _

instance : (highHomVanishing E).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    exact ⟨Z, hZ, 0, fun t _ f => ((shiftFunctor C (-t)).map_isZero hZ).eq_of_src f 0⟩

instance : (highHomVanishing E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun H => by
    rintro ⟨N, hN⟩
    refine ⟨N + a, fun t ht f => ?_⟩
    let e : H⟦-(t - a)⟧ ≅ H⟦a⟧⟦-t⟧ :=
      (shiftFunctorAdd' C a (-t) (-(t - a)) (by omega)).app H
    rw [← cancel_epi e.hom, comp_zero]
    exact hN (t - a) (by omega) _⟩

instance : (highHomVanishing E).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT ⟨N₁, h₁⟩ ⟨N₃, h₃⟩ => by
    refine ⟨max N₁ N₃, fun t ht f => ?_⟩
    have hT' := Triangle.shift_distinguished T hT (-t)
    obtain ⟨w, rfl⟩ := Triangle.yoneda_exact₂ _ hT' f
      (h₁ t (le_trans (le_max_left _ _) ht) _)
    have hw : w = 0 := h₃ t (le_trans (le_max_right _ _) ht) _
    rw [hw]
    exact comp_zero)

instance : (highHomVanishing E).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun t ht f => ?_⟩
    have key : f = (r.i⟦-t⟧') ≫ (r.r⟦-t⟧' ≫ f) := by
      rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, r.retract,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [key, hN t ht (r.r⟦-t⟧' ≫ f), comp_zero]

instance : (highHomVanishing E).IsTriangulated where

/-- If `Hom(G[-t], E) = 0` for `t ≫ 0`, the same holds for every `H` in the triangulated envelope
of `G`. -/
lemma triangEnvelope_le_highHomVanishing {G : C} (hG : highHomVanishing E G) :
    (ObjectProperty.singleton G).triangEnvelope ≤ highHomVanishing E := by
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
  exact hG

end Abstract

/-! ### Lemma 6.1 -/

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS)
  (T : Set (points B S hS X.1))

/-- **(1) ⇒ (2) of Lemma 6.1**, for any `G ∈ D^{≤ b}`: if `E ∈ D^{≥ a}` then `Hom(G[t], E) = 0`
for `t ≥ max 0 (b - a + 1)`. -/
theorem homShift_eq_zero_of_isGE (G E : DqcZ X T) (a b : ℤ)
    (hG : (WeakApproximability.standardTStructure X T).IsLE G b)
    (hE : (WeakApproximability.standardTStructure X T).IsGE E a) :
    ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ E, f = 0 := by
  refine ⟨max 0 (b - a + 1), le_max_left _ _, fun t ht f => ?_⟩
  have : (WeakApproximability.standardTStructure X T).IsLE (G⟦t⟧) (b - t) :=
    (WeakApproximability.standardTStructure X T).isLE_shift G b t (b - t) (by omega)
  have : (WeakApproximability.standardTStructure X T).IsLE (G⟦t⟧) (a - 1) :=
    (WeakApproximability.standardTStructure X T).isLE_of_le _ (b - t) (a - 1)
      (by have := le_max_right 0 (b - a + 1); omega)
  exact (WeakApproximability.standardTStructure X T).zero f (a - 1) a (by omega)

/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`; cf. Stacks 0GFH, 0GFI): let `X` be a
quasi-compact quasi-separated algebraic space, `Z ⊆ |X|` closed with quasi-compact complement and
`G` a compact generator of `D_{qc,Z}(X)`.  For `E ∈ D_{qc,Z}(X)`: `E ∈ D^+_{qc,Z}(X)` iff there is
`i ≥ 0` with `Hom(G[t], E) = 0` for every `t ≥ i`.  It holds for
every such `Z`; the proof is through Lemma A.9.

Source statement: "Let $X$ be a quasi-compact quasi-separated algebraic space. Consider a closed
subset $Z\subseteq |X|$ with quasi-compact complement. Fix a compact generator $G$ for
$D_{\operatorname{qc},Z}(X)$. For any $E\in D_{\operatorname{qc},Z}(X)$, the following are
equivalent: (1) $E\in D^+_{\operatorname{qc},Z}(X)$ (2) there exists $i\geq 0$ such that
$\operatorname{Hom}(G[t],E)\cong 0$ if $t\geq i$. A similar argument holds for objects in
$D^-_{\operatorname{qc}}(X)$ where we take $[-t]$."  "$\operatorname{Hom}(G[t],E)\cong 0$" is
rendered as: every morphism `G[t] ⟶ E` is zero; `E ∈ D^+` as `E` bounded below for the standard
t-structure of `D_{qc,Z}(X)`. -/
@[paper GL26 "lem:boundedness_via_coaisle" "(main claim)"]
theorem exists_isGE_iff_hom_shift_eq_zero
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) (E : DqcZ X T) :
    (∃ a : ℤ, (WeakApproximability.standardTStructure X T).IsGE E a) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦t⟧ ⟶ E, f = 0 := by
  -- the `t`-structure generated by `G`, equivalent to the standard one by Lemma A.9
  have hGc' := (CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).1 hGc
  have : HasCoproducts.{u} (DqcZ X T) := hasCoproducts X T hT
  have : LocallySmall.{u} (DqcZ X T) := WeakApproximability.locallySmall_dqcZ X T
  obtain ⟨tG, htG⟩ := PreferredEquivalence.exists_tStructure_le_zero_eq_coprod.{u} G hGc'
  have hstd : WeakApproximability.TStructureEquivalent (WeakApproximability.standardTStructure X T)
    tG :=
    (PreferredEquivalence.pec_of_qcqs hZ X hXqc hXqs).stdInPreferredClass hZ hXqs T hT hTc G hGc hGg
      tG
      (PreferredEquivalence.ge_one_iff_of_le_zero_eq_coprod G tG htG)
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
    have hY : genCoaisle G (E⟦-i⟧) := fun n hn f =>
      eq_zero_of_shift G E n (-i) (fun g => hi (n - -i) (by omega) g) f
    have h1 : (WeakApproximability.standardTStructure X T).IsGE (E⟦-i⟧) A := hA _ hY
    have h2 : (WeakApproximability.standardTStructure X T).IsGE (E⟦-i⟧⟦i⟧) (A - i) :=
      (WeakApproximability.standardTStructure X T).isGE_shift (E⟦-i⟧) A i (A - i) (by omega)
    have : (WeakApproximability.standardTStructure X T).IsGE
        ((shiftFunctor _ (-i) ⋙ shiftFunctor _ i).obj E) (A - i) := h2
    exact ⟨A - i, (WeakApproximability.standardTStructure X T).isGE_of_iso
      ((shiftFunctorCompIsoId _ (-i) i (by omega)).app E) (A - i)⟩

/-- **(1) ⇒ (2) of the `D^-` clause**, from Stacks 09MB: for `G` compact in `D_qc(X)` (as
`D_{qc,|X|}(X)`) there is `N` with `Hom(G, L) = 0` for every `L ∈ D_qc(X) ∩ D^{≤ -N}`
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`); if `E ∈ D^{≤ b}` then `Hom(G[-t],
E) ≅ Hom(G, E[t]) = 0` for `t ≥ max 0 (b + N)`, since `E[t] ∈ D^{≤ b - t}`. -/
theorem homShiftNeg_eq_zero_of_isLE
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G E : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (b : ℤ)
    (hE : (WeakApproximability.standardTStructure X Set.univ).IsLE E b) :
    ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦-t⟧ ⟶ E, f = 0 := by
  have hGc' : IsCompactObject.{u} G.obj :=
    (isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι G).1 hGc
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject X hXqc hXqs G.obj
    hGc'
  refine ⟨max 0 (b + N), le_max_left _ _, fun t ht f => ?_⟩
  have h1 : (WeakApproximability.standardTStructure X Set.univ).IsLE (E⟦t⟧) (b - t) :=
    (WeakApproximability.standardTStructure X Set.univ).isLE_shift E b t (b - t) (by omega)
  have h1' : ((ιZ X Set.univ).obj (E⟦t⟧)).IsLE (b - t) :=
    (WeakApproximability.standardTStructure_isLE_iff X Set.univ _ _).1 h1
  have h2 : ((ιZ X Set.univ).obj (E⟦t⟧)).IsLE (-N) :=
    DerivedCategory.TStructure.t.isLE_of_le _ (b - t) (-N)
      (by have := le_max_right 0 (b + N); omega)
  let e : G⟦-t⟧⟦t⟧ ≅ G := (shiftFunctorCompIsoId _ (-t) t (by omega)).app G
  have hg : e.inv ≫ f⟦t⟧' = 0 :=
    (ιZ X Set.univ).map_injective (by
      rw [Functor.map_zero]
      exact hN _ (E⟦t⟧).obj.property h2 _)
  have hf : f⟦t⟧' = 0 := by
    rw [← cancel_epi e.inv, hg, comp_zero]
  exact (shiftFunctor _ t).map_injective (by rw [hf, Functor.map_zero])

/-- **Lemma 6.1, the `D^-` clause** (`lem:boundedness_via_coaisle`, last sentence; cf. Stacks
0GFH): for `X` quasi-compact quasi-separated, `G` a compact generator of `D_qc(X)` (as
`D_{qc,|X|}(X)`) and `E ∈ D_qc(X)`: `E ∈ D^-_qc(X)` iff there is `i ≥ 0` with `Hom(G[-t], E) = 0`
for every `t ≥ i`.  Proof: module docstring (Stacks 09MB, and 0GFH for the converse).

Source statement: "Let $X$ be a quasi-compact quasi-separated algebraic space. Consider a closed
subset $Z\subseteq |X|$ with quasi-compact complement. Fix a compact generator $G$ for
$D_{\operatorname{qc},Z}(X)$. For any $E\in D_{\operatorname{qc},Z}(X)$, the following are
equivalent: (1) $E\in D^+_{\operatorname{qc},Z}(X)$ (2) there exists $i\geq 0$ such that
$\operatorname{Hom}(G[t],E)\cong 0$ if $t\geq i$. A similar argument holds for objects in
$D^-_{\operatorname{qc}}(X)$ where we take $[-t]$."  The last sentence is rendered for `Z = |X|`,
`G` a compact generator of `D_qc(X)`, as the equivalence of `E ∈ D^-_qc(X)` with the vanishing of
`Hom(G[-t], E)` for `t ≫ 0`. -/
@[paper GL26 "lem:boundedness_via_coaisle" "(last claim)"]
theorem exists_isLE_iff_hom_shift_neg_eq_zero
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (G : DqcZ X Set.univ) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G)
    (E : DqcZ X Set.univ) :
    (∃ b : ℤ, (WeakApproximability.standardTStructure X Set.univ).IsLE E b) ↔
      ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ f : G⟦-t⟧ ⟶ E, f = 0 := by
  have hT : IsClosed (Set.univ : Set (points B S hS X.1)) := isClosed_univ
  have hTc : _root_.IsCompact (Set.univ : Set (points B S hS X.1))ᶜ := by
    rw [Set.compl_univ]; exact isCompact_empty
  have hGp := (AlgebraicSpace.isCompactObject_iff_isPerfect X hXqc hZ hXqs Set.univ hT hTc G).1 hGc
  constructor
  · rintro ⟨b, hb⟩
    exact homShiftNeg_eq_zero_of_isLE X hXqc hZ hXqs G E hGc b hb
  · rintro ⟨i, -, hi⟩
    have henv := triangEnvelope_singleton_eq_isCompactObject X hXqc hZ hXqs
      Set.univ hT hTc G hGp hGg
    have hle := triangEnvelope_le_highHomVanishing E (G := G) ⟨i, hi⟩
    let ι := ιZ X Set.univ
    have hι := fullyFaithfulιZ X Set.univ
    obtain ⟨b, hb⟩ := Space.exists_isLE_of_highHomVanishingOnCompact X hXqc hXqs E.obj fun P hP =>
      by
      let P' : DqcZ X Set.univ := ⟨P, fun _ => Set.subset_univ _⟩
      have hP' : IsCompactObject.{u} P' :=
        (isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι
          P').2 hP
      have hPenv : (ObjectProperty.singleton G).triangEnvelope P' := by rw [henv]; exact hP'
      obtain ⟨N, hN⟩ := hle P' hPenv
      refine ⟨N, fun t ht => ⟨fun x y => ?_⟩⟩
      have key : ∀ z : P.obj⟦-t⟧ ⟶ E.obj.obj, z = 0 := fun z => by
        have h0 := hN t ht (hι.preimage ((ι.commShiftIso (-t)).hom.app P' ≫ z))
        have h1 := congrArg ι.map h0
        rw [hι.map_preimage, Functor.map_zero] at h1
        rw [← cancel_epi ((ι.commShiftIso (-t)).hom.app P'), h1, comp_zero]
      rw [key x, key y]
    exact ⟨b, (WeakApproximability.standardTStructure_isLE_iff X Set.univ E b).2 hb⟩

end FourierMukai.BaseChange
