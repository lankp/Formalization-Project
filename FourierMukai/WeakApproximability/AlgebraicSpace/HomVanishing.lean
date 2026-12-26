/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
public import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
public import FourierMukai.WeakApproximability.AlgebraicSpace.StandardTStructure
public import FourierMukai.Tags.Attribute

/-!
# LP26 Lemma 5.5: `Hom(G, G[n]) = 0` for `n ≫ 0`, over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5
(`sec:proof_of_results`):

* **Lemma 5.5** (`lem:compact_ext_vanishing`): for `X` a quasi-compact quasi-separated algebraic
  space and `G` a compact object of `D_qc(X)`, there is `N` with `Hom(G, G[n]) = 0` for all
  `n > N` (`exists_hom_obj_shift_eq_zero_of_isCompactObject`, and
  `exists_hom_shift_eq_zero_of_isCompactObject` with the morphisms taken in `D_qc(X)`).

Lemma 5.6 (`lem:perf_vanishing`), which needs GL26 Lemma A.4, is in
`FourierMukai/WeakApproximability/AlgebraicSpace/PerfVanishing.lean`.

## Main results

* `FourierMukai.WeakApproximability.qcohDerived_shift`: quasi-coherent cohomology is stable under
  shifts: `H^i(E[n]) ≅ H^{i+n}(E)`.
* `FourierMukai.WeakApproximability.exists_window_hom_eq_zero`: Stacks 09MB (1) for a compact
  object of `D_qc(X)`: for `X` a quasi-compact quasi-separated algebraic space and `G` a compact
  object of `D_qc(X)`, there are integers `a ≤ b` such that `Hom(G, L) = 0` for every `L ∈
  D_qc(X)` whose cohomology sheaves vanish in degrees `a, …, b`.
* `FourierMukai.WeakApproximability.exists_hom_obj_shift_eq_zero_of_isCompactObject`: Lemma 5.5
  (`lem:compact_ext_vanishing`), with the morphisms in `D(𝒪_X)`: for `X` a quasi-compact
  quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there is an integer `N`
  such that every morphism `G ⟶ G[n]` with `n > N` is zero.
* `FourierMukai.WeakApproximability.eq_zero_of_ambient`: let `F : C ⥤ D` be a faithful additive
  functor which commutes with the shifts; if every morphism `F(G) ⟶ F(G)[n]` is zero, so is every
  morphism `G ⟶ G[n]`.
* `FourierMukai.WeakApproximability.exists_hom_shift_eq_zero_of_isCompactObject`: Lemma 5.5
  (`lem:compact_ext_vanishing`), with the morphisms and the shift of `D_qc(X)`: for `X` a
  quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`,
  `Hom_{D_qc(X)}(G, G[n]) = 0` for all `n > N`.

## Implementation notes

### Proof

LP26's: `G` is perfect (Stacks 09M8, `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`), so it
has bounded cohomology, and `G ∈ D^{≤ m}_qc(X)` for some `m`
(`AlgebraicGeometry.Space.exists_isLE_of_isPerfect`).  By Stacks 09MB (1) there are integers `a ≤ b`
such that `Hom(G, L) = 0` for every `L ∈ D_qc(X)` whose cohomology sheaves vanish in degrees `a, …,
b` (`exists_window_hom_eq_zero`).  With `N := m - a` and `n > N`, the cohomology sheaves of `G[n] ∈
D^{≤ m - n}` vanish in all degrees `≥ a`, so `Hom(G, G[n]) = 0`.

Stacks 09MB (1) is proved here from the half that AxiomMath states as a lemma
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`: `Hom(G, L) = 0` for `L ∈ D_qc(X) ∩
D^{≤ -N₀}`) and the boundedness of `G`: an `L` whose cohomology vanishes in degrees `1 - N₀, …,
max(m, 1 - N₀)` is an extension of `τ^{≥ 1 - N₀} L ∈ D^{≥ m + 1}`, which receives no nonzero
morphism from `G ∈ D^{≤ m}`, by `τ^{≤ -N₀} L ∈ D_qc(X) ∩ D^{≤ -N₀}`.

### Formal statements

* `D_qc(X)` is AxiomMath's `QuasicoherentDerivedCategory`; "compact" is `IsCompactObject.{u}`
  (direct sums indexed by `Type u`, Stacks 07LS), as in
  `FourierMukai/AlgebraicSpace/Supported/CompactGeneration.lean`.
* The first form (`exists_hom_obj_shift_eq_zero_of_isCompactObject`) takes the morphisms `G ⟶ G[n]`
  in `D(𝒪_X)`; since `D_qc(X)` is a full triangulated subcategory, these are the morphisms of
  [LP26], and `exists_hom_shift_eq_zero_of_isCompactObject` states it with the morphisms and the
  shift of `D_qc(X)`.
* `X` quasi-separated is `IsQuasiSeparatedSpace X`, as in
  `FourierMukai/AlgebraicSpace/Supported/CompactGeneration.lean`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.exists_isLE_of_isPerfect`,
`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`.

## References

* [LP26] Lemma 5.5.
* [GL26] Lemma A.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07LS, 09M8, 09MB.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.WeakApproximability

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Quasi-coherent cohomology is stable under shifts: `H^i(E[n]) ≅ H^{i+n}(E)`. -/
theorem qcohDerived_shift (X : AlgebraicSpaces B S hS)
    {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hE : QcohDerived B S hS X E) (n : ℤ) :
    QcohDerived B S hS X (E⟦n⟧) := fun i ↦
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).shiftIso n i (n + i)
      rfl).app E).symm (hE (n + i))

/-- **Stacks 09MB (1)** for a compact object of `D_qc(X)`: for `X` a quasi-compact
quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there are integers `a ≤ b`
such that `Hom(G, L) = 0` for every `L ∈ D_qc(X)` whose cohomology sheaves vanish in degrees
`a, …, b`.  From the half of 09MB (1) that AxiomMath states
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`) and the boundedness of the perfect
object `G` (Stacks 09M8, `AlgebraicGeometry.Space.exists_isLE_of_isPerfect`): with `a = 1 - N₀`, `L`
is an extension of `τ^{≥ a} L ∈ D^{≥ b + 1}` by `τ^{≤ a - 1} L`. -/
theorem exists_window_hom_eq_zero
    (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : AlgebraicSpace.IsQuasiSeparatedSpace X)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2),
      QcohDerived B S hS X L →
      (∀ i : ℤ, a ≤ i → i ≤ b →
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj L)) →
      ∀ f : G.obj ⟶ L, f = 0 := by
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_of_isPerfect hqc G.obj
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hqc hqs G).1 hG)
  obtain ⟨N₀, hN₀⟩ := AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject X hqc hqs G hG
  refine ⟨1 - N₀, max m (1 - N₀), le_max_right _ _, fun L hL hab f ↦ ?_⟩
  let t := DerivedCategory.TStructure.t (C := Space.Modules.{u, u} B S hS X.1 X.2)
  have hT := t.triangleLEGE_distinguished (-N₀) (1 - N₀) (by lia) L
  have hge : ((t.truncGE (1 - N₀)).obj L).IsGE (m + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    by_cases hi' : 1 - N₀ ≤ i
    · exact (hab i hi' (by lia)).of_iso
        ((DerivedCategory.truncGECompHomologyFunctorIso (1 - N₀) i hi').app L).symm
    · exact DerivedCategory.isZero_of_isGE _ (1 - N₀) i (by lia)
  have h₂ : f ≫ (t.truncGEπ (1 - N₀)).app L = 0 := t.zero _ m (m + 1) (by lia)
  obtain ⟨g, rfl⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f h₂
  have hqcA : QcohDerived B S hS X ((t.truncLE (-N₀)).obj L) :=
    (forall_homology_truncLE_truncGE
      (fun M : Space.Modules.{u, u} B S hS X.1 X.2 ↦ SheafOfModules.IsQuasicoherentOnSite M)
      (fun e h ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso e h)
      (fun _ h ↦ SheafOfModules.IsQuasicoherentOnSite.of_isZero h) L hL (-N₀)).1
  change g ≫ (t.truncLEι (-N₀)).app L = 0
  rw [hN₀ _ hqcA inferInstance g]
  exact Limits.zero_comp

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms in `D(𝒪_X)`: for `X` a
quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`, there is an
integer `N` such that every morphism `G ⟶ G[n]` with `n > N` is zero.  Proof: `G` is
perfect (Stacks 09M8) with bounded cohomology, `G ∈ D^{≤ m}`; Stacks 09MB (1) gives `a ≤ b`
(`exists_window_hom_eq_zero`); `N := m - a`.

Source statement: Let $X$ be a quasi-compact and quasi-separated algebraic space. If $G$ is a
compact object of $D_{\operatorname{qc}}(X)$, then there exists an integer $N$ such that
$\operatorname{Hom}(G,G[n])=0$ for every $n>N$. -/
@[paper LP26 "lem:compact_ext_vanishing"]
theorem exists_hom_obj_shift_eq_zero_of_isCompactObject
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : AlgebraicSpace.IsQuasiSeparatedSpace X)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G.obj ⟶ G.obj⟦n⟧, f = 0 := by
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_of_isPerfect hqc G.obj
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hqc hqs G).1 hG)
  obtain ⟨a, b, -, hab⟩ := exists_window_hom_eq_zero X hqc hqs G hG
  refine ⟨m - a, fun n hn f ↦ hab _ (qcohDerived_shift X G.property n) (fun i hai _ ↦ ?_) f⟩
  have := DerivedCategory.TStructure.t.isLE_shift G.obj m n (m - n) (by lia)
  exact DerivedCategory.isZero_of_isLE _ (m - n) i (by lia)

/-- Let `F : C ⥤ D` be a faithful additive functor which commutes with the shifts.  If every
morphism `F(G) ⟶ F(G)[n]` is zero, so is every morphism `G ⟶ G[n]`. -/
theorem eq_zero_of_ambient {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.CommShift ℤ]
    [F.Faithful] (G : C) (n : ℤ) (h : ∀ g : F.obj G ⟶ (F.obj G)⟦n⟧, g = 0) (f : G ⟶ G⟦n⟧) :
    f = 0 := by
  apply F.map_injective
  rw [Functor.map_zero, ← cancel_mono ((F.commShiftIso n).hom.app G), zero_comp]
  exact h _

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`), with the morphisms and the shift of `D_qc(X)`:
for `X` a quasi-compact quasi-separated algebraic space and `G` a compact object of `D_qc(X)`,
`Hom_{D_qc(X)}(G, G[n]) = 0` for all `n > N`. -/
@[paper LP26 "lem:compact_ext_vanishing" "morphisms in D_qc(X)"]
theorem exists_hom_shift_eq_zero_of_isCompactObject
    (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : AlgebraicSpace.IsQuasiSeparatedSpace X)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G ⟶ G⟦n⟧, f = 0 := by
  obtain ⟨N, hN⟩ := exists_hom_obj_shift_eq_zero_of_isCompactObject X hqc hqs G
    hG
  exact ⟨N, fun n hn f ↦ eq_zero_of_ambient (QcohDerived B S hS X).ι G n (hN n hn) f⟩

end FourierMukai.WeakApproximability
