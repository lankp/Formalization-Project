/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Properness.CoherentTestObjects
public import FourierMukai.Examples.EllipticFibration.Coherence
public import FourierMukai.Invariance.BoundedBelow
public import FourierMukai.Invariance.FieldDual
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor

/-!
# GL26 Remark 2.6, (3) ⇒ (4): `Perf` is intrinsic in `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, if (3) `Φ` restricts to an
equivalence on `D^b_coh`, then (4) `Φ` restricts to an equivalence on `Perf`.

## Main results

For a Noetherian algebraic space `X`:

* `homologicallyFinite_of_perf`: a perfect `E` is homologically finite relative to `D^b_coh(X)`
  (`Invariance.homologicallyFinite`): for every `F ∈ D^b_coh(X)`, `Hom(E, F[n]) = 0` for
  `n ≫ 0`;
* `perf_of_homologicallyFinite`: conversely, `E ∈ D^b_coh(X)` homologically finite relative to
  `D^b_coh(X)` is perfect;
* `isEquivalenceOn_perf_of_dbCoh`: (3) ⇒ (4).

## Implementation notes

### Proof

"⇒".  `E` is compact in `D_qc(X)` (Stacks 09M8), so there is `N` with `Hom(E, L) = 0` for every
`L ∈ D_qc(X) ∩ D^{≤ -N}` (Stacks 09MB (1),
`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`).  It is applied to `L = F[n]`,
which lies in `D^{≤ b - n}` because `F ∈ D^b_coh(X)` is bounded above by some `b` (Stacks 09MB (2)).

"⇐".  By GL26 Proposition 3.12, (7) ⇒ (1) (`prop:perfectness4_some_closed`,
`Perfectness.perf_of_fibreBoundedSomeClosed`), applied to `E ∈ D^b_qc(X)`
pseudo-coherent, it is enough to find, for every closed point `p`, a representative
`i : Spec k ⟶ X` with `Li^*E ∈ D^b_qc(Spec k)`.  Take `i` with `Ri_*𝒪_{Spec k}` pseudo-coherent
(`BaseChange.exists_representative_isPseudoCoherent_push_structureDerived`: the residual space at a
closed point is a closed immersion); `Ri_*𝒪_{Spec k}` is bounded (GL26 Lemma 3.1, `lem:23`), so it
lies in `D^b_coh(X)` and `Hom(Li^*E, 𝒪[n]) = Hom(E, Ri_*𝒪[n]) = 0` for `n ≫ 0`.  Now

* `Li^*E` is bounded above because `E` is (`Li^*` is right `t`-exact, AxiomMath's
  `isLE_smallEtaleDerivedModulePullback_obj`);
* `Li^*E` is bounded below because `H^{-n}(Li^*E) = 0` for `n ≫ 0`: over a field,
  `Hom(N, 𝒪[n])` is the dual of `H^{-n}(N)`
  (`isZero_homology_of_forall_hom_structureDerived_shift_eq_zero`,
  `FourierMukai/Invariance/FieldDual.lean`).

`Φ` need not preserve coproducts for this implication.

The proof uses duality over a field
(`isZero_homology_of_forall_hom_structureDerived_shift_eq_zero`), the step at closed points of
[GL26, Theorem 1.3] (`BaseChange.exists_representative_isPseudoCoherent_push_structureDerived`),
[GL26, Proposition 3.12] in the form for closed points
(`Perfectness.perf_of_fibreBoundedSomeClosed`),
`Perfectness.dbqc_push_representative_structureDerived`, `Perfectness.perf_le_dbCoh`,
`BaseChange.dbCoh_shift`, and AxiomMath's `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`
and `AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`.

## References

* [GL26, Remark 2.6, Proposition 3.12, Lemma 3.1 and Theorem 1.3]
* Canonaco–Haesemeyer–Neeman–Stellari, *The passage among the subcategories of weakly approximable
  triangulated categories*, Theorem B
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Invariance

open FourierMukai.AlgebraicSpace

open FourierMukai.CategoricalPreliminaries FourierMukai.Perfectness
  FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Noetherian

variable {X : AlgebraicSpaces B S hS}

/-- **A perfect object is homologically finite relative to `D^b_coh(X)`**, for `X` quasi-compact
quasi-separated: for `E` perfect and `F ∈ D^b_coh(X)`, `Hom(E[t], F) = 0` for `t ≪ 0`.  Stacks
09MB (1) for the compact object `E`, applied to the shifts of `F`, which is bounded above. -/
theorem homologicallyFinite_of_perf (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Perf X E.obj) :
    homologicallyFinite (fun F : (Dqc X).FullSubcategory ↦ DbCoh X F.obj) E := by
  refine homologicallyFinite_iff_forall.2 fun F hF ↦ ?_
  obtain ⟨N, hN⟩ := AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject X hXqc hXqs E
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs E).2 hE)
  obtain ⟨⟨a, b, -, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 hF.dbqc
  refine ⟨-N - b, fun t ht ↦
    (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι E F t).2 fun g ↦ ?_⟩
  have h₁ : ∀ g : (E.obj)⟦t⟧ ⟶ F.obj, g = 0 := by
    intro g
    have : DerivedCategory.TStructure.t.IsLE F.obj b := hb
    have : DerivedCategory.TStructure.t.IsLE (F.obj⟦-t⟧) (b + t) :=
      DerivedCategory.TStructure.t.isLE_shift F.obj b (-t) (b + t) (by lia)
    have h2 : (F.obj⟦-t⟧).IsLE (-N) :=
      DerivedCategory.TStructure.t.isLE_of_le _ (b + t) (-N) (by lia)
    let e : (E.obj)⟦t⟧⟦-t⟧ ≅ E.obj := (shiftFunctorCompIsoId _ t (-t) (by lia)).app E.obj
    have hg : e.inv ≫ g⟦-t⟧' = 0 := hN _ ((Dqc X).le_shift (-t) _ F.property) h2 _
    have hg' : g⟦-t⟧' = 0 :=
      calc g⟦-t⟧' = e.hom ≫ e.inv ≫ g⟦-t⟧' := by
            rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
        _ = 0 := by rw [hg, comp_zero]
    exact (shiftFunctor _ (-t)).map_injective (by rw [hg', Functor.map_zero])
  exact h₁ g

/-- For a representative `x : Spec k ⟶ X` and `E ∈ D(𝒪_X)`, if `Hom(E[t], Rx_*𝒪) = 0` for `t ≤ i`
then `Hom(Lx^*E, 𝒪[n]) = 0` for `n ≥ -i`, by the adjunction `Lx^* ⊣ Rx_*`. -/
theorem hom_pull_structureDerived_shift_eq_zero (x : Representative X) (E : D B S hS X) {i : ℤ}
    (hi : ∀ t : ℤ, t ≤ i → ∀ g : E⟦t⟧ ⟶ (push x.hom).obj (structureDerived x.space), g = 0) {n : ℤ}
    (hn : -i ≤ n) (g : (pull x.hom).obj E ⟶ (structureDerived x.space)⟦n⟧) : g = 0 := by
  have := push_isTriangulated x.hom
  have hadd : (push x.hom).Additive := Functor.IsTriangulated.instAdditive _
  have hz : ∀ M : D B S hS x.space, (push x.hom).map (0 : M ⟶ structureDerived x.space) = 0 :=
    fun M ↦ by
    have h := hadd.map_add (f := (0 : M ⟶ structureDerived x.space)) (g := 0)
    rw [add_zero] at h
    exact left_eq_add.mp h
  have h0 : WeakApproximability.homZeroLeft (structureDerived x.space)
      (((pull x.hom).obj E)⟦-n⟧) := by
    refine WeakApproximability.homZeroLeft_iff.2 fun g' ↦ ?_
    let _ := WeakApproximability.instCommShiftPull x.hom
    let c := ((pull x.hom).commShiftIso (-n)).app E
    have h1 : c.hom ≫ g' = 0 := by
      apply ((pullPushAdj x.hom).homEquiv _ _).injective
      rw [hi (-n) (by lia) ((pullPushAdj x.hom).homEquiv _ _ (c.hom ≫ g')),
        Adjunction.homEquiv_unit, hz, comp_zero]
    calc g' = c.inv ≫ c.hom ≫ g' := by rw [← Category.assoc, c.inv_hom_id, Category.id_comp]
      _ = 0 := by rw [h1, comp_zero]
  have h2 := (WeakApproximability.homZeroLeft_shift_iff _ _ (-n)).1 h0
  rw [neg_neg] at h2
  exact WeakApproximability.homZeroLeft_iff.1 h2 g

/-- **A homologically finite object of `D^b_coh(X)` is perfect**, for `X` Noetherian: if
`E ∈ D^b_coh(X)` and for every `F ∈ D^b_coh(X)`, `Hom(E, F[n]) = 0` for `n ≫ 0`, then `E` is
perfect.  GL26 Proposition 3.12, (7) ⇒ (1), for `E` bounded and pseudo-coherent: at a closed point
with representative `i` such that `Ri_*𝒪 ∈ D^b_coh(X)`, the derived fibre `Li^*E` is bounded above
because `E` is, and bounded below by the vanishing of `Hom(Li^*E, 𝒪[n]) = Hom(E, Ri_*𝒪[n])` for
`n ≫ 0` and duality over the field (`isZero_homology_of_forall_hom_structureDerived_shift_eq_zero`).
-/
theorem perf_of_homologicallyFinite (hX : IsNoetherianSpace X) (E : (Dqc X).FullSubcategory)
    (hE : DbCoh X E.obj)
    (h : homologicallyFinite (fun F : (Dqc X).FullSubcategory ↦ DbCoh X F.obj) E) :
    Perf X E.obj := by
  refine FourierMukai.Perfectness.perf_of_fibreBoundedSomeClosed hX.1 hX.2.1 hE.dbqc
    hE.isPseudoCoherent
    (FourierMukai.Perfectness.fibreBoundedSomeClosed_iff.2 fun p hp ↦ ?_)
  obtain ⟨x, hx, hpc⟩ :=
    BaseChange.exists_representative_isPseudoCoherent_push_structureDerived hX p hp
  refine ⟨x, hx, ?_⟩
  -- `Ri_*𝒪 ∈ D^b_coh(X)`, so `Hom(E[t], Ri_*𝒪) = 0` for `t ≤ i`
  have hAb : Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
    dbqc_push_representative_structureDerived hX.2.1 x
  let A : (Dqc X).FullSubcategory := ⟨(push x.hom).obj (structureDerived x.space), hAb.2⟩
  obtain ⟨i, hi⟩ := homologicallyFinite_iff_forall.1 h A ⟨hAb, hpc⟩
  have hi' : ∀ t : ℤ, t ≤ i → ∀ g : (E.obj)⟦t⟧ ⟶ (push x.hom).obj (structureDerived x.space),
      g = 0 :=
    fun t ht ↦ (forall_shift_hom_eq_zero_iff_of_fullyFaithful (Dqc X).ι E A t).1 (hi t ht)
  -- hence `Hom(Li^*E, 𝒪[n]) = 0` for `n ≥ -i`
  have hpull : ∀ n : ℤ, -i ≤ n →
      ∀ g : (pull x.hom).obj E.obj ⟶ (structureDerived x.space)⟦n⟧, g = 0 :=
    fun n hn g ↦ hom_pull_structureDerived_shift_eq_zero x E.obj hi' hn g
  -- `Li^*E` is bounded above (as `E` is) and bounded below (duality over the field)
  have hq : Dqc x.space ((pull x.hom).obj E.obj) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E.obj
    E.property
  obtain ⟨⟨a, b, -, hb⟩, -⟩ := (Perfectness.dbqc_iff _).1 hE.dbqc
  have hle : ((pull x.hom).obj E.obj).IsLE b :=
    isLE_smallEtaleDerivedModulePullback_obj x.hom E.obj b hb
  have hge : ((pull x.hom).obj E.obj).IsGE (i + 1) :=
    (DerivedCategory.isGE_iff _ (i + 1)).2 fun j hj ↦ by
      have := isZero_homology_of_forall_hom_structureDerived_shift_eq_zero x _ hq (-j)
        (hpull (-j) (by lia))
      rwa [neg_neg] at this
  exact (Perfectness.dbqc_iff _).2 ⟨⟨i + 1, b, hge, hle⟩, hq⟩

end Noetherian

section Equivalence

variable {Y₁ Y₂ : AlgebraicSpaces B S hS}
  (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ]
  [Φ.PreservesZeroMorphisms]

/-- **Remark 2.6, (3) ⇒ (4)** (`rmk:equivalences_induced`): for Noetherian algebraic spaces
`Y₁`, `Y₂` and `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` commuting with shifts, if `Φ` restricts to an equivalence
`D^b_coh(Y₁) ⟶ D^b_coh(Y₂)`, then it restricts to an equivalence `Perf(Y₁) ⟶ Perf(Y₂)`.  As in
GL26 (which also cites Canonaco–Haesemeyer–Neeman–Stellari, Theorem B), `Perf` is the class of
homologically finite objects of `D^b_coh` (`homologicallyFinite_of_perf`,
`perf_of_homologicallyFinite`), which an equivalence of `D^b_coh` preserves
(`isEquivalenceOn_homologicallyFinite`). -/
theorem isEquivalenceOn_perf_of_dbCoh (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂)
    (h : IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ DbCoh Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory ↦ DbCoh Y₂ A.obj) Φ) :
    IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
      (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ := by
  have key := isEquivalenceOn_homologicallyFinite h fun G t hG ↦
    have hs := BaseChange.dbCoh_shift hG t
    have e := (((Dqc Y₁).ι.commShiftIso t).app G).symm
    dbCoh_iff.2 ⟨dbqc_of_iso e hs.dbqc, isPseudoCoherent_of_iso e hs.isPseudoCoherent⟩
  have e : ∀ {X : AlgebraicSpaces B S hS}, IsNoetherianSpace X →
      (fun A : (Dqc X).FullSubcategory ↦ Perf X A.obj) = fun A ↦
        DbCoh X A.obj ∧
          homologicallyFinite (fun F : (Dqc X).FullSubcategory ↦ DbCoh X F.obj) A :=
    fun {X} hX ↦ funext fun A ↦ propext
      ⟨fun hA ↦ ⟨Perfectness.perf_le_dbCoh hX.1 _ hA,
        homologicallyFinite_of_perf hX.1 hX.2.1 A hA⟩,
      fun hA ↦ perf_of_homologicallyFinite hX A hA.1 hA.2⟩
  rw [e hY₁, e hY₂]
  exact key

end Equivalence

end FourierMukai.Invariance
