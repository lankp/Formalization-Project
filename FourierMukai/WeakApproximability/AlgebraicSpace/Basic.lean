/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.Defs
import FourierMukai.WeakApproximability.AlgebraicSpace.PerfVanishing
import FourierMukai.WeakApproximability.AlgebraicSpace.StandardTStructure
import FourierMukai.WeakApproximability.Gluing
import FourierMukai.WeakApproximability.TStructureExt
import FourierMukai.WeakApproximability.ZeroSubcategory
import FourierMukai.Tags.Attribute

/-!
# LP26 Definition 5.3 and Proposition 5.8 over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26), §5:

* **Definition 5.3** (`def:wa_spaces`): a quasi-compact quasi-separated algebraic space `X`
  satisfies **W.A.** if `D_{qc,S}(X)` is weakly approximable for every closed `S ⊆ |X|` with
  quasi-compact complement, and **standard W.A.** if for every such `S` there are weak
  approximation data `(G, D^{≤ 0}_{qc,S}(X), A)` for the standard `t`-structure.
  `SatisfiesWA`, `SatisfiesStandardWA`; `satisfiesWA_of_satisfiesStandardWA` is Remark 5.4
  (unlabelled), which follows the definition.
* **Proposition 5.8** (`prop:A8`), W.A. part: for an elementary distinguished square
  `(U ⊆ X, f : Y ⟶ X)` of quasi-compact quasi-separated algebraic spaces, if `U` and `Y` satisfy
  W.A., so does `X` (`satisfiesWA_of_isElementaryDistinguishedSquare`).  The standard W.A. part is
  `satisfiesStandardWA_of_isElementaryDistinguishedSquare`
  (`FourierMukai/WeakApproximability/AlgebraicSpace/StandardWA.lean`).

## Proof

Fix `S`.  The open–closed recollement `D_{qc,|U| ∩ S}(U) → D_{qc,S}(X) → D_{qc,S ∩ T}(X)`,
`T = |X| ∖ |U|` (GL26 Lemma A.4, `exists_recollement_dqcZ_of_isOpenImmersion`).  The left term is
weakly approximable because `U` satisfies W.A. (`|U| ∖ (|U| ∩ S)` is quasi-compact,
`AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact`); the right term is equivalent
to `D_{qc,f⁻¹(S ∩ T)}(Y)` (GL26 Lemma A.6, `isIso_edsAdj_unit_counit_and_tExact`), which is weakly
approximable because `Y` does, and weak approximability is invariant under triangulated equivalences
(`isWeaklyApproximable_iff_of_equivalence`).  `D_{qc,S}(X)` has a compact generator `G'`
(Stacks 0AEC, 0AED) with `Hom(G', G'[n]) = 0` for `n ≫ 0` (LP26 Lemma 5.6,
`exists_hom_shift_eq_zero_of_isCompactObject_dqcZ`), so LP26 Theorem 1.1
(`WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ`, for the
coproduct universe `u` of AxiomMath's `D(𝒪_X)`) gives that `D_{qc,S}(X)` is weakly approximable.

## Non-vacuity

`FourierMukai.Examples.satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity`: every hypothesis
of `satisfiesWA_of_isElementaryDistinguishedSquare` holds for the square `(⊤ ⊆ X, ⊤.ι)` on the empty
algebraic space `X` (the open subspace of `∅` in any quasi-separated space), whose spaces satisfy
W.A. because all their categories `D_{qc,T}` are zero (`satisfiesWA_of_isEmpty`).  Non-empty spaces
satisfying W.A. are given by LP26 Corollary 1.2
(`FourierMukai.Examples.satisfiesWA_of_qcqs_nonVacuity`,
`FourierMukai/WeakApproximability/AlgebraicSpace/StandardWA.lean`).

## Rendering

* Weak approximability is `IsWeaklyApproximable.{u}` (LP26 Definition 2.1 with compactness
  and coproducts for `Type u`-indexed direct sums, the sums of AxiomMath's model).
* An elementary distinguished square is AxiomMath's `IsElementaryDistinguishedSquare` (Stacks
  08GM): `U` is the open subspace `Uo` (`edsOpen`), `Y` is `V` (`edsEtale`), `f` is
  `edsEtaleHom`.  "Of quasi-compact quasi-separated algebraic spaces" is the six hypotheses
  `hXqc … hVqs`.

## The standard W.A. part of Proposition 5.8

"If `U` and `Y` satisfy standard W.A., so does `X`", by comparing the standard `t`-structure on
`D_{qc,S}(X)` with the `t`-structure glued from the standard ones on the outer terms.  This is
`satisfiesStandardWA_of_isElementaryDistinguishedSquare`
(`FourierMukai/WeakApproximability/AlgebraicSpace/StandardWA.lean`), proved through the aisles of
the glued `t`-structure.

## Implementation notes

The proofs use `exists_recollement_dqcZ_of_isOpenImmersion`, `isIso_edsAdj_unit_counit_and_tExact`,
`exists_hom_shift_eq_zero_of_isCompactObject_dqcZ` and AxiomMath's
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported` and
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`; non-vacuity also uses
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`,
`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top` and
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.WeakApproximability

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Definition 5.3 -/

section Definition

variable (X : AlgebraicSpaces B S hS)

/-- Standard W.A. in terms of the standard `t`-structure `standardTStructure X T`. -/
theorem satisfiesStandardWA_iff : SatisfiesStandardWA X ↔
    ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
      ∃ W : WeakApproximationData.{u} (DqcZ X T),
        W.t = standardTStructure X T := by
  refine forall₃_congr fun T _ _ ↦ exists_congr fun W ↦ ⟨fun ⟨hle, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine TStructure.ext_le_zero (funext fun E ↦ propext ?_)
    rw [hle, Triangulated.TStructure.le_iff_isLE, standardTStructure_isLE_iff]
  · rw [h]
    exact ⟨fun n E ↦ by rw [Triangulated.TStructure.le_iff_isLE, standardTStructure_isLE_iff],
      fun n E ↦ by rw [Triangulated.TStructure.ge_iff_isGE, standardTStructure_isGE_iff]⟩

/-- **Remark 5.4** (unlabelled; it follows Definition 5.3, `def:wa_spaces`): standard W.A.
implies W.A.

Source statement: "It is easy to see that standard W.A.\ implies W.A.\ in the sense of
\Cref{def:wa_spaces}." -/
@[paper LP26 "5.4"]
theorem satisfiesWA_of_satisfiesStandardWA (h : SatisfiesStandardWA X) : SatisfiesWA X :=
  fun T hT hTc => ⟨(h T hT hTc).choose⟩

end Definition

/-! ### The standard `t`-structures along the recollement of GL26 Lemma A.4 -/

/-- `E ∈ D^{≤ n}_{qc,T}(X)` iff its underlying object of `D(𝒪_X)` is in the standard
`D^{≤ n}`. -/
theorem standardTStructure_le_iff_ιZ (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1))
    (E : DqcZ X T) (n : ℤ) :
    (standardTStructure X T).le n E ↔
      (DerivedCategory.TStructure.t (C := Space.Modules.{u, u} B S hS X.1 X.2)).le n
        ((ιZ X T).obj E) :=
  ((standardTStructure X T).le_iff_isLE E n).trans
    ((standardTStructure_isLE_iff X T E n).trans
      ((DerivedCategory.TStructure.t.le_iff_isLE _ n).symm))

section Bounds

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {U X : AlgebraicSpaces B S hS}
  (j : U ⟶ X) (W : Set (points B S hS X.1))
  (R : Recollement (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) (DqcZ X W)
    (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)))

/-- In the recollement of GL26 Lemma A.4 (`exists_recollement_dqcZ_of_isOpenImmersion`) for an open
immersion `j`,
`i^* = Lj^*` preserves the standard aisles: `j` is flat.  (Proofs of LP26 Proposition 5.8 and of
GL26 Lemma A.8, the first step of the bound `eq:i_shriek_right_amplitude`.) -/
theorem standardTStructure_le_iStar_of_le (hj : IsOpenImmersion B S hS j.hom)
    (eS : R.iStar ⋙ ιZ U _ ≅ ιZ X W ⋙ pull j) (n : ℤ) (E : DqcZ X W)
    (hE : (standardTStructure X W).le n E) :
    (standardTStructure U _).le n (R.iStar.obj E) := by
  rw [standardTStructure_le_iff_ιZ] at hE ⊢
  refine (DerivedCategory.TStructure.t.le n).prop_of_iso (eS.app E).symm ?_
  rw [Triangulated.TStructure.le_iff_isLE] at hE ⊢
  change ((pull j).obj ((ιZ X W).obj E)).IsLE n
  change ((ιZ X W).obj E).IsLE n at hE
  rw [DerivedCategory.isLE_iff] at hE ⊢
  exact fun i hi => isZero_homology_pull_of_isEtale j (isEtale_of_isOpenImmersion B S hS hj) _ i
    (hE i hi)

/-- In the recollement of GL26 Lemma A.4 (`exists_recollement_dqcZ_of_isOpenImmersion`),
`i_* = Rj_*` has amplitude `r` for the
standard `t`-structures as soon as `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}(X)` (LP26 Lemma 5.7; Lipman,
Proposition 3.9.2): `Rj_* D^{≤ n}_{qc,|U| ∩ W}(U) ⊆ D^{≤ n + r}_{qc,W}(X)` for every `n`, since
`Rj_*` commutes with the shift.  (Proofs of LP26 Proposition 5.8 and of GL26 Lemma A.8, the
second step of the bound `eq:i_shriek_right_amplitude`.) -/
theorem standardTStructure_le_iLower_of_le {r : ℤ}
    (hr : ∀ E : D B S hS U, Dqc U E → E.IsLE 0 → ((push j).obj E).IsLE r)
    (eL : R.iLower ⋙ ιZ X W ≅ ιZ U _ ⋙ push j) (n : ℤ)
    (M : DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) (hM : (standardTStructure U _).le n M) :
    (standardTStructure X W).le (n + r) (R.iLower.obj M) := by
  -- the case `n = 0`, for `M[n]`
  have h0 : (standardTStructure U _).le 0 (M⟦n⟧) :=
    (standardTStructure U _).le_shift n n 0 (by omega) M hM
  have h1 : (standardTStructure X W).le r (R.iLower.obj (M⟦n⟧)) := by
    rw [standardTStructure_le_iff_ιZ] at h0 ⊢
    exact (DerivedCategory.TStructure.t.le r).prop_of_iso (eL.app (M⟦n⟧)).symm
      ((DerivedCategory.TStructure.t.le_iff_isLE _ _).2
        (hr _ (M⟦n⟧).obj.property ((DerivedCategory.TStructure.t.le_iff_isLE _ 0).1 h0)))
  -- `i_*` commutes with the shift
  have h2 : (standardTStructure X W).le r ((R.iLower.obj M)⟦n⟧) :=
    ((standardTStructure X W).le r).prop_of_iso ((R.iLower.commShiftIso n).app M) h1
  have := ((standardTStructure X W).le_iff_isLE _ _).1 h2
  exact ((standardTStructure X W).isLE_of_shift (R.iLower.obj M) (n + r) n r (by omega)).le

/-- In the recollement of GL26 Lemma A.4 (`exists_recollement_dqcZ_of_isOpenImmersion`), `j_!` is
the natural inclusion
`D_{qc,Z ∩ W}(X) ⊆ D_{qc,W}(X)` (the functor `i_*` of GL26 Lemma A.8): it preserves
and reflects the standard aisles. -/
theorem standardTStructure_le_jShriek_iff (eJ : R.jShriek ⋙ ιZ X W ≅ ιZ X _) (n : ℤ)
    (M : DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)) :
    (standardTStructure X W).le n (R.jShriek.obj M) ↔ (standardTStructure X _).le n M := by
  rw [standardTStructure_le_iff_ιZ, standardTStructure_le_iff_ιZ]
  exact ⟨fun h => (DerivedCategory.TStructure.t.le n).prop_of_iso (eJ.app M) h,
    fun h => (DerivedCategory.TStructure.t.le n).prop_of_iso (eJ.app M).symm h⟩

end Bounds

/-! ### Proposition 5.8 -/

section Proposition

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- **Proposition 5.8** (`prop:A8`), W.A. part, over algebraic spaces.  Let `(U ⊆ X, f : Y ⟶ X)`
be an elementary distinguished square (Stacks 08GM) of quasi-compact quasi-separated algebraic
spaces.  If `U` and `Y` satisfy W.A. (Definition 5.3), so does `X`.  The standard W.A. part is
`satisfiesStandardWA_of_isElementaryDistinguishedSquare`
(`FourierMukai/WeakApproximability/AlgebraicSpace/StandardWA.lean`).

Source statement: Consider an elementary distinguished square $j\colon U\to X$ and $f\colon Y\to X$
of quasi-compact quasi-separated algebraic spaces (here $j$ is an open immersion, see
\cite[\href{https://stacks.math.columbia.edu/tag/08GM}{Tag 08GM}]{StacksProject}) If $U$ and $Y$
satisfy (resp.\ standard) W.A., then so does $X$. -/
@[paper LP26 "prop:A8" "(W.A.)"]
theorem satisfiesWA_of_isElementaryDistinguishedSquare
    {X : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V)
    (hU : SatisfiesWA (edsOpen B S hS hsq)) (hY : SatisfiesWA (edsEtale B S hS hsq)) :
    SatisfiesWA X := by
  intro W hW hWc
  let j := edsOpenHom B S hS hsq
  have hj : IsOpenImmersion B S hS j.hom := hsq.isOpenSubspace.2
  have hjqc : IsQuasiCompact B S hS j.hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ X.2 hXqs hUqc j.hom
  let T := (Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 j.hom))ᶜ
  -- the recollement (GL26 Lemma A.4)
  have hR := exists_recollement_dqcZ_of_isOpenImmersion
    hZ hXqc hXqs j hj hjqc W hW hWc
  let R := hR.choose
  -- the left term
  have hUW : IsWeaklyApproximable.{u}
      (DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) :=
    hU _ (hW.preimage (continuous_pointsMap B S hS j.hom))
      (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact j hUqc hXqs W hW hWc)
  -- the right term, through the equivalence of GL26 Lemma A.6
  have hUqc' : IsQuasiCompactSpace B S hS (edsOpen B S hS hsq).1 := hUqc
  have hT : IsClosed T :=
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj).isOpen_range.isClosed_compl
  have hWT : IsClosed (W ∩ T) := hW.inter hT
  have hWTc : _root_.IsCompact (W ∩ T)ᶜ := by
    rw [Set.compl_inter, compl_compl]
    have := compactSpace_points_of_isQuasiCompactSpace B S hS (edsOpen B S hS hsq).2 hUqc'
    exact hWc.union (isCompact_range (continuous_pointsMap B S hS j.hom))
  have hVW : IsWeaklyApproximable.{u} (DqcZ (edsEtale B S hS hsq) (edsW hsq (W ∩ T))) :=
    hY _ (hWT.preimage (continuous_pointsMap B S hS (edsEtaleHom B S hS hsq).hom))
      (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact (edsEtaleHom B S hS hsq)
        hVqc hXqs (W ∩ T) hWT hWTc)
  have hA6 := isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
      hsq hZ hXqs hVqc hVqs
    (W ∩ T) hWT Set.inter_subset_right
  let adj := edsAdj hsq hZ hXqs hVqc hVqs (W ∩ T) hWT
  have := hA6.1
  have := hA6.2.1
  let e := adj.toEquivalence
  let : e.functor.CommShift ℤ := instCommShiftPullZ (edsEtaleHom B S hS hsq) (W ∩ T)
  let : e.inverse.CommShift ℤ := instCommShiftPushZ (edsEtaleHom B S hS hsq) (W ∩ T)
    (isQuasiCompact_edsEtaleMap hsq hZ hXqs hVqc)
    (isQuasiSeparated_edsEtaleMap hsq hZ hVqs) hWT
  have : e.functor.IsTriangulated := pullZ_isTriangulated (edsEtaleHom B S hS hsq) (W ∩ T)
  have : e.inverse.IsTriangulated := pushZ_isTriangulated (edsEtaleHom B S hS hsq) (W ∩ T)
    (isQuasiCompact_edsEtaleMap hsq hZ hXqs hVqc)
    (isQuasiSeparated_edsEtaleMap hsq hZ hVqs) hWT
  have : e.functor.Additive := Functor.IsTriangulated.instAdditive _
  have hTW : IsWeaklyApproximable.{u} (DqcZ X (W ∩ T)) :=
    (isWeaklyApproximable_iff_of_equivalence e).2 hVW
  -- the middle term: a compact generator with eventually vanishing self-extensions
  have hgen := exists_perfect_compact_generator X hXqc hZ hXqs W hW hWc
  let G' := hgen.choose
  have hG'c : IsCompactObject.{u} G' := hgen.choose_spec.2.1
  have hG'g : IsZeroDetecting G' := hgen.choose_spec.2.2
  have hvan := exists_hom_shift_eq_zero_of_isCompactObject_dqcZ
    hZ X hXqc hXqs W hW hWc G' hG'c
  -- LP26 Theorem 1.1
  have : LocallySmall.{u} (DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) :=
    locallySmall_dqcZ _ _
  have : LocallySmall.{u} (DqcZ X W) := locallySmall_dqcZ X W
  have : LocallySmall.{u} (DqcZ X (W ∩ T)) := locallySmall_dqcZ X (W ∩ T)
  have : HasCoproducts.{u} (DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) :=
    hasCoproducts _ _ (hW.preimage (continuous_pointsMap B S hS j.hom))
  have : HasCoproducts.{u} (DqcZ X W) := hasCoproducts X W hW
  have : HasCoproducts.{u} (DqcZ X (W ∩ T)) := hasCoproducts X (W ∩ T) hWT
  refine (isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement_univ.{u} R hUW hTW G'
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G').1 hG'c) hG'g).2 ?_
  obtain ⟨N, hN⟩ := hvan
  exact ⟨N + 1, fun n hn f => hN n (by omega) f⟩

end Proposition

/-! ### Non-vacuity -/

section NonVacuity

/-- A pretriangulated category all of whose objects are zero is weakly approximable, for every
coproduct universe `w` (it is equivalent to `ZeroSubcategory C`,
`WeakApproximability.ZeroSubcategory.isWeaklyApproximable`). -/
theorem isWeaklyApproximable_of_forall_isZero.{w, v', u'} {C : Type u'} [Category.{v'} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (h : ∀ X : C, IsZero X) : IsWeaklyApproximable.{w} C := by
  let F := (zeroObjects C).ι
  have : F.EssSurj := ⟨fun X => ⟨⟨X, h X⟩, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := { }
  let e := F.asEquivalence
  let : e.functor.CommShift ℤ := (inferInstance : F.CommShift ℤ)
  have : e.functor.IsTriangulated := (inferInstance : F.IsTriangulated)
  have : e.functor.Additive := (inferInstance : F.Additive)
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  exact (isWeaklyApproximable_iff_of_equivalence e).1
    (ZeroSubcategory.isWeaklyApproximable C)

/-- **An algebraic space with no points satisfies W.A.** (Definition 5.3): every `D_{qc,T}` is
zero, its objects having cohomology sheaves with empty support (Stacks 04K5). -/
theorem satisfiesWA_of_isEmpty (Y : AlgebraicSpaces B S hS)
    (h : IsEmpty (points B S hS Y.1)) : SatisfiesWA Y := fun T _ _ =>
  isWeaklyApproximable_of_forall_isZero fun E => by
    refine IsZero.of_full_of_faithful_of_isZero (ιZ Y T) E ?_
    have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E.obj.obj) := fun i =>
      ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) Y _).1
        (Set.eq_empty_of_isEmpty _)
    have : E.obj.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ => hH i
    have : E.obj.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ => hH i
    exact DerivedCategory.TStructure.t.isZero E.obj.obj 0 1

/-- The open subspace of an algebraic space with no points (the open subspace of `∅ ⊆ |X₀|`). -/
def emptySubspace (X₀ : AlgebraicSpaces B S hS) :
    {G : Subfunctor X₀.1 // IsOpenSubspace B S hS G} :=
  (openSubspacesOrderIso B S hS X₀.1 X₀.2).symm ⟨∅, isOpen_empty⟩

/-- The algebraic space with no points: the open subspace of `∅ ⊆ |X₀|`. -/
def emptySpace (X₀ : AlgebraicSpaces B S hS) : AlgebraicSpaces B S hS :=
  ⟨(emptySubspace X₀).1.toFunctor, (emptySubspace X₀).2.1⟩

theorem isEmpty_points_emptySpace (X₀ : AlgebraicSpaces B S hS) :
    IsEmpty (points B S hS (emptySpace X₀).1) := by
  have h : Set.range (pointsMap B S hS (emptySubspace X₀).1.toFunctor (emptySubspace X₀).1.ι) =
      ∅ := by
    rw [emptySubspace, ← openSubspacesOrderIso_apply B S hS X₀.1 X₀.2, OrderIso.apply_symm_apply]
  exact ⟨fun p => (Set.eq_empty_iff_forall_notMem.1 h) _ ⟨p, rfl⟩⟩

end NonVacuity

end FourierMukai.WeakApproximability
