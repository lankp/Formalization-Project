/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Tags.Attribute
import FourierMukai.WeakApproximability.AlgebraicSpace.Approximable
import FourierMukai.WeakApproximability.Gluing
import FourierMukai.WeakApproximability.GluedPreferredClass
import FourierMukai.WeakApproximability.SumUniversePreferred
import FourierMukai.WeakApproximability.TStructureExt

/-!
# LP26 Proposition 5.8 and Corollary 1.2, standard W.A., over algebraic spaces

Lank–Pauwels, *Gluing weak approximability along recollements* (LP26):

* **Proposition 5.8** (`prop:A8`), the "resp. standard" clause: for an elementary distinguished
  square `(U ⊆ X, f : Y ⟶ X)` of quasi-compact quasi-separated algebraic spaces, if `U` and `Y`
  satisfy standard W.A. (Definition 5.3, `def:wa_spaces`), so does `X`;
* **Corollary 1.2** (`cor:weak_approx_spaces`) in the form of standard W.A.: a quasi-compact
  quasi-separated algebraic space satisfies standard W.A.

## Main results

* `satisfiesStandardWA_of_isElementaryDistinguishedSquare`: **Proposition 5.8**, standard W.A. part,
  over algebraic spaces.
* `satisfiesStandardWA_of_isEmpty`,
  `satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity`: non-vacuity.
* `isLE_derivedAssociated_iff`, `satisfiesStandardWA_space`: the affine base case with the standard
  `t`-structure.  The weak approximation data of the module model
  (`Affine.exists_paperWeakApproximationData_of_fg`) have the standard `t`-structure of
  `D_{V(I)}(A-Mod)`; the comparison `Φ : D(R) ⥤ D(𝒪_{Spec R})` (Stacks 06Z0) is `t`-exact and
  reflects the aisles (`Hⁱ(Φ M) ≅ Hⁱ(M)^~`, and `M ↦ M^~` reflects zero objects because `Φ` is
  fully faithful), so the transported `t`-structure on `D_{qc,V(I)}(Spec R)` is the standard one.
* `satisfiesWA_of_qcqs`, `satisfiesPaperWA_dqc_of_qcqs`: **Corollary 1.2**, first and second claim,
  deduced from standard W.A. (Remark 5.4).
* `satisfiesStandardWA_of_iso`, `satisfiesStandardWA_of_qcqs`,
  `satisfiesStandardWA_of_qcqs_nonVacuity`: **Corollary 1.2**, standard W.A., by the induction
  principle Stacks 09IT; non-vacuity at an affine `h_{T₀}` with a point (`Spec ℤ`,
  `exists_site_intObject_isAffine_nonempty`).

## Proof

Fix `S` closed with quasi-compact complement and the recollement
`D_{qc,|U| ∩ S}(U) → D_{qc,S}(X) → D_{qc,S ∩ T}(X)` of GL26 Lemma A.4
(`exists_recollement_dqcZ_of_isOpenImmersion`), with
`i^* = Lj^*`, `i_* = Rj_*`, `j_! = ` the inclusion.

* The standard `t`-structures of `D_Z` and `D_U` are in the preferred classes
  (`inPreferredClass_of_paperData_univ`): on `D_Z` because `U` satisfies standard W.A., on `D_U`
  by the `t`-exact equivalence `Lf^*` (GL26 Lemma A.6,
  `isIso_edsAdj_unit_counit_and_preserves_isLE_isGE`) and standard W.A. of `Y`.
* So the glued `t`-structure `D_gl` of the two is in the preferred class of `D_{qc,S}(X)`
  (`inPreferredClass_gluedTStructure`), with the compact generator `G'` of `D_{qc,S}(X)` (Stacks
  0AEC, 0AED) and LP26 Lemma 5.6 (`exists_hom_shift_eq_zero_of_isCompactObject_dqcZ`).
* By LP26 Lemma 5.7 (`push_of_isOpenImmersion`) there is `r ≥ 0` with
  `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`.  The gluing triangle `j_! j^* E → E → i_* i^* E →` gives
  `D_gl^{≤ 0} ⊆ D^{≤ r}` and, rotated, `D^{≤ 0} ⊆ D_gl^{≤ r + 1}`.
* So the glued and the standard `t`-structures are equivalent, the standard one is in the preferred
  class, and [Burke/Neeman/Pauwels:2023, Lemma 3.7] (`exists_paperData_of_inPreferredClass`) gives
  the weak approximation data.

The gluing triangle used is the first triangle of `RelativeWeakApprox.Recollement`, with the roles
of LP26 Proposition 5.8: `D_U = D_{qc,S ∩ T}(X)` with `j_!` the inclusion.

## Rendering

* As in `FourierMukai/WeakApproximability/AlgebraicSpace/Basic.lean`: `SatisfiesStandardWA`
  (Definition 5.3) with `SumUniverse.PaperWeakApproximationData.{u}` (coproducts over `Type u`),
  elementary distinguished squares in AxiomMath's sense, "quasi-compact quasi-separated" as six
  hypotheses.
* Neeman's equivalence of `t`-structures is `Spaces.AppendixA.TStructureEquivalent`.
* The glued `t`-structure is `RelativeWeakApprox.Recollement.gluedTStructure`.

## Assumptions

The AxiomMath theorems used by `satisfiesWA_of_isElementaryDistinguishedSquare` and by Lemma 5.7
(`push_of_isOpenImmersion`); for Corollary 1.2 also
`AlgebraicGeometry.Space.qcqs_induction_on_enlargement` (Stacks 09IT) and
`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset` (Stacks 08GM).
Stacks 09SR is AxiomMath's theorem.  No new tagged input; nothing else.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeWeakApprox

namespace RelativeFM.Spaces.LP26

namespace GluedPreferred

/-! ### Transport of data along an equivalence, keeping track of the `t`-structure -/

/-- Weak approximation data on `D` give weak approximation data on `C` along a triangulated
equivalence `e : C ≌ D` (across Hom universes), whose `t`-structure is `X ∈ C^{≤ n}` iff
`e X ∈ D^{≤ n}` (`SumUniverse.PaperWeakApproximationData.transport` along `e⁻¹`). -/
theorem exists_paperData_of_equivalence.{w', vC', vD', uC', uD'} {C : Type uC'} {D : Type uD'}
    [Category.{vC'} C] [Category.{vD'} D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (e : C ≌ D) [e.functor.Additive]
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (W : SumUniverse.PaperWeakApproximationData.{w'} D) :
    ∃ W' : SumUniverse.PaperWeakApproximationData.{w'} C,
      ∀ (n : ℤ) (X : C), W'.t.le n X ↔ W.t.le n (e.functor.obj X) := by
  have : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  let : e.symm.functor.CommShift ℤ := inferInstanceAs (e.inverse.CommShift ℤ)
  let : e.symm.inverse.CommShift ℤ := inferInstanceAs (e.functor.CommShift ℤ)
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  have : e.symm.functor.IsTriangulated := inferInstanceAs e.inverse.IsTriangulated
  exact ⟨W.transport e.symm, fun _ _ => Iff.rfl⟩

/-! ### Zero categories -/

/-- In a pretriangulated category all of whose objects are zero, **every** `t`-structure carries
weak approximation data (for every coproduct universe `w`). -/
theorem exists_paperData_eq_of_forall_isZero.{w', v', u'} {C : Type u'} [Category.{v'} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (h : ∀ X : C, IsZero X) (t : TStructure C) :
    ∃ W : SumUniverse.PaperWeakApproximationData.{w'} C, W.t = t := by
  obtain ⟨W₀⟩ := satisfiesPaperWA_of_forall_isZero.{w'} h
  refine ⟨{ W₀ with
    t := t
    G_mem_le := (t.le_iff_isLE _ _).2 (t.isLE_of_isZero (h _) _)
    hom_vanishing := fun {Y} _ f => (h Y).eq_of_tgt f 0
    exists_triangle := fun F _ => by
      obtain ⟨E, D', f, g, k, hT, hE, -⟩ := W₀.exists_triangle F
        ((W₀.t.le_iff_isLE _ _).2 (W₀.t.isLE_of_isZero (h F) 0))
      exact ⟨E, D', f, g, k, hT, hE, (t.le_iff_isLE _ _).2 (t.isLE_of_isZero (h D') _)⟩ }, rfl⟩

end GluedPreferred

/-! ### Proposition 5.8, standard W.A. part -/

universe u

open AlgebraicGeometry AlgebraicGeometry.Space

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open Supported RelativeFM.Spaces.AppendixA

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An algebraic space with no points satisfies standard W.A.** (Definition 5.3): every
`D_{qc,T}` is zero (Stacks 04K5), and in a zero category every `t`-structure, in particular the
standard one, carries weak approximation data. -/
theorem satisfiesStandardWA_of_isEmpty
    (Y : AlgebraicSpaces B S hS) [(QcohDerived B S hS Y).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (h : IsEmpty (points B S hS Y.1)) : SatisfiesStandardWA Y := fun T _ _ =>
  GluedPreferred.exists_paperData_eq_of_forall_isZero (fun E => by
    refine IsZero.of_full_of_faithful_of_isZero (ιZ Y T) E ?_
    have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E.obj.obj) := fun i =>
      ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) Y _).1
        (Set.eq_empty_of_isEmpty _)
    have : E.obj.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ => hH i
    have : E.obj.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ => hH i
    exact DerivedCategory.TStructure.t.isZero E.obj.obj 0 1) _

section Proposition

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

set_option maxHeartbeats 1000000 in
-- The elaboration of the instance terms is slow.
/-- **Proposition 5.8** (`prop:A8`), standard W.A. part, over algebraic spaces.  Let
`(U ⊆ X, f : Y ⟶ X)` be an elementary distinguished square (Stacks 08GM) of quasi-compact
quasi-separated algebraic spaces.  If `U` and `Y` satisfy standard W.A. (Definition 5.3), so does
`X`: for every closed `S ⊆ |X|` with quasi-compact complement there are weak approximation data
on `D_{qc,S}(X)` whose `t`-structure is the standard one.

Hypotheses as in `satisfiesWA_of_isElementaryDistinguishedSquare` (the W.A. part).  Proof: module
docstring. -/
@[paper LP26 "prop:A8" "(standard W.A.)"]
theorem satisfiesStandardWA_of_isElementaryDistinguishedSquare
    {X : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    [∀ Y : AlgebraicSpaces B S hS, (QcohDerived B S hS Y).IsTriangulated]
    [∀ (Y : AlgebraicSpaces B S hS) T,
      ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (hZ : B.Contains (⊤_ Scheme.{u}))
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V)
    (hU : SatisfiesStandardWA (edsOpen B S hS hsq))
    (hY : SatisfiesStandardWA (edsEtale B S hS hsq)) :
    SatisfiesStandardWA X := by
  intro W hW hWc
  let j := edsOpenHom B S hS hsq
  have hj : IsOpenImmersion B S hS j.hom := hsq.isOpenSubspace.2
  have hjqc : IsQuasiCompact B S hS j.hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) hZ X.2 hXqs hUqc j.hom
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  let T := (Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 j.hom))ᶜ
  -- the recollement (GL26 Lemma A.4)
  have hR := exists_recollement_dqcZ_of_isOpenImmersion
    hZ hXqc hXqs j hj hjqc W hW hWc
  let R := hR.choose
  obtain ⟨⟨eL⟩, ⟨eS⟩, ⟨eJ⟩⟩ := hR.choose_spec
  -- the left term: the standard `t`-structure carries weak approximation data
  have hWU : IsClosed (pointsMap B S hS _ j.hom ⁻¹' W) :=
    hW.preimage (continuous_pointsMap B S hS j.hom)
  obtain ⟨WZ, hWZ⟩ := hU _ hWU (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact j
    hUqc hXqs W hW hWc)
  -- the right term, through the `t`-exact equivalence of GL26 Lemma A.6
  have hUqc' : IsQuasiCompactSpace B S hS (edsOpen B S hS hsq).1 := hUqc
  have hT : IsClosed T :=
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj).isOpen_range.isClosed_compl
  have hWT : IsClosed (W ∩ T) := hW.inter hT
  have hWTc : _root_.IsCompact (W ∩ T)ᶜ := by
    rw [Set.compl_inter, compl_compl]
    have := compactSpace_points_of_isQuasiCompactSpace B S hS (edsOpen B S hS hsq).2 hUqc'
    exact hWc.union (isCompact_range (continuous_pointsMap B S hS j.hom))
  obtain ⟨WY, hWY⟩ := hY _ (hWT.preimage (continuous_pointsMap B S hS (edsEtaleHom B S hS hsq).hom))
    (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact (edsEtaleHom B S hS hsq)
      hVqc hXqs (W ∩ T) hWT hWTc)
  have hA6 := isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
      hsq hZ hXqs hVqc hVqs
    (W ∩ T) hWT Set.inter_subset_right
  let adj := edsAdj hsq hZ hXqs hVqc hVqs (W ∩ T) hWT
  have := hA6.1
  have := hA6.2.1
  let e := adj.toEquivalence
  let : e.functor.CommShift ℤ := pullZ_commShift (edsEtaleHom B S hS hsq) (W ∩ T)
  let : e.inverse.CommShift ℤ := pushZ_commShift (edsEtaleHom B S hS hsq) (W ∩ T)
    (isQuasiCompact_edsEtaleMap hsq hZ hXqs hVqc)
    (isQuasiSeparated_edsEtaleMap hsq hZ hVqs) hWT
  have : e.functor.IsTriangulated := pullZ_isTriangulated (edsEtaleHom B S hS hsq) (W ∩ T)
  have : e.inverse.IsTriangulated := pushZ_isTriangulated (edsEtaleHom B S hS hsq) (W ∩ T)
    (isQuasiCompact_edsEtaleMap hsq hZ hXqs hVqc)
    (isQuasiSeparated_edsEtaleMap hsq hZ hVqs) hWT
  have : e.functor.Additive := Functor.IsTriangulated.instAdditive _
  have : e.inverse.Additive := Functor.IsTriangulated.instAdditive _
  obtain ⟨WU, hWUle⟩ := GluedPreferred.exists_paperData_of_equivalence e WY
  have hWUt : WU.t = standardTStructure X (W ∩ T) := by
    apply RelativeWeakApprox.TStructure.ext_le_zero
    funext M
    apply propext
    rw [hWUle, hWY]
    change (standardTStructure (edsEtale B S hS hsq) (edsW hsq (W ∩ T))).le 0
      ((pullZ (edsEtaleHom B S hS hsq) (W ∩ T)).obj M) ↔ _
    constructor
    · intro hM
      rw [TStructure.le_iff_isLE] at hM
      have h' := (hA6.2.2.2 _ 0).1 hM
      exact ((standardTStructure X (W ∩ T)).le 0).prop_of_iso (asIso (adj.unit.app M)).symm
        (((standardTStructure X (W ∩ T)).le_iff_isLE _ _).2 h')
    · intro hM
      rw [TStructure.le_iff_isLE] at hM ⊢
      exact (hA6.2.2.1 M 0).1 hM
  -- the middle term: a compact generator with eventually vanishing self-extensions
  have hgen := exists_perfect_compact_generator X hXqc hZ hXqs W hW hWc
  let G' := hgen.choose
  have hG'c : IsCompactObject.{u} G' := hgen.choose_spec.2.1
  have hG'g : IsPaperGenerator G' := hgen.choose_spec.2.2
  obtain ⟨N, hN⟩ := exists_hom_shift_eq_zero_of_isCompactObject_dqcZ
    hZ X hXqc hXqs W hW hWc G'
    hG'c
  have : LocallySmall.{u} (DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) :=
    locallySmall_dqcZ _ _
  have : LocallySmall.{u} (DqcZ X W) := locallySmall_dqcZ X W
  have : LocallySmall.{u} (DqcZ X (W ∩ T)) := locallySmall_dqcZ X (W ∩ T)
  have : HasCoproducts.{u} (DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) :=
    hasCoproducts _ _ hWU
  have : HasCoproducts.{u} (DqcZ X W) := hasCoproducts X W hW
  have : HasCoproducts.{u} (DqcZ X (W ∩ T)) := hasCoproducts X (W ∩ T) hWT
  -- abbreviations
  let tD := standardTStructure X W
  let tZ := standardTStructure (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)
  let tU := standardTStructure X (W ∩ T)
  -- the standard `t`-structures of the outer terms are in the preferred classes
  have htZ : SumUniverse.InPreferredClass.{u} tZ := by
    have h := inPreferredClass_of_paperData_univ WZ
    rwa [hWZ] at h
  have htU : SumUniverse.InPreferredClass.{u} tU := by
    have h := inPreferredClass_of_paperData_univ WU
    rwa [hWUt] at h
  -- so is the glued `t`-structure
  have hG'c' := (Stacks.isCompactObject_iff_sumUniverse_isCompactAb G').1 hG'c
  have hvan : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
    ⟨N + 1, fun n hn f => hN n (by omega) f⟩
  have hgl := inPreferredClass_gluedTStructure.{u} R ⟨WZ⟩ ⟨WU⟩ G' hG'c' hG'g hvan htZ htU
  -- Lemma 5.7: `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}(X)`
  obtain ⟨r, hr1, hrb⟩ := (push_of_isOpenImmersion j hj hjqc hXqc).2.2.1
  -- `i_* = Rj_*` raises the degree by at most `r`
  have hL : ∀ (M : DqcZ (edsOpen B S hS hsq) (pointsMap B S hS _ j.hom ⁻¹' W)) (n : ℤ),
      tZ.le n M → tD.le (n + r) (R.iLower.obj M) := fun M n hM =>
    standardTStructure_le_iLower_of_le j W R hrb eL n M hM
  -- `j_!` is the inclusion: it preserves and reflects the standard aisles
  have hJ : ∀ (M : DqcZ X (W ∩ T)) (n : ℤ), tD.le n (R.jShriek.obj M) ↔ tU.le n M := fun M n =>
    standardTStructure_le_jShriek_iff j W R eJ n M
  -- `i^* = Lj^*` preserves the standard aisles (`j` is étale)
  have hI : ∀ (E : DqcZ X W) (n : ℤ), tD.le n E → tZ.le n (R.iStar.obj E) := fun E n hE =>
    standardTStructure_le_iStar_of_le j W R hj eS n E hE
  -- the glued aisle lies in `D^{≤ r}`
  have h₁ : (R.gluedTStructure tZ tU).le 0 ≤ tD.le r := by
    rintro E ⟨hi, hj⟩
    have h1 : tD.le r (R.jShriek.obj (R.jStar.obj E)) :=
      tD.le_monotone hr1 _ ((hJ _ 0).2 hj)
    have h3 : tD.le r (R.iLower.obj (R.iStar.obj E)) :=
      tD.le_monotone (by omega) _ (hL _ 0 hi)
    exact (tD.le_iff_isLE _ _).2 (tD.isLE₂ _ (R.first_distinguished E) _
      ((tD.le_iff_isLE _ _).1 h1) ((tD.le_iff_isLE _ _).1 h3))
  -- `D^{≤ 0}` lies in the glued aisle of degree `r + 1`
  have h₂ : tD.le 0 ≤ (R.gluedTStructure tZ tU).le (r + 1) := by
    intro E hE
    have hi := hI E 0 hE
    refine ⟨tZ.le_monotone (by omega) _ hi, ?_⟩
    have h3 : tD.le (r + 1) ((R.iLower.obj (R.iStar.obj E))⟦(-1 : ℤ)⟧) :=
      tD.le_shift (0 + r) (-1) (r + 1) (by omega) (R.iLower.obj (R.iStar.obj E)) (hL _ 0 hi)
    have h2 := tD.isLE₂ _ (inv_rot_of_distTriang _ (R.first_distinguished E))
      (r + 1) ((tD.le_iff_isLE _ _).1 h3)
      ((tD.le_iff_isLE _ _).1 (tD.le_monotone (by omega) _ hE))
    exact (hJ _ _).1 ((tD.le_iff_isLE _ _).2 h2)
  -- hence the two are equivalent, and the standard `t`-structure is in the preferred class
  have hequiv : TStructureEquivalent (R.gluedTStructure tZ tU) tD :=
    ⟨r + 1, by omega, fun E hE => by
      have h := shift_aisle_inclusion h₁ (r + 1)
      exact tD.le_monotone (by omega) _ (h E (by simpa using hE)), h₂⟩
  have hstd := inPreferredClass_of_tStructureEquivalent hgl (tStructureEquivalent_symm hequiv)
  -- [Burke/Neeman/Pauwels:2023, Lemma 3.7]
  exact exists_paperData_of_inPreferredClass
    ((Stacks.satisfiesPaperWA_iff_hom_shift_eq_zero_of_recollement_univ.{u} R ⟨WZ⟩ ⟨WU⟩ G' hG'c'
      hG'g).2 hvan) hstd

end Proposition

/-! ### Non-vacuity -/

section NonVacuity

/-- **Non-vacuity of `satisfiesStandardWA_of_isElementaryDistinguishedSquare`**: as for
`satisfiesWA_of_isElementaryDistinguishedSquare_nonVacuity`, the square `(⊤ ⊆ X, ⊤.ι)` on the empty
open subspace `X` of a quasi-separated `X₀` meets every hypothesis, its open and étale parts
satisfying standard W.A. (`satisfiesStandardWA_of_isEmpty`). -/
theorem satisfiesStandardWA_of_isElementaryDistinguishedSquare_nonVacuity
    [∀ Y : AlgebraicSpaces B S hS, (QcohDerived B S hS Y).IsTriangulated]
    [∀ (Y : AlgebraicSpaces B S hS) T, ObjectProperty.IsTriangulated
      (CohomologySupportedOn B S hS Y.1 Y.2 T)]
    (hZ : B.Contains (⊤_ Scheme.{u})) (X₀ : AlgebraicSpaces B S hS)
    (hX₀qs : IsAbsolutelyQuasiSeparated B S hS hZ X₀.1) :
    ∃ (X : AlgebraicSpaces B S hS) (hsq : IsElementaryDistinguishedSquare B S hS X.2
        (⊤ : Subfunctor X.1) (⊤ : Subfunctor X.1).ι),
      IsQuasiCompactSpace B S hS X.1 ∧ IsAbsolutelyQuasiSeparated B S hS hZ X.1 ∧
      IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (⊤ : Subfunctor X.1).toFunctor ∧
      SatisfiesStandardWA (edsOpen B S hS hsq) ∧ SatisfiesStandardWA (edsEtale B S hS hsq) := by
  let X := emptySpace X₀
  have hXe := isEmpty_points_emptySpace X₀
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X₀.2 (emptySubspace
      X₀).2 (by
      have hr : Set.range (pointsMap B S hS (emptySubspace X₀).1.toFunctor
          (emptySubspace X₀).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hXe.elim p
      rw [hr]
      exact isCompact_empty)
  have hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ X.2 hX₀qs
      (isQuasiSeparated_of_mono' (emptySubspace X₀).1.ι)
  have hsq := (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top B S hS) X.2
    (isOpenSubspace_top X.2)
  have e : (⊤ : Subfunctor X.1).toFunctor ≅ X.1 := asIso (⊤ : Subfunctor X.1).ι
  have hTe : IsEmpty (points B S hS (⊤ : Subfunctor X.1).toFunctor) :=
    (pointsMap B S hS _ (⊤ : Subfunctor X.1).ι).isEmpty
  refine ⟨X, hsq, hXqc, hXqs, IsQuasiCompactSpace.of_iso B S hS hXqc e.symm,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hsq.isAlgebraicSpace hXqs
      (isQuasiSeparated_of_mono' (⊤ : Subfunctor X.1).ι),
    satisfiesStandardWA_of_isEmpty _ hTe, satisfiesStandardWA_of_isEmpty _ hTe⟩

end NonVacuity

/-! ### Corollary 1.2, standard W.A. -/

/-- **Weak approximation data descend to a smaller coproduct universe with the same
`t`-structure** (the construction of `UniverseDescent.satisfiesPaperWA_of_max`, which keeps the
generator, the `t`-structure and the bound). -/
theorem exists_paperData_of_max.{w, v, v', u'} {C : Type u'} [Category.{v} C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (W : SumUniverse.PaperWeakApproximationData.{max w v'} C) :
    ∃ W' : SumUniverse.PaperWeakApproximationData.{w} C, W'.t = W.t :=
  ⟨{ G := W.G
     t := W.t
     A := W.A
     A_pos := W.A_pos
     G_compact := UniverseDescent.isCompactAb_of_max W.G_compact
     G_paperGenerates := W.G_paperGenerates
     G_mem_le := W.G_mem_le
     hom_vanishing := W.hom_vanishing
     exists_triangle := fun F hF => by
       obtain ⟨E, D, f, g, k, hT, hE, hD⟩ := W.exists_triangle F hF
       exact ⟨E, D, f, g, k, hT, UniverseDescent.envelope_le.{w} _ _ _ _ hE, hD⟩ }, rfl⟩

set_option maxHeartbeats 1000000 in
-- The elaboration of the instance terms is slow.
/-- **From `DqcSupported X T` to `D_{qc,T}(X)`, with the standard `t`-structure and `Type u`-indexed
direct sums**: weak approximation data on the full subcategory `DqcSupported X T` of `D(𝒪_X)`
whose `t`-structure is the standard one (`Y ∈ t^{≤ 0}` iff `Y ∈ D^{≤ 0}(𝒪_X)`), for direct sums
indexed by the Hom universe `Type (u + 1)`, give weak approximation data on `D_{qc,T}(X)` with the
standard `t`-structure for `Type u`-indexed direct sums (along `toDqcSupported`, then
`exists_paperData_of_max` with Stacks 079Q and 08F3). -/
theorem exists_paperData_dqcZ_standard
    (X : AlgebraicSpaces B S hS)
    [(QcohDerived B S hS X).IsTriangulated] (T : Set (points B S hS X.1))
    [ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS X.1 X.2 T)]
    [(DqcSupported X T).IsTriangulated] (hT : IsClosed T)
    (W : SumUniverse.PaperWeakApproximationData.{u + 1} (DqcSupported X T).FullSubcategory)
    (hW : ∀ Y : (DqcSupported X T).FullSubcategory,
      W.t.le 0 Y ↔
        (DerivedCategory.TStructure.t (C := Space.Modules.{u, u} B S hS X.1 X.2)).le 0 Y.obj) :
    ∃ W' : SumUniverse.PaperWeakApproximationData.{u} (DqcZ X T),
      W'.t = standardTStructure X T := by
  let e := (toDqcSupported X T).asEquivalence
  let : e.functor.CommShift ℤ := (inferInstance : (toDqcSupported X T).CommShift ℤ)
  have : e.functor.IsTriangulated := (inferInstance : (toDqcSupported X T).IsTriangulated)
  have : e.functor.Additive := ⟨fun {E F f g} => by
    ext
    exact (ιZ X T).map_add⟩
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  have : ∀ n : ℤ, (shiftFunctor (DqcSupported X T).FullSubcategory n).Additive :=
    fun n => inferInstance
  obtain ⟨W₁, hW₁⟩ := GluedPreferred.exists_paperData_of_equivalence e W
  have : LocallySmall.{u} (DqcZ X T) := locallySmall_dqcZ _ _
  have : HasCoproducts.{u} (DqcZ X T) := hasCoproducts _ _ hT
  obtain ⟨W', hW'⟩ := exists_paperData_of_max.{u, u + 1, u + 1, u + 1} W₁
  refine ⟨W', hW'.trans ?_⟩
  apply RelativeWeakApprox.TStructure.ext_le_zero
  funext Y
  apply propext
  rw [hW₁]
  change W.t.le 0 ((toDqcSupported X T).obj Y) ↔ _
  rw [hW, standardTStructure_le_iff_ιZ]
  all_goals exact Iff.rfl

section AffineBase

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The associated module `M ↦ M^~` reflects zero objects, from Stacks 06Z0: `Φ` is fully
faithful, `Φ(M[0]) ≅ M^~[0]` and `M ≅ H⁰(M[0])`. -/
theorem isZero_associated_iff
    [PreservesFiniteLimits (Affine.associated U)]
    (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    IsZero ((Affine.associated U).obj N) ↔ IsZero N := by
  refine ⟨fun h => ?_, fun h => (Affine.associated U).map_isZero h⟩
  have := Affine.full_derivedAssociated U
  have := Affine.faithful_derivedAssociated U
  have h₁ : IsZero ((Affine.derivedAssociated U).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
        0).obj N)) :=
    (Functor.map_isZero (DerivedCategory.singleFunctor _ 0) h).of_iso
      (((Affine.associated U).mapDerivedCategorySingleFunctor 0).app N)
  have h₂ := IsZero.of_full_of_faithful_of_isZero (Affine.derivedAssociated U) _ h₁
  exact ((DerivedCategory.homologyFunctor _ 0).map_isZero h₂).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N).symm

/-- **`Φ : D(R) ⥤ D(𝒪_{h_U})` is `t`-exact for the standard `t`-structures, and reflects them**:
`Φ(M) ∈ D^{≤ n}` iff `M ∈ D^{≤ n}` (`Hⁱ(Φ M) ≅ Hⁱ(M)^~`, and `M ↦ M^~` reflects zero objects).
This identifies the `t`-structure of the affine base case with the standard one. -/
theorem isLE_derivedAssociated_iff
    [PreservesFiniteLimits (Affine.associated U)]
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) (n : ℤ) :
    ((Affine.derivedAssociated U).obj M).IsLE n ↔ M.IsLE n := by
  rw [DerivedCategory.isLE_iff, DerivedCategory.isLE_iff]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  exact ((Affine.homologyIso U M i).isZero_iff).trans (isZero_associated_iff U _)

/-- An object `Y` of `D_{qc,V(I)}(h_U)` is in `D^{≤ 0}` if and only if the object of `D_{V(I)}(R)`
corresponding to it under `Affine.supportedComparison` is. -/
theorem le_zero_inverse_supportedComparison_iff
    [PreservesFiniteLimits (Affine.associated U)]
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (hI : I.FG)
    [(Affine.supportedComparison U I hI).IsEquivalence]
    (Y : (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)).FullSubcategory) :
    DerivedCategory.TStructure.t.le 0
        ((Affine.supportedComparison U I hI).asEquivalence.inverse.obj Y).obj ↔
      DerivedCategory.TStructure.t.le 0 Y.obj := by
  let e := (Affine.supportedComparison U I hI).asEquivalence
  let φ : (Affine.derivedAssociated U).obj (e.inverse.obj Y).obj ≅ Y.obj :=
    (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)).ι.mapIso (e.counitIso.app _)
  exact (DerivedCategory.TStructure.t.le_iff_isLE _ _).trans
    ((isLE_derivedAssociated_iff U _ 0).symm.trans
      ((DerivedCategory.TStructure.t.le_iff_isLE _ _).symm.trans
        ((DerivedCategory.TStructure.t.le 0).prop_iff_of_iso φ)))

set_option synthInstance.maxHeartbeats 400000 in
-- The instance problems of the affine comparison are deep.
set_option maxHeartbeats 1000000 in
-- The elaboration of the instance terms is slow.
/-- **Corollary 1.2** (`cor:weak_approx_spaces`), affine base case, **standard W.A.** (Definition
5.3; Neeman 2024, Theorem 3.2(iii,iv), for affine schemes, which LP26 cites for the affine `V` of
the induction): an affine algebraic space `h_U` satisfies standard W.A.  For `T = V(I)`, `I`
finitely generated (`exists_fg_eq_zeroLocusPoints`), the module model carries weak approximation
data with the standard `t`-structure (`Affine.exists_paperWeakApproximationData_of_fg`); they are
transported to `D_{qc,V(I)}(h_U)` along `D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)`
(`Affine.supportedComparison`), whose transported `t`-structure is the standard one
(`le_zero_inverse_supportedComparison_iff`), and descended to `Type u`-indexed direct sums
(`exists_paperData_of_max`, Stacks 079Q and 08F3). -/
@[paper Nee24 "3.2" "(iii, iv), affine, weak approximability of D_qc,T over spaces"]
theorem satisfiesStandardWA_space
    [(QcohDerived B S hS (Affine.space U)).IsTriangulated]
    [∀ T, ObjectProperty.IsTriangulated
      (CohomologySupportedOn B S hS (Affine.space U).1 (Affine.space U).2 T)] :
    SatisfiesStandardWA (Affine.space U) := by
  intro T hT hTc
  obtain ⟨I, hI, rfl⟩ := exists_fg_eq_zeroLocusPoints U T hT hTc
  have : PreservesFiniteLimits (Affine.associated U) :=
    AlgebraicGeometry.Space.preservesFiniteLimits_representedAffineAssociated B S hS U
  have := Affine.isTriangulated_dqcSupported U I hI
  obtain ⟨W₀, hW₀⟩ := Affine.exists_paperWeakApproximationData_of_fg _ I hI
  -- along `D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)`
  have := Affine.isEquivalence_supportedComparison U I hI
  let F := Affine.supportedComparison U I hI
  let : F.CommShift ℤ :=
    ObjectProperty.commShiftLift (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)) _ _
  have : F.IsTriangulated :=
    ObjectProperty.isTriangulated_lift (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I))
      _ _
  let e₁ := F.asEquivalence
  let : e₁.functor.CommShift ℤ := (inferInstance : F.CommShift ℤ)
  have : e₁.functor.IsTriangulated := (inferInstance : F.IsTriangulated)
  have : e₁.functor.Additive := Functor.IsTriangulated.instAdditive _
  let := e₁.commShiftInverse ℤ
  have : ∀ n : ℤ, (shiftFunctor
      (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)).FullSubcategory n).Additive :=
    fun n => inferInstance
  let W₁ := (SumUniverse.paperDataEquiv.symm W₀).transport e₁
  -- the transported `t`-structure is the standard one
  refine exists_paperData_dqcZ_standard (Affine.space U) _ hT W₁ fun Y => ?_
  change W₀.t.le 0 (e₁.inverse.obj Y) ↔ _
  rw [hW₀]
  exact le_zero_inverse_supportedComparison_iff U I hI Y

end AffineBase

section Corollary

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable [∀ Y : AlgebraicSpaces B S hS, (QcohDerived B S hS Y).IsTriangulated]
  [∀ (Y : AlgebraicSpaces B S hS) T,
    ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T)]

/-- **Standard W.A. (Definition 5.3) is invariant under isomorphisms** of quasi-compact
quasi-separated algebraic spaces: Proposition 5.8, standard part
(`satisfiesStandardWA_of_isElementaryDistinguishedSquare`), applied to the elementary distinguished
square `(∅ ⊆ Y, e : X ≅ Y)`. -/
theorem satisfiesStandardWA_of_iso
    (hZ : B.Contains (⊤_ Scheme.{u})) {X Y : AlgebraicSpaces B S hS} (e : X.1 ≅ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (h : SatisfiesStandardWA X) : SatisfiesStandardWA Y := by
  let U := emptySubspace Y
  have hUe : IsEmpty (points B S hS U.1.toFunctor) := isEmpty_points_emptySpace Y
  have hsq : IsElementaryDistinguishedSquare B S hS Y.2 U.1 e.hom :=
    (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset B S hS) Y.2 U.1 U.2 X.2
      e.hom (isOpenImmersion_of_isIso' e.hom)
      (fun y _ => pointsMap_surjective_of_isIso B S hS e.hom y)
  have hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) Y.2 U.2 (by
    have hr : Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hUe.elim p
    rw [hr]
    exact isCompact_empty)
  exact satisfiesStandardWA_of_isElementaryDistinguishedSquare
    hsq hZ hYqc hYqs hUqc hXqc hXqs (satisfiesStandardWA_of_isEmpty _ hUe) h

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), first claim in LP26's stronger form, over
algebraic spaces: a quasi-compact quasi-separated algebraic space `X` satisfies **standard W.A.**
(Definition 5.3): for every closed `S ⊆ |X|` with quasi-compact complement there are weak
approximation data on `D_{qc,S}(X)` whose `t`-structure is the standard one.  It is stronger than
the first claim of Corollary 1.2.

Proof: the induction principle Stacks 09IT, with Proposition 5.8 in its
standard form (`satisfiesStandardWA_of_isElementaryDistinguishedSquare`), the affine case
`satisfiesStandardWA_space` and `satisfiesStandardWA_of_iso`. -/
@[paper LP26 "cor:weak_approx_spaces" "standard W.A., as in the proof"]
theorem satisfiesStandardWA_of_qcqs
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    SatisfiesStandardWA X := by
  have qsSub : ∀ (W : Subfunctor X.1) (hW : IsAlgebraicSpace B S hS W.toFunctor),
      IsAbsolutelyQuasiSeparated B S hS hZ W.toFunctor := fun W hW =>
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hW hXqs (isQuasiSeparated_of_mono' W.ι)
  let P : Subfunctor X.1 → Prop := fun W => ∀ hW : IsOpenSubspace B S hS W,
    IsQuasiCompactSpace B S hS W.toFunctor → SatisfiesStandardWA ⟨W.toFunctor, hW.1⟩
  have hE : IsEmpty (points B S hS (emptySubspace X).1.toFunctor) := isEmpty_points_emptySpace X
  have hEqc : IsQuasiCompactSpace B S hS (emptySubspace X).1.toFunctor :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X.2 (emptySubspace X).2
      (by
      have hr : Set.range (pointsMap B S hS _ (emptySubspace X).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hE.elim p
      rw [hr]
      exact isCompact_empty)
  have hPE : P (emptySubspace X).1 := fun _ _ => satisfiesStandardWA_of_isEmpty _ hE
  have hstep : ∀ (W₁ W₂ : Subfunctor X.1), IsOpenSubspace B S hS W₁ →
      ∀ (hW₂ : IsOpenSubspace B S hS W₂),
      IsQuasiCompactSpace B S hS W₁.toFunctor →
      IsQuasiCompactSpace B S hS W₂.toFunctor →
      ∀ hle : W₁ ≤ W₂, (emptySubspace X).1 ≤ W₁ →
      ∀ {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor),
        (∃ T : BigFppfOver B S hS,
          IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ Nonempty (V ≅ yoneda.obj T)) →
        IsElementaryDistinguishedSquare B S hS hW₂.1
          (Subfunctor.range (Subfunctor.homOfLe hle)) f →
        P W₁ → P W₂ := by
    intro W₁ W₂ hW₁ hW₂ hqc₁ hqc₂ hle _ V f hVaff hsq₀ hP₁ _ _
    let X₂ : AlgebraicSpaces B S hS := ⟨W₂.toFunctor, hW₂.1⟩
    have hsq : IsElementaryDistinguishedSquare B S hS X₂.2
        (Subfunctor.range (Subfunctor.homOfLe hle)) f := hsq₀
    let eU : W₁.toFunctor ≅ (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      asIso (Subfunctor.toRange (Subfunctor.homOfLe hle))
    have hUqc := IsQuasiCompactSpace.of_iso B S hS hqc₁ eU
    have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ
        (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hsq.isOpenSubspace.1
        (qsSub W₂ hW₂.1) (isQuasiSeparated_of_mono' (Subfunctor.range (Subfunctor.homOfLe hle)).ι)
    have hU : SatisfiesStandardWA (edsOpen B S hS hsq) :=
      satisfiesStandardWA_of_iso
        hZ (X := ⟨W₁.toFunctor, hW₁.1⟩) (Y := edsOpen B S hS hsq) eU hqc₁
        (qsSub W₁ hW₁.1) hUqc hUqs (hP₁ hW₁ hqc₁)
    obtain ⟨T, hT, ⟨eV⟩⟩ := hVaff
    have hTqc : IsQuasiCompactSpace B S hS (yoneda.obj T) :=
      isQuasiCompact_yoneda_of_compact B S hS T inferInstance
    have hTqs := (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS) hZ T
      hT
    have hVqc : IsQuasiCompactSpace B S hS V := IsQuasiCompactSpace.of_iso B S hS hTqc eV.symm
    have : Mono eV.hom := IsIso.mono_of_iso _
    have hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V :=
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hsq.isAlgebraicSpace hTqs
        (isQuasiSeparated_of_mono' eV.hom)
    have hY : SatisfiesStandardWA (edsEtale B S hS hsq) :=
      satisfiesStandardWA_of_iso
        hZ (X := Affine.space T) (Y := edsEtale B S hS hsq) eV.symm
        hTqc hTqs hVqc hVqs
        (satisfiesStandardWA_space T)
    exact satisfiesStandardWA_of_isElementaryDistinguishedSquare
      (X := X₂) hsq hZ hqc₂ (qsSub W₂ hW₂.1) hUqc hVqc hVqs hU hY
  have hTop := (AlgebraicGeometry.Space.qcqs_induction_on_enlargement B S hS) hZ X hXqc hXqs
    (emptySubspace X).1 (emptySubspace X).2 hEqc P hPE hstep
  have hTqc : IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor :=
    IsQuasiCompactSpace.of_iso B S hS hXqc (asIso (⊤ : Subfunctor X.1).ι).symm
  exact satisfiesStandardWA_of_iso
    hZ (X := ⟨(⊤ : Subfunctor X.1).toFunctor, (isOpenSubspace_top X.2).1⟩)
    (Y := X) (asIso (⊤ : Subfunctor X.1).ι) hTqc (qsSub ⊤ (isOpenSubspace_top X.2).1)
    hXqc hXqs (hTop (isOpenSubspace_top X.2) hTqc)

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), first claim, over algebraic spaces: for `X` a
quasi-compact quasi-separated algebraic space and every closed `S ⊆ |X|` with quasi-compact
complement, `D_{qc,S}(X)` is weakly approximable (`SumUniverse.SatisfiesPaperWA.{u}`: LP26
Definition 2.1 with `Type u`-indexed direct sums).

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Suppose $S\subseteq
|X|$ is a closed subset with quasi-compact complement. Then $D_{\operatorname{qc},S}(X)$ is weakly
approximable.

As in LP26, from standard W.A. (`satisfiesStandardWA_of_qcqs`), which implies W.A. (Remark 5.4,
`satisfiesWA_of_satisfiesStandardWA`). -/
@[paper LP26 "cor:weak_approx_spaces" "(first claim)"]
theorem satisfiesWA_of_qcqs
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    SatisfiesWA X :=
  satisfiesWA_of_satisfiesStandardWA X (satisfiesStandardWA_of_qcqs hZ X hXqc hXqs)

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), second claim ("in particular", the case
`S = |X|`): for `X` quasi-compact and quasi-separated, `D_qc(X)` (AxiomMath's
`QuasicoherentDerivedCategory`) is weakly approximable (LP26 Definition 2.1 with `Type u`-indexed
direct sums).  From `satisfiesWA_of_qcqs` at `S = |X|` (closed, with empty complement), along the
triangulated equivalence `D_{qc,|X|}(X) ≌ D_qc(X)`. -/
@[paper LP26 "cor:weak_approx_spaces" "(second claim)"]
theorem satisfiesPaperWA_dqc_of_qcqs
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    SumUniverse.SatisfiesPaperWA.{u} (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
      by
  have h := satisfiesWA_of_qcqs
    hZ X hXqc hXqs Set.univ isClosed_univ
    (by rw [Set.compl_univ]; exact isCompact_empty)
  let e := (quasicoherentDerivedSupportedOn X (Set.univ : Set (points B S hS X.1))).ι.asEquivalence
  let : e.functor.CommShift ℤ :=
    (inferInstance :
      (quasicoherentDerivedSupportedOn X (Set.univ : Set (points B S hS X.1))).ι.CommShift ℤ)
  have : e.functor.IsTriangulated :=
    (inferInstance :
      (quasicoherentDerivedSupportedOn X (Set.univ : Set (points B S hS X.1))).ι.IsTriangulated)
  have : e.functor.Additive :=
    (inferInstance :
      (quasicoherentDerivedSupportedOn X (Set.univ : Set (points B S hS X.1))).ι.Additive)
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  exact (SumUniverse.satisfiesPaperWA_iff_of_equivalence e).1 h

end Corollary

section CorollaryNonVacuity

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), non-vacuity of `satisfiesWA_of_qcqs` (CLAUDE.md,
verification step 5): for an object `T₀` of the site with affine, non-empty underlying scheme,
the affine algebraic space `X = h_{T₀}` is non-empty (it has a point), quasi-compact and
quasi-separated, the instance arguments hold (Stacks 06UQ and
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`), and `X` satisfies W.A. by
`satisfiesWA_of_qcqs`.  Such a `T₀` exists: `exists_site_intObject_isAffine_nonempty`. -/
theorem satisfiesWA_of_qcqs_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hne : Nonempty ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Nonempty (points B S hS (Affine.space T₀).1) ∧
      IsQuasiCompactSpace B S hS (Affine.space T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (Affine.space T₀).1 ∧
      haveI := isTriangulated_qcohDerived (Affine.space T₀)
      haveI := isTriangulated_support (Affine.space T₀)
      SatisfiesWA (Affine.space T₀) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ B.contains_terminal T₀ hT₀
  have : ∀ Y : AlgebraicSpaces B S hS, (QcohDerived B S hS Y).IsTriangulated :=
    fun Y => isTriangulated_qcohDerived Y
  have : ∀ (Y : AlgebraicSpaces B S hS) T,
      ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T) :=
    fun Y => isTriangulated_support Y
  refine ⟨⟨(schemePointsHomeomorph B S hS T₀).symm hne.some⟩, hqc, hqs', ?_⟩
  exact satisfiesWA_of_qcqs
    B.contains_terminal (Affine.space T₀) hqc hqs'

/-- **Non-vacuity of `satisfiesStandardWA_of_qcqs`**: for an object `T₀` of the site with affine,
non-empty underlying scheme, `X = h_{T₀}` has a point, is quasi-compact and quasi-separated, the
instance arguments hold (Stacks 06UQ,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`), and `X` satisfies standard W.A.
Such a `T₀` exists (`exists_site_intObject_isAffine_nonempty`, `Spec ℤ`). -/
theorem satisfiesStandardWA_of_qcqs_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀))
    (hne : Nonempty ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Nonempty (points B S hS (Affine.space T₀).1) ∧
      IsQuasiCompactSpace B S hS (Affine.space T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (Affine.space T₀).1 ∧
      haveI := isTriangulated_qcohDerived (Affine.space T₀)
      haveI := isTriangulated_support (Affine.space T₀)
      SatisfiesStandardWA (Affine.space T₀) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ B.contains_terminal T₀ hT₀
  have : ∀ Y : AlgebraicSpaces B S hS, (QcohDerived B S hS Y).IsTriangulated :=
    fun Y => isTriangulated_qcohDerived Y
  have : ∀ (Y : AlgebraicSpaces B S hS) T,
      ObjectProperty.IsTriangulated (CohomologySupportedOn B S hS Y.1 Y.2 T) :=
    fun Y => isTriangulated_support Y
  refine ⟨⟨(schemePointsHomeomorph B S hS T₀).symm hne.some⟩, hqc, hqs', ?_⟩
  exact satisfiesStandardWA_of_qcqs
    B.contains_terminal (Affine.space T₀) hqc hqs'

end CorollaryNonVacuity

end RelativeFM.Spaces.LP26
