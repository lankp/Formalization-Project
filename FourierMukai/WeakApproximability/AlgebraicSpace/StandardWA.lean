/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.PullPush.Basic
public import FourierMukai.Tags.Attribute
public import FourierMukai.WeakApproximability.AlgebraicSpace.Approximable
public import FourierMukai.WeakApproximability.AlgebraicSpace.Characterizations
public import FourierMukai.WeakApproximability.Characterizations
public import FourierMukai.WeakApproximability.Gluing
public import FourierMukai.WeakApproximability.GluedPreferredClass
public import FourierMukai.WeakApproximability.PreferredClassTransport
public import FourierMukai.WeakApproximability.TStructureExt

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
* `satisfiesStandardWA_of_isEmpty`: an algebraic space with no points satisfies standard W.A.
* `isLE_derivedAssociated_iff`, `satisfiesStandardWA_space`: the affine base case with the standard
  `t`-structure.  The weak approximation data of the module model
  (`WeakApproximability.Affine.exists_weakApproximationData_of_fg`) have the standard `t`-structure
  of `D_{V(I)}(A-Mod)`; the comparison `Φ : D(R) ⥤ D(𝒪_{Spec R})` (Stacks 06Z0) is `t`-exact and
  reflects the aisles (`Hⁱ(Φ M) ≅ Hⁱ(M)^~`, and `M ↦ M^~` reflects zero objects because `Φ` is
  fully faithful), so the transported `t`-structure on `D_{qc,V(I)}(Spec R)` is the standard one.
* `satisfiesWA_of_qcqs`, `isWeaklyApproximable_dqc_of_qcqs`: **Corollary 1.2**, first and second
  claim, deduced from standard W.A. (Remark 5.4).
* `satisfiesStandardWA_of_iso`, `satisfiesStandardWA_of_qcqs`: **Corollary 1.2**, standard W.A., by
  the induction principle Stacks 09IT.

## Implementation notes

### Proof

Fix `S` closed with quasi-compact complement and the recollement
`D_{qc,|U| ∩ S}(U) → D_{qc,S}(X) → D_{qc,S ∩ T}(X)` of GL26 Lemma A.4
(`exists_recollement_dqcZ_of_isOpenImmersion`), with
`i^* = Lj^*`, `i_* = Rj_*`, `j_! = ` the inclusion.

* The standard `t`-structures of `D_Z` and `D_U` are in the preferred classes
  (`inPreferredClass_of_weakApproximationData_univ`): on `D_Z` because `U` satisfies standard W.A.,
  on `D_U` by the `t`-exact equivalence `Lf^*` (GL26 Lemma A.6,
  `exists_triangulatedEquivalence_edsW`) and standard W.A. of `Y`.
* So the glued `t`-structure `D_gl` of the two is in the preferred class of `D_{qc,S}(X)`
  (`inPreferredClass_gluedTStructure`), with the compact generator `G'` of `D_{qc,S}(X)` (Stacks
  0AEC, 0AED) and LP26 Lemma 5.6 (`exists_hom_shift_eq_zero_of_isCompactObject_dqcZ`).
* By LP26 Lemma 5.7 (`push_of_isOpenImmersion`) there is `r ≥ 0` with
  `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}_qc(X)`.  The gluing triangle `j_! j^* E → E → i_* i^* E →` gives
  `D_gl^{≤ 0} ⊆ D^{≤ r}` and, rotated, `D^{≤ 0} ⊆ D_gl^{≤ r + 1}`.
* So the glued and the standard `t`-structures are equivalent, the standard one is in the preferred
  class, and [BNP23, Lemma 3.7]
  (`exists_weakApproximationData_of_inPreferredClass`) gives the weak approximation data.

The last three steps are `exists_weakApproximationData_of_recollement_of_le`
(`FourierMukai/WeakApproximability/GluedPreferredClass.lean`), with the bounds of Lemma 5.7 as its
hypotheses.

The gluing triangle used is the first triangle of `FourierMukai.WeakApproximability.Recollement`,
with the roles of LP26 Proposition 5.8: `D_U = D_{qc,S ∩ T}(X)` with `j_!` the inclusion.

### Formal statements

* As in `FourierMukai/WeakApproximability/AlgebraicSpace/Basic.lean`: `SatisfiesStandardWA`
  (Definition 5.3) with `WeakApproximationData.{u}` (coproducts over `Type u`),
  elementary distinguished squares in AxiomMath's sense, "quasi-compact quasi-separated" as five
  hypotheses (that `U` is quasi-separated follows).
* Neeman's equivalence of `t`-structures is `WeakApproximability.TStructureEquivalent`.
* The glued `t`-structure is `FourierMukai.WeakApproximability.Recollement.gluedTStructure`.

The proofs use Lemma 5.7
(`push_of_isOpenImmersion`), Stacks 09SR and, for Corollary 1.2, AxiomMath's
`AlgebraicGeometry.Space.qcqs_induction_on_enlargement` (Stacks 09IT) and
`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset` (Stacks 08GM).

## References

* [BNP23] Lemma 3.7.
* [GL26] Lemmas A.4 and A.6.
* [LP26] Proposition 5.8, Corollary 1.2, Lemmas 5.6 and 5.7, Definition 2.1.
* [Nee24] Theorem 3.2(iii,iv).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04K5, 06Z0, 079Q, 08F3, 08GM, 09IT,
  09SR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

namespace FourierMukai.WeakApproximability

section GluedPreferred

/-! ### Transport of data along an equivalence, keeping track of the `t`-structure -/

/-- Weak approximation data on `D` give weak approximation data on `C` along a triangulated
equivalence `e : C ≌ D` (across Hom universes), whose `t`-structure is `X ∈ C^{≤ n}` iff
`e X ∈ D^{≤ n}` (`WeakApproximability.WeakApproximationData.transport` along `e⁻¹`). -/
theorem exists_weakApproximationData_of_equivalence.{w', vC', vD', uC', uD'} {C : Type uC'}
    {D : Type uD'}
    [Category.{vC'} C] [Category.{vD'} D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (e : C ≌ D) [e.functor.Additive]
    [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.inverse.IsTriangulated]
    (W : WeakApproximationData.{w'} D) :
    ∃ W' : WeakApproximationData.{w'} C,
      ∀ (n : ℤ) (X : C), W'.t.le n X ↔ W.t.le n (e.functor.obj X) := by
  have : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  let : e.symm.functor.CommShift ℤ := inferInstanceAs (e.inverse.CommShift ℤ)
  let : e.symm.inverse.CommShift ℤ := inferInstanceAs (e.functor.CommShift ℤ)
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  have : e.symm.functor.IsTriangulated := inferInstanceAs e.inverse.IsTriangulated
  exact ⟨W.transport e.symm, fun n X ↦ by
    rw [WeakApproximationData.transport_t]
    exact transportTStructure_le e.symm W.t n X⟩

/-! ### Zero categories -/

/-- In a pretriangulated category all of whose objects are zero, **every** `t`-structure carries
weak approximation data (for every coproduct universe `w`). -/
theorem exists_weakApproximationData_eq_of_forall_isZero.{w', v', u'} {C : Type u'}
    [Category.{v'} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (h : ∀ X : C, IsZero X) (t : TStructure C) :
    ∃ W : WeakApproximationData.{w'} C, W.t = t := by
  obtain ⟨W₀⟩ := (isWeaklyApproximable_iff C).1 (isWeaklyApproximable_of_forall_isZero.{w'} h)
  refine ⟨⟨W₀.G, t, W₀.A, { W₀.isWeakApproximationData with
    G_mem_le := (t.le_iff_isLE _ _).2 (t.isLE_of_isZero (h _) _)
    hom_vanishing := fun {Y} _ f ↦ (h Y).eq_of_tgt f 0
    exists_triangle := fun F _ ↦ by
      obtain ⟨E, D', f, g, k, hT, hE, -⟩ := W₀.exists_triangle F
        ((W₀.t.le_iff_isLE _ _).2 (W₀.t.isLE_of_isZero (h F) 0))
      exact ⟨E, D', f, g, k, hT, hE,
        (t.le_iff_isLE _ _).2 (t.isLE_of_isZero (h D') _)⟩ }⟩, rfl⟩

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

open FourierMukai.AlgebraicSpace FourierMukai.PreferredEquivalence

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An algebraic space with no points satisfies standard W.A.** (Definition 5.3): every
`D_{qc,T}` is zero (Stacks 04K5), and in a zero category every `t`-structure, in particular the
standard one, carries weak approximation data. -/
theorem satisfiesStandardWA_of_isEmpty
    (Y : AlgebraicSpaces B S hS)
    (h : IsEmpty (points B S hS Y.1)) : SatisfiesStandardWA Y :=
  (satisfiesStandardWA_iff Y).2 fun T _ _ ↦
    exists_weakApproximationData_eq_of_forall_isZero (fun E ↦ by
      refine IsZero.of_full_of_faithful_of_isZero (ιZ Y T) E ?_
      have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E.obj.obj) := fun i ↦
        ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) Y _).1
          (Set.eq_empty_of_isEmpty _)
      have : E.obj.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ ↦ hH i
      have : E.obj.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ ↦ hH i
      exact DerivedCategory.TStructure.t.isZero E.obj.obj 0 1) _

section Proposition

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] locallySmall_dqcZ

/-- **The standard `t`-structure on the étale side** ([GL26, Lemma A.6
(`lem:etale_nbhd_preferred_class_equivalences`)]).  Let `(U ⊆ X, f : Y ⟶ X)` be an elementary
distinguished square of quasi-separated algebraic spaces with `Y` quasi-compact, and `Z ⊆ |X| ∖ |U|`
closed.  If `D_{qc,|f|⁻¹ Z}(Y)` carries weak approximation data whose `t`-structure is the standard
one, so does `D_{qc,Z}(X)`: the equivalence `Lf^*` between the two is `t`-exact. -/
theorem exists_weakApproximationData_eq_of_edsEtale
    {X : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqs : IsQuasiSeparatedSpace X)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS
      B.contains_terminal V)
    {Z : Set (points B S hS X.1)} (hZc : IsClosed Z)
    (hZT : Z ⊆ (Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 (edsOpenHom B S hS hsq).hom))ᶜ)
    (WY : WeakApproximationData.{u} (DqcZ (edsEtale B S hS hsq) (edsW hsq Z)))
    (hWY : WY.t = standardTStructure (edsEtale B S hS hsq) (edsW hsq Z)) :
    ∃ WU : WeakApproximationData.{u} (DqcZ X Z), WU.t = standardTStructure X Z := by
  obtain ⟨e, _, _, _, _, _, he⟩ := exists_triangulatedEquivalence_edsW hsq hXqs hVqc hVqs Z hZc
    hZT
  have : e.inverse.Additive := Functor.IsTriangulated.instAdditive _
  obtain ⟨WU, hWUle⟩ := exists_weakApproximationData_of_equivalence e WY
  refine ⟨WU, TStructure.ext_le_zero (funext fun M ↦ propext ?_)⟩
  rw [hWUle, hWY]
  exact he M 0

/-- **Weak approximation data along the recollement of GL26 Lemma A.4** [LP26, proof of
Proposition 5.8].  Let `j : U ⟶ X` be a quasi-compact open immersion into a quasi-compact
quasi-separated algebraic space, `W ⊆ |X|` closed with quasi-compact complement, and
`D_{qc,|U| ∩ W}(U) → D_{qc,W}(X) → D_{qc,W ∖ |U|}(X)` a recollement with `i_* = Rj_*`, `i^* = Lj^*`
and `j_!` the inclusion.  If the outer terms carry weak approximation data whose `t`-structures are
the standard ones, so does `D_{qc,W}(X)`. -/
theorem exists_weakApproximationData_eq_of_recollement {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    {W : Set (points B S hS X.1)} (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ)
    (hWT : IsClosed (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ))
    (R : Recollement (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) (DqcZ X W)
      (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)))
    (eL : R.iLower ⋙ ιZ X W ≅ ιZ U _ ⋙ push j) (eS : R.iStar ⋙ ιZ U _ ≅ ιZ X W ⋙ pull j)
    (eJ : R.jShriek ⋙ ιZ X W ≅ ιZ X _)
    (WZ : WeakApproximationData.{u} (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)))
    (hWZ : WZ.t = standardTStructure U (pointsMap B S hS U.1 j.hom ⁻¹' W))
    (WU : WeakApproximationData.{u} (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)))
    (hWU : WU.t = standardTStructure X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)) :
    ∃ WX : WeakApproximationData.{u} (DqcZ X W), WX.t = standardTStructure X W := by
  -- a compact generator with eventually vanishing self-extensions
  obtain ⟨G', -, hG'c, hG'g⟩ := exists_perfect_compact_generator X hXqc hXqs W hW hWc
  obtain ⟨N, hN⟩ :=
    exists_hom_shift_eq_zero_of_isCompactObject_dqcZ X hXqc hXqs W hW hWc G' hG'c
  have hvan : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
    ⟨N + 1, fun n hn f ↦ hN n (Int.add_one_le_iff.1 hn) f⟩
  have : HasCoproducts.{u} (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) :=
    hasCoproducts _ _ (hW.preimage (continuous_pointsMap B S hS j.hom))
  have : HasCoproducts.{u} (DqcZ X W) := hasCoproducts X W hW
  have : HasCoproducts.{u} (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)) :=
    hasCoproducts X _ hWT
  -- Lemma 5.7: `Rj_* D^{≤ 0}_qc(U) ⊆ D^{≤ r}(X)`; `Lj^*` and the inclusion preserve the aisles
  obtain ⟨r, hr, hrb⟩ := (push_of_isOpenImmersion j hj hjqc hXqc).2.2.1
  refine exists_weakApproximationData_of_recollement_of_le.{u} R WZ WU (standardTStructure X W) G'
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G').1 hG'c) hG'g
    hvan hr (fun E hE ↦ ?_) (fun M hM ↦ ?_) (fun M n ↦ ?_)
  · simp only [hWZ]
    exact standardTStructure_le_iStar_of_le j W R hj eS 0 E hE
  · simp only [hWZ] at hM
    exact (standardTStructure X W).le_monotone (zero_add r).le _
      (standardTStructure_le_iLower_of_le j W R hrb eL 0 M hM)
  · simp only [hWU]
    exact standardTStructure_le_jShriek_iff j W R eJ n M

/-- **Proposition 5.8** (`prop:A8`), standard W.A. part, over algebraic spaces.  Let
`(U ⊆ X, f : Y ⟶ X)` be an elementary distinguished square (Stacks 08GM) of quasi-compact
quasi-separated algebraic spaces.  If `U` and `Y` satisfy standard W.A. (Definition 5.3), so does
`X`: for every closed `S ⊆ |X|` with quasi-compact complement there are weak approximation data
on `D_{qc,S}(X)` whose `t`-structure is the standard one.

Hypotheses as in `satisfiesWA_of_isElementaryDistinguishedSquare` (the W.A. part).  Proof: module
docstring.

The source statement is quoted at `satisfiesWA_of_isElementaryDistinguishedSquare`. -/
@[paper LP26 "prop:A8" "(standard W.A.)"]
theorem satisfiesStandardWA_of_isElementaryDistinguishedSquare
    {X : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS
      B.contains_terminal V)
    (hU : SatisfiesStandardWA (edsOpen B S hS hsq))
    (hY : SatisfiesStandardWA (edsEtale B S hS hsq)) :
    SatisfiesStandardWA X := by
  refine (satisfiesStandardWA_iff X).2 fun W hW hWc ↦ ?_
  let j := edsOpenHom B S hS hsq
  have hj : IsOpenImmersion B S hS j.hom := hsq.isOpenSubspace.2
  have hjqc : IsQuasiCompact B S hS j.hom :=
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) B.contains_terminal X.2
      hXqs hUqc j.hom
  -- the recollement (GL26 Lemma A.4)
  obtain ⟨R, ⟨eL⟩, ⟨eS⟩, ⟨eJ⟩⟩ :=
    exists_recollement_dqcZ_of_isOpenImmersion hXqc hXqs j hj hjqc W hW hWc
  -- the left term: the standard `t`-structure carries weak approximation data
  obtain ⟨WZ, hWZ⟩ := (satisfiesStandardWA_iff _).1 hU _
    (hW.preimage (continuous_pointsMap B S hS j.hom))
    (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact j hUqc hXqs W hW hWc)
  -- the right term, through the `t`-exact equivalence of GL26 Lemma A.6
  obtain ⟨hWT, hWTc⟩ := isClosed_and_isCompact_compl_inter_compl_range j hj hUqc hW hWc
  obtain ⟨WY, hWY⟩ := (satisfiesStandardWA_iff _).1 hY _
    (hWT.preimage (continuous_pointsMap B S hS (edsEtaleHom B S hS hsq).hom))
    (AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact (edsEtaleHom B S hS hsq)
      hVqc hXqs _ hWT hWTc)
  obtain ⟨WU, hWUt⟩ := exists_weakApproximationData_eq_of_edsEtale hsq hXqs hVqc hVqs hWT
    Set.inter_subset_right WY hWY
  exact exists_weakApproximationData_eq_of_recollement j hj hjqc hXqc hXqs hW hWc hWT R eL eS eJ
    WZ hWZ WU hWUt

end Proposition

/-! ### Corollary 1.2, standard W.A. -/

/-- **Weak approximation data descend to a smaller coproduct universe with the same
`t`-structure**: the generator, the `t`-structure and the bound are kept. -/
theorem exists_weakApproximationData_of_max.{w, v, v', u'} {C : Type u'} [Category.{v} C]
    [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [LocallySmall.{w} C] [HasCoproducts.{w} C]
    (W : WeakApproximationData.{max w v'} C) :
    ∃ W' : WeakApproximationData.{w} C, W'.t = W.t :=
  ⟨{ G := W.G
     t := W.t
     A := W.A
     isWeakApproximationData.A_pos := W.A_pos
     isWeakApproximationData.G_compact := isCompactAb_of_max W.G_compact
     isWeakApproximationData.G_isZeroDetecting := W.G_isZeroDetecting
     isWeakApproximationData.G_mem_le := W.G_mem_le
     isWeakApproximationData.hom_vanishing := W.hom_vanishing
     isWeakApproximationData.exists_triangle := fun F hF ↦ by
       obtain ⟨E, D, f, g, k, hT, hE, hD⟩ := W.exists_triangle F hF
       exact ⟨E, D, f, g, k, hT, envelope_le.{w} _ _ _ _ hE, hD⟩ }, rfl⟩

/-- **From `DqcSupported X T` to `D_{qc,T}(X)`, with the standard `t`-structure and `Type u`-indexed
direct sums**: weak approximation data on the full subcategory `DqcSupported X T` of `D(𝒪_X)`
whose `t`-structure is the standard one (`Y ∈ t^{≤ 0}` iff `Y ∈ D^{≤ 0}(𝒪_X)`), for direct sums
indexed by the Hom universe `Type (u + 1)`, give weak approximation data on `D_{qc,T}(X)` with the
standard `t`-structure for `Type u`-indexed direct sums (along `toDqcSupported`, then
`exists_weakApproximationData_of_max` with Stacks 079Q and 08F3). -/
theorem exists_weakApproximationData_dqcZ_standard
    (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1))
    (hT : IsClosed T)
    (W : WeakApproximationData.{u + 1} (DqcSupported X T).FullSubcategory)
    (hW : ∀ Y : (DqcSupported X T).FullSubcategory,
      W.t.le 0 Y ↔
        (DerivedCategory.TStructure.t (C := Space.Modules.{u, u} B S hS X.1 X.2)).le 0 Y.obj) :
    ∃ W' : WeakApproximationData.{u} (DqcZ X T),
      W'.t = standardTStructure X T := by
  let e := (toDqcSupported X T).asEquivalence
  let : e.functor.CommShift ℤ := (inferInstance : (toDqcSupported X T).CommShift ℤ)
  have : e.functor.IsTriangulated := (inferInstance : (toDqcSupported X T).IsTriangulated)
  have : e.functor.Additive := ⟨fun {E F f g} ↦ by
    ext
    exact (ιZ X T).map_add⟩
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  have : ∀ n : ℤ, (shiftFunctor (DqcSupported X T).FullSubcategory n).Additive :=
    fun n ↦ inferInstance
  obtain ⟨W₁, hW₁⟩ := exists_weakApproximationData_of_equivalence e W
  have : LocallySmall.{u} (DqcZ X T) := locallySmall_dqcZ _ _
  have : HasCoproducts.{u} (DqcZ X T) := hasCoproducts _ _ hT
  obtain ⟨W', hW'⟩ := exists_weakApproximationData_of_max.{u, u + 1, u + 1, u + 1} W₁
  refine ⟨W', hW'.trans ?_⟩
  apply FourierMukai.WeakApproximability.TStructure.ext_le_zero
  funext Y
  apply propext
  rw [hW₁]
  rw [Functor.asEquivalence_functor, hW, toDqcSupported_obj_obj, standardTStructure_le_iff_ιZ]
  rfl

section AffineBase

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- The associated module `M ↦ M^~` reflects zero objects, from Stacks 06Z0: `Φ` is fully
faithful, `Φ(M[0]) ≅ M^~[0]` and `M ≅ H⁰(M[0])`. -/
theorem isZero_associated_iff
    [PreservesFiniteLimits (Affine.associated U)]
    (N : ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :
    IsZero ((Affine.associated U).obj N) ↔ IsZero N := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Affine.associated U).map_isZero h⟩
  have := Affine.full_derivedAssociated U
  have := Affine.faithful_derivedAssociated U
  have h₁ : IsZero ((Affine.derivedAssociated U).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
        0).obj N)) :=
    (Functor.map_isZero (DerivedCategory.singleFunctor _ 0) h).of_iso
      ((Affine.singleFunctorDerivedAssociatedIso U 0).app N)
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
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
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

/-- `Affine.supportedComparison` as an equivalence of triangulated categories
`D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)`, for `I` finitely generated, under which the aisles `D^{≤ 0}`
correspond. -/
theorem exists_triangulatedEquivalence_supportedComparison
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (hI : I.FG) :
    ∃ (e : Dualizing.PowerTorsionDerivedCategory.{u, u}
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) I hI ≌
        (DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)).FullSubcategory)
      (_ : e.functor.CommShift ℤ) (_ : e.inverse.CommShift ℤ), e.functor.Additive ∧
      e.functor.IsTriangulated ∧ e.inverse.IsTriangulated ∧
      ∀ Y, DerivedCategory.TStructure.t.le 0 (e.inverse.obj Y).obj ↔
        DerivedCategory.TStructure.t.le 0 Y.obj := by
  have : PreservesFiniteLimits (Affine.associated U) :=
    AlgebraicGeometry.Space.preservesFiniteLimits_representedAffineAssociated B S hS U
  have := Affine.isEquivalence_supportedComparison U I hI
  let P := DqcSupported (Affine.space U) (Affine.zeroLocusPoints U I)
  let F := Affine.supportedComparison U I hI
  let : F.CommShift ℤ := ObjectProperty.commShiftLift P _ _
  have : F.IsTriangulated := ObjectProperty.isTriangulated_lift P _ _
  let e := F.asEquivalence
  let : e.functor.CommShift ℤ := (inferInstance : F.CommShift ℤ)
  have : e.functor.IsTriangulated := (inferInstance : F.IsTriangulated)
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  exact ⟨e, inferInstance, inferInstance, Functor.IsTriangulated.instAdditive _, inferInstance,
    e.toAdjunction.isTriangulated_rightAdjoint, le_zero_inverse_supportedComparison_iff U I hI⟩

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), affine base case, **standard W.A.** (Definition
5.3; [Nee24, Theorem 3.2(iii,iv)], for affine schemes, which LP26 cites for the affine `V` of
the induction): an affine algebraic space `h_U` satisfies standard W.A.  For `T = V(I)`, `I`
finitely generated (`exists_fg_eq_zeroLocusPoints`), the module model carries weak approximation
data with the standard `t`-structure
(`WeakApproximability.Affine.exists_weakApproximationData_of_fg`); they are transported to
`D_{qc,V(I)}(h_U)` along `D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)` (`Affine.supportedComparison`), whose
transported `t`-structure is the standard one (`le_zero_inverse_supportedComparison_iff`), and
descended to `Type u`-indexed direct sums (`exists_weakApproximationData_of_max`, Stacks 079Q and
08F3). -/
@[paper Nee24 "3.2" "(iii, iv), affine, weak approximability of D_qc,T over spaces"]
theorem satisfiesStandardWA_space :
    SatisfiesStandardWA (Affine.space U) := by
  refine (satisfiesStandardWA_iff _).2 fun T hT hTc ↦ ?_
  obtain ⟨I, hI, rfl⟩ := exists_fg_eq_zeroLocusPoints U T hT hTc
  obtain ⟨W₀, hW₀⟩ := Affine.exists_weakApproximationData_of_fg _ I hI
  -- along `D_{V(I)}(R) ≌ D_{qc,V(I)}(h_U)`
  obtain ⟨e, _, _, _, _, _, he⟩ := exists_triangulatedEquivalence_supportedComparison U I hI
  -- the transported `t`-structure is the standard one
  refine exists_weakApproximationData_dqcZ_standard (Affine.space U) _ hT (W₀.transport e)
    fun Y ↦ ?_
  rw [WeakApproximationData.transport_t, transportTStructure_le, hW₀,
    Affine.powerTorsionStandardTStructure_le]
  exact he Y

end AffineBase

section Corollary

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- **Standard W.A. (Definition 5.3) is invariant under isomorphisms** of quasi-compact
quasi-separated algebraic spaces: Proposition 5.8, standard part
(`satisfiesStandardWA_of_isElementaryDistinguishedSquare`), applied to the elementary distinguished
square `(∅ ⊆ Y, e : X ≅ Y)`. -/
theorem satisfiesStandardWA_of_iso
    {X Y : AlgebraicSpaces B S hS} (e : X.1 ≅ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (h : SatisfiesStandardWA X) : SatisfiesStandardWA Y := by
  let U := emptySubspace Y
  have hUe : IsEmpty (points B S hS U.1.toFunctor) := isEmpty_points_emptySubspace Y
  have hsq : IsElementaryDistinguishedSquare B S hS Y.2 U.1 e.hom :=
    (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset B S hS) Y.2 U.1 U.2 X.2
      e.hom (Space.isOpenImmersion_of_isIso B S hS e.hom)
      (fun y _ ↦ pointsMap_surjective_of_isIso B S hS e.hom y)
  have hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor :=
    isQuasiCompactSpace_emptySubspace Y
  exact satisfiesStandardWA_of_isElementaryDistinguishedSquare
    hsq hYqc hYqs hUqc hXqc hXqs (satisfiesStandardWA_of_isEmpty _ hUe) h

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
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    SatisfiesStandardWA X := by
  refine qcqs_induction_of_isElementaryDistinguishedSquare SatisfiesStandardWA
    satisfiesStandardWA_of_iso satisfiesStandardWA_of_isEmpty
    (fun Y V Uo f hsq hYqc hYqs hUqc hUqs hVa hU ↦ ?_) X hXqc hXqs
  have hVqc := hVa.isQuasiCompactSpace
  have hVqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS B.contains_terminal hVa
  obtain ⟨T, hT, ⟨eV⟩⟩ := hVa
  have hY : SatisfiesStandardWA (edsEtale B S hS hsq) :=
    satisfiesStandardWA_of_iso (X := Affine.space T) (Y := edsEtale B S hS hsq) eV.symm
      (isQuasiCompact_yoneda_of_compact B S hS T inferInstance)
      (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS
        B.contains_terminal T hT)
      hVqc hVqs (satisfiesStandardWA_space T)
  exact satisfiesStandardWA_of_isElementaryDistinguishedSquare
    hsq hYqc hYqs hUqc hVqc hVqs hU hY

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), first claim, over algebraic spaces: for `X` a
quasi-compact quasi-separated algebraic space and every closed `S ⊆ |X|` with quasi-compact
complement, `D_{qc,S}(X)` is weakly approximable (`IsWeaklyApproximable.{u}`: LP26
Definition 2.1 with `Type u`-indexed direct sums).

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Suppose $S\subseteq
|X|$ is a closed subset with quasi-compact complement. Then $D_{\operatorname{qc},S}(X)$ is weakly
approximable.

As in LP26, from standard W.A. (`satisfiesStandardWA_of_qcqs`), which implies W.A. (Remark 5.4,
`satisfiesWA_of_satisfiesStandardWA`). -/
@[paper LP26 "cor:weak_approx_spaces" "(first claim)"]
theorem satisfiesWA_of_qcqs
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    SatisfiesWA X :=
  satisfiesWA_of_satisfiesStandardWA X (satisfiesStandardWA_of_qcqs X hXqc hXqs)

/-- **Corollary 1.2** (`cor:weak_approx_spaces`), second claim ("in particular", the case
`S = |X|`): for `X` quasi-compact and quasi-separated, `D_qc(X)` (AxiomMath's
`QuasicoherentDerivedCategory`) is weakly approximable (LP26 Definition 2.1 with `Type u`-indexed
direct sums).  From `satisfiesWA_of_qcqs` at `S = |X|` (closed, with empty complement), along the
triangulated equivalence `D_{qc,|X|}(X) ≌ D_qc(X)`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. […] In particular,
$D_{\operatorname{qc}}(X)$ is weakly approximable. -/
@[paper LP26 "cor:weak_approx_spaces" "(second claim)"]
theorem isWeaklyApproximable_dqc_of_qcqs
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    IsWeaklyApproximable.{u} (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
      by
  have h := (satisfiesWA_iff X).1 (satisfiesWA_of_qcqs X hXqc hXqs) Set.univ isClosed_univ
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
  exact (isWeaklyApproximable_iff_of_equivalence e).1 h

end Corollary

end FourierMukai.WeakApproximability
