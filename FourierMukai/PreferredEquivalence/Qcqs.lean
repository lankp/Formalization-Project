/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.PreferredEquivalence.Affine

/-!
# Quasi-compact quasi-separated algebraic spaces satisfy P.E.C. (GL26 Lemma A.9)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix A, **Lemma A.9** (`lem:preferred_eq_class`): every quasi-compact quasi-separated
algebraic space satisfies P.E.C. (`pec_of_qcqs`).  It is used in the form of a bound
(`detectsBelowUniformly_standardTStructure`): for a compact generator `G` of `D_{qc,T}(X)`, the
objects `Y` with `Hom(G[n], Y) = 0` for all `n ≥ 0` lie in one `D^{≥ A}`.

## The proof

By the induction principle Stacks 09IT (`AlgebraicGeometry.Space.qcqs_induction_on_enlargement`),
starting from the empty open subspace.

* The empty algebraic space satisfies P.E.C., as its derived category is zero (`pec_of_isEmpty`).
* For an elementary distinguished square `(U ⊆ W, f : V → W)` with `U`, `W` quasi-compact open
  subspaces, `V` affine and `U` satisfying P.E.C.: the affine `V` satisfies P.E.C. (Neeman 2024,
  Theorem 3.2 (iii); `pec_of_isAffineSpace`), hence so does `W` by GL26 Lemma A.8
  (`pec_of_isElementaryDistinguishedSquare`).

Stacks 09IT is stated for subfunctors of `X`, so two identifications are made, as for LP26
Corollary 1.2 (`WeakApproximability.satisfiesWA_of_qcqs`): the open part of the square is isomorphic
to the subspace `W₁` of the induction, and `⊤ ⊆ X` is isomorphic to `X`.  P.E.C. passes along an
isomorphism `X ≅ Y` (`pec_of_iso`) by Lemma A.8 for the square formed by the empty open subspace
of `Y` and the isomorphism.

## The affine case

[Nee24, Theorem 3.2(iii)] states that for a quasi-compact quasi-separated scheme `X` and a closed
`Z ⊆ X` with quasi-compact complement the standard `t`-structure on `D_{qc,Z}(X)` is in the
preferred equivalence class.  For the algebraic space `h_U` of an affine scheme `U` this is
`stdInPreferredClass_space` (`FourierMukai/PreferredEquivalence/Affine.lean`); an affine algebraic
space is isomorphic to some `h_U`.

## AxiomMath

The proof uses, besides the results of `pec_of_isElementaryDistinguishedSquare` and of the affine
case, Stacks 09IT, `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset` and
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.PreferredEquivalence

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open FourierMukai.AlgebraicSpace FourierMukai.WeakApproximability

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The empty space -/

/-- **The empty algebraic space satisfies P.E.C.**, as its derived category is zero: every
object of `D_{qc,T}(Y)` has cohomology sheaves with empty support (Stacks 04K5,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`). -/
theorem pec_of_isEmpty (Y : AlgebraicSpaces B S hS)
    (h : IsEmpty (points B S hS Y.1)) : PEC Y := by
  intro U j _ _ G _ _ tG _
  have hz : ∀ E : DqcZ Y (Set.range (pointsMap B S hS U.1 j.hom))ᶜ, IsZero E := fun E => by
    refine IsZero.of_full_of_faithful_of_isZero (ιZ Y _) E ?_
    have hH : ∀ i : ℤ, IsZero ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj E.obj.obj) := fun i =>
      ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) Y _).1
        (Set.eq_empty_of_isEmpty _)
    have : E.obj.obj.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i _ => hH i
    have : E.obj.obj.IsGE 1 := (DerivedCategory.isGE_iff _ _).2 fun i _ => hH i
    exact DerivedCategory.TStructure.t.isZero E.obj.obj 0 1
  exact ⟨1, one_pos, fun E _ => (tG.isLE_of_isZero (hz E) 0).le,
    fun E _ => ((WeakApproximability.standardTStructure Y _).isLE_of_isZero (hz E) 1).le⟩

/-! ### Lemma A.9 -/

section LemmaA9

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- **P.E.C. is invariant under isomorphisms** of quasi-compact quasi-separated algebraic spaces.
For `e : X ≅ Y`, the empty open subspace of `Y` and `e` form an elementary distinguished square
(`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset`: `e` is an open immersion
onto `|Y|`), whose open part satisfies P.E.C. (`pec_of_isEmpty`); GL26 Lemma A.8
(`pec_of_isElementaryDistinguishedSquare`) passes P.E.C. from `X` to `Y`. -/
theorem pec_of_iso
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (e : X.1 ≅ Y.1)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (h : PEC X) : PEC Y := by
  let U := emptySubspace Y
  have hUe : IsEmpty (points B S hS U.1.toFunctor) := isEmpty_points_emptySpace Y
  have hsq : IsElementaryDistinguishedSquare B S hS Y.2 U.1 e.hom :=
    (AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset B S hS) Y.2 U.1 U.2 X.2
      e.hom (Space.isOpenImmersion_of_isIso B S hS e.hom)
      (fun y _ => pointsMap_surjective_of_isIso B S hS e.hom y)
  have hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) Y.2 U.2 (by
    have hr : Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hUe.elim p
    rw [hr]
    exact isCompact_empty)
  have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ U.1.toFunctor :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ U.2.1 hYqs
      (isQuasiSeparated_of_mono' U.1.ι)
  exact pec_of_isElementaryDistinguishedSquare
    hZ
    hsq hYqc hYqs hUqc hUqs hXqc hXqs (pec_of_isEmpty _ hUe) h

/-- An affine algebraic space satisfies P.E.C. ([Nee24, Theorem 3.2(iii)]): it is isomorphic to
`h_U` for an affine scheme `U` (`stdInPreferredClass_space`, `pec_of_iso`). -/
theorem pec_of_isAffineSpace
    (hZ : B.Contains (⊤_ Scheme.{u})) (Y : AlgebraicSpaces B S hS)
    (hYa : IsAffineSpace B S hS Y.1) : PEC Y := by
  have hYqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hZ hYa
  have hYqc := hYa.isQuasiCompactSpace
  obtain ⟨U, hU, ⟨e⟩⟩ := hYa
  have hUqc : IsQuasiCompactSpace B S hS (Affine.space U).1 :=
    isQuasiCompact_yoneda_of_compact B S hS U inferInstance
  exact pec_of_iso hZ (X := Affine.space U) e.symm hUqc
    (AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS hZ U hU)
    hYqc hYqs (pec_of_forall_isClosed hUqc fun T hT hTc ↦ stdInPreferredClass_space U hZ T hT hTc)

/-- **Lemma A.9** (`lem:preferred_eq_class`).  Any quasi-compact quasi-separated algebraic space
satisfies P.E.C.

Proof: that of GL26 (module docstring).  `P(W)`: the quasi-compact open subspace `W` of `X`
satisfies P.E.C.  `P(∅)`: `pec_of_isEmpty`.  Step: for an elementary distinguished square
`(W₁ ⊆ W₂, f : V ⟶ W₂)` with `V` affine, the open part is isomorphic to `W₁`, which satisfies
P.E.C. (`P(W₁)`, `pec_of_iso`), the affine `V` satisfies P.E.C. (Neeman 2024, Theorem 3.2 (iii),
`pec_of_isAffineSpace`), so `W₂` does by Lemma A.8 (`pec_of_isElementaryDistinguishedSquare`).
Stacks 09IT gives `P(X)`.

Source statement: Any quasi-compact quasi-separated algebraic space satisfies P.E.C. -/
@[paper GL26 "lem:preferred_eq_class"]
theorem pec_of_qcqs
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    PEC X := by
  have qsSub : ∀ (W : Subfunctor X.1) (hW : IsAlgebraicSpace B S hS W.toFunctor),
      IsAbsolutelyQuasiSeparated B S hS hZ W.toFunctor := fun W hW =>
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hW hXqs (isQuasiSeparated_of_mono' W.ι)
  let P : Subfunctor X.1 → Prop := fun W => ∀ hW : IsOpenSubspace B S hS W,
    IsQuasiCompactSpace B S hS W.toFunctor → PEC ⟨W.toFunctor, hW.1⟩
  -- the base: the empty open subspace
  have hE : IsEmpty (points B S hS (emptySubspace X).1.toFunctor) := isEmpty_points_emptySpace X
  have hEqc : IsQuasiCompactSpace B S hS (emptySubspace X).1.toFunctor :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X.2 (emptySubspace X).2
      (by
      have hr : Set.range (pointsMap B S hS _ (emptySubspace X).1.ι) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ ⟨p, _⟩ => hE.elim p
      rw [hr]
      exact isCompact_empty)
  have hPE : P (emptySubspace X).1 := fun _ _ => pec_of_isEmpty _ hE
  -- the step: Lemma A.8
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
    -- the open part, isomorphic to `W₁`
    let eU : W₁.toFunctor ≅ (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      asIso (Subfunctor.toRange (Subfunctor.homOfLe hle))
    have hUqc := IsQuasiCompactSpace.of_iso B S hS hqc₁ eU
    have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ
        (Subfunctor.range (Subfunctor.homOfLe hle)).toFunctor :=
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hsq.isOpenSubspace.1
        (qsSub W₂ hW₂.1) (isQuasiSeparated_of_mono' (Subfunctor.range (Subfunctor.homOfLe hle)).ι)
    have hU : PEC (edsOpen B S hS hsq) :=
      pec_of_iso
        hZ (X := ⟨W₁.toFunctor, hW₁.1⟩) (Y := edsOpen B S hS hsq) eU hqc₁
        (qsSub W₁ hW₁.1) hUqc hUqs (hP₁ hW₁ hqc₁)
    -- the affine étale part (Neeman 2024, Theorem 3.2 (iii))
    have hVa : IsAffineSpace B S hS (edsEtale B S hS hsq).1 := hVaff
    have hY : PEC (edsEtale B S hS hsq) :=
      pec_of_isAffineSpace hZ
        (edsEtale B S hS hsq) hVa
    exact pec_of_isElementaryDistinguishedSquare
      hZ (X := X₂) hsq hqc₂ (qsSub W₂ hW₂.1) hUqc hUqs hVa.isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hZ hVa) hU hY
  -- Stacks 09IT
  have hTop := (AlgebraicGeometry.Space.qcqs_induction_on_enlargement B S hS) hZ X hXqc hXqs
    (emptySubspace X).1 (emptySubspace X).2 hEqc P hPE hstep
  have hTqc : IsQuasiCompactSpace B S hS (⊤ : Subfunctor X.1).toFunctor :=
    IsQuasiCompactSpace.of_iso B S hS hXqc (asIso (⊤ : Subfunctor X.1).ι).symm
  exact pec_of_iso
    hZ (X := ⟨(⊤ : Subfunctor X.1).toFunctor, (isOpenSubspace_top X.2).1⟩) (Y := X)
    (asIso (⊤ : Subfunctor X.1).ι) hTqc (qsSub ⊤ (isOpenSubspace_top X.2).1) hXqc hXqs
    (hTop (isOpenSubspace_top X.2) hTqc)

/-- **The coaisle of a compact generator is bounded below uniformly**: for `X` quasi-compact
quasi-separated, `T ⊆ |X|` closed with quasi-compact complement and `G` a compact generator of
`D_{qc,T}(X)`, there is `A` such that every `Y` with `Hom(G[n], Y) = 0` for all `n ≥ 0` lies in
`D^{≥ A}`.  This follows from [GL26, Lemma A.9] (`lem:preferred_eq_class`, `pec_of_qcqs`), applied
to the `t`-structure generated by `G`. -/
theorem detectsBelowUniformly_standardTStructure
    (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G : DqcZ X T) (hGc : IsCompactObject.{u} G) (hGg : IsZeroDetecting G) :
    DetectsBelowUniformly (standardTStructure X T) G := by
  have : HasCoproducts.{u} (DqcZ X T) := hasCoproducts X T hT
  have : LocallySmall.{u} (DqcZ X T) := locallySmall_dqcZ X T
  obtain ⟨tG, htG⟩ := exists_tStructure_le_zero_eq_coprod.{u} G
    ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).1 hGc)
  exact detectsBelowUniformly_of_tStructureEquivalent (standardTStructure X T) tG G htG
    ((pec_of_qcqs hZ X hXqc hXqs).stdInPreferredClass hZ hXqs T hT hTc G hGc hGg tG
      (ge_one_iff_of_le_zero_eq_coprod G tG htG))

end LemmaA9

end FourierMukai.PreferredEquivalence
