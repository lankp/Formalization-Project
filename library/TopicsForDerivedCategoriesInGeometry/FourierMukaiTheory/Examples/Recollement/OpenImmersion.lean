/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CompactHomVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PerfectAtPoint
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.LocallySmall
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NonVacuity
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization

/-!
# The recollement of an open subspace, with three nonzero terms

Let `X` be a Noetherian algebraic space and `U ⊆ X` an open subspace that is neither empty nor
everything.  The recollement `D_qc(U) → D_qc(X) → D_{qc,X∖U}(X)` has three nonzero terms, and the
hypotheses of the gluing theorem for weakly approximable categories hold for it.  An example is
`X = Spec ℤ` with `U = Spec ℤ[1/2]`.

The categories `D_qc` have morphisms in `Type (u + 1)` and direct sums indexed by `Type u`; the
statements of [LP26] are for morphisms and direct sums in one universe, and hold for equivalent
categories with morphisms in `Type u`.

## Main definitions

* `DCAG.Examples.HasGluingSetupModel`: the gluing setup holds for categories equivalent to three
  given ones.

The *gluing setup* ([LP26, Setup 4.4]) is `DCAG.WeakApproximability.GluingSetup`: a recollement
`D_Z → D → D_U` with weakly approximable outer terms, a compact generator `G'` of `D` with
`Hom(G', G'[n]) = 0` for `n ≫ 0`, a compact generator of `D_U`, and `t`-structures and weak
approximation data that fit to them.

## Main results

* `DCAG.Examples.exists_recollement_openPointsSubspace`: the recollement.
* `DCAG.Examples.hasGluingSetupModel_openPointsSubspace`: its terms are not zero, and it
  satisfies the hypotheses of the gluing theorem.
* `DCAG.Examples.exists_isOpen_nonempty_compl_nonempty_specInt`: the open subset `2 ≠ 0`
  of `Spec ℤ`.
* `DCAG.Examples.exists_not_isZero_and_isWeaklyApproximable_and_isCoherent_dqcZ`: the
  objects of `D_qc(Spec ℤ)` supported on the closed point `2`.

### Hypotheses shown to hold together

* A recollement with weakly approximable outer terms and a compact generator `G` of the middle term
  with `Hom(G, G[n]) = 0` for `n ≫ 0`, and the gluing setup: the hypotheses of the gluing theorem
  `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement` and of the steps of its proof
  ([LP26, Theorem 1.1 and Sections 4 and 5]).
* A Noetherian algebraic space and a closed subset, neither empty nor everything, for which the
  category of the objects with support in it is not zero. This category is weakly approximable and
  coherent (`satisfiesWA_of_qcqs`, `isCoherent_dqcZ_of_isNoetherianSpace`, [LP26, Corollary 1.2]).
* The recollement of an open immersion, `exists_recollement_dqcZ_of_isOpenImmersion`
  ([GL26, Lemma A.4]).

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.WeakApproximability
open DCAG.WeakApproximability (GluingSetup)

namespace DCAG.Examples

universe w vZ uZ vD uD vU uU u

section Abstract

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DZ n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]
  [LocallySmall.{w} DZ] [LocallySmall.{w} D] [LocallySmall.{w} DU]
  [HasCoproducts.{w} DZ] [HasCoproducts.{w} D] [HasCoproducts.{w} DU]

variable (DZ D DU) in
omit [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU] [LocallySmall.{w} DZ]
  [LocallySmall.{w} D] [LocallySmall.{w} DU] [HasCoproducts.{w} DZ] [HasCoproducts.{w} D]
  [HasCoproducts.{w} DU] in
/-- The gluing setup `GluingSetup` holds for triangulated categories with morphisms in `Type w` and
direct sums indexed by `Type w` that are equivalent to `D_Z`, `D` and `D_U` as triangulated
categories. The first two weak approximation data of the setup show that the outer terms are weakly
approximable, and the setup contains a compact generator of the middle one, so that the hypotheses
of the gluing theorem `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement` hold as well
([LP26, Setup 4.4 and Theorem 1.1]). -/
def HasGluingSetupModel : Prop :=
  ∃ (DZ' : Type uZ) (D' : Type uD) (DU' : Type uU)
    (_ : Category.{w} DZ') (_ : Category.{w} D') (_ : Category.{w} DU')
    (_ : Preadditive DZ') (_ : Preadditive D') (_ : Preadditive DU')
    (_ : HasZeroObject DZ') (_ : HasZeroObject D') (_ : HasZeroObject DU')
    (_ : HasShift DZ' ℤ) (_ : HasShift D' ℤ) (_ : HasShift DU' ℤ)
    (_ : ∀ n : ℤ, (shiftFunctor DZ' n).Additive) (_ : ∀ n : ℤ, (shiftFunctor D' n).Additive)
    (_ : ∀ n : ℤ, (shiftFunctor DU' n).Additive)
    (_ : Pretriangulated DZ') (_ : Pretriangulated D') (_ : Pretriangulated DU')
    (_ : IsTriangulated DZ') (_ : IsTriangulated D') (_ : IsTriangulated DU')
    (_ : HasCoproducts.{w} DZ') (_ : HasCoproducts.{w} D') (_ : HasCoproducts.{w} DU'),
    Nonempty (GluingSetup DZ' D' DU') ∧
      (∃ (e : DZ ≌ DZ') (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated) ∧
      (∃ (e : D ≌ D') (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated) ∧
      ∃ (e : DU ≌ DU') (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated

/-- Let `D_Z → D → D_U` be a recollement of triangulated categories with `w`-small morphism types
and direct sums indexed by `Type w`, whose outer terms are weakly approximable, and let `G'` be a
compact generator of `D` with `Hom(G', G'[n]) = 0` for `n ≫ 0`.  Then the gluing setup `GluingSetup`
holds for equivalent categories ([LP26, Setup 4.4]). -/
theorem hasGluingSetupModel_of_recollement (R : Recollement DZ D DU)
    (hZ : IsWeaklyApproximable.{w} DZ) (hU : IsWeaklyApproximable.{w} DU)
    {G' : D} (hG'c : IsCompactAb.{w} G') (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0) :
    HasGluingSetupModel.{w} DZ D DU := by
  obtain ⟨DZ', _, _, _, _, _, _, eZ, _, _, _, _, _, _, hZ'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} DZ
  obtain ⟨D', _, _, _, _, _, _, eD, _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} D
  obtain ⟨DU', _, _, _, _, _, _, eU, _, _, _, _, _, _, hU'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} DU
  have := hZ' inferInstance
  have := hD' inferInstance
  have := hU' inferInstance
  have : HasCoproducts.{w} DZ' := hasCoproducts_of_equivalence eZ
  have : HasCoproducts.{w} D' := hasCoproducts_of_equivalence eD
  have : HasCoproducts.{w} DU' := hasCoproducts_of_equivalence eU
  have hWZ := (isWeaklyApproximable_iff_of_equivalence eZ).1 hZ
  have hWU := (isWeaklyApproximable_iff_of_equivalence eU).1 hU
  have ⟨WU⟩ := hWU
  obtain ⟨S, -⟩ := WeakApproximability.exists_gluingSetup (Recollement.transport eZ eD eU R)
    hWZ hWU (eD.functor.obj G')
    ((isCompactAb_functor_obj_iff eD G').2 hG'c)
    ((isZeroDetecting_functor_obj_iff eD G').2 hG'g)
    (by simpa only [homShift_vanishing_iff] using hG')
    WU.G WU.G_compact WU.G_isZeroDetecting
  exact ⟨DZ', D', DU', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨S⟩, ⟨eZ, inferInstance, inferInstance⟩, ⟨eD, inferInstance, inferInstance⟩,
    ⟨eU, inferInstance, inferInstance⟩⟩

end Abstract

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X U : AlgebraicSpaces B S hS}

attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology
attribute [local instance] isTriangulated_qcohDerived

section NotIsZero

/-- Let `X` be a Noetherian algebraic space and `T ⊆ |X|` a nonempty closed subset.  Then
`D_{qc,T}(X)` is not zero: it contains a perfect object supported at a closed point of `T`. -/
theorem exists_dqcZ_not_isZero (hX : IsNoetherianSpace X) {T : Set (points B S hS X.1)}
    (hT : IsClosed T) (hne : T.Nonempty) : ∃ E : DqcZ X T, ¬ IsZero E := by
  obtain ⟨x, hxT, hx⟩ := AlgebraicSpace.exists_isClosedPt_of_isClosed hX hT hne
  obtain ⟨P, hP, hPx⟩ := AlgebraicSpace.exists_perf_supp_eq_singleton hX hx
  have hqc : Dqc X P := (Perfectness.perf_le_dbCoh hX.1 P hP).1.2
  refine ⟨⟨⟨P, hqc⟩, (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset X T P).2
    (by rw [hPx]; simpa)⟩,
    fun h ↦ ?_⟩
  have h0 : IsZero P := (ιZ X T).map_isZero h
  have := BaseChange.supp_eq_empty_of_isZero h0
  rw [hPx] at this
  exact Set.singleton_ne_empty x this

end NotIsZero

variable {V : Set (Pts X)}

/-- **The recollement of an open subspace.**  Let `X` be a Noetherian algebraic space and `V ⊆ |X|`
open, with open subspace `j : U ⟶ X`.  There is a recollement
`D_qc(U) → D_qc(X) → D_{qc,X∖U}(X)` whose functor `D_qc(X) ⥤ D_qc(U)` is `Lj^*`
([GL26, Lemma A.4]). -/
theorem exists_recollement_openPointsSubspace (hX : IsNoetherianSpace X) (hV : IsOpen V) :
    ∃ R : Recollement (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) (DqcZ X Set.univ)
      (DqcZ X Vᶜ),
      Nonempty (R.iStar ⋙ ιZ _ Set.univ ≅
        ιZ X Set.univ ⋙ pull (openPointsSubspaceHom B S hS _ V hV)) := by
  have hU := Openness.isNoetherianSpace_openPointsSubspace V hV hX
  have hjqc : IsQuasiCompact B S hS (openPointsSubspaceHom B S hS _ V hV).hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hX.2.1 hU.1 _
  obtain ⟨R, -, hR, -⟩ := exists_recollement_dqcZ_of_isOpenImmersion hX.1 hX.2.1
    (openPointsSubspaceHom B S hS _ V hV) (Openness.isOpenImmersion_openPointsSubspaceHom V hV) hjqc
      Set.univ
    isClosed_univ (by simp)
  have h₂ : Set.univ ∩ (Set.range (pointsMap B S hS _ (openPointsSubspaceHom B S hS _ V hV).hom))ᶜ =
      Vᶜ :=
    (Set.univ_inter _).trans (congrArg _ (Openness.range_ptsMap_openPointsSubspaceHom V hV))
  have key : ∀ T, Set.univ ∩ (Set.range (pointsMap B S hS _
      (openPointsSubspaceHom B S hS _ V hV).hom))ᶜ = T → ∃ R : Recollement
        (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) (DqcZ X Set.univ) (DqcZ X T), Nonempty
          (R.iStar ⋙ ιZ _ Set.univ ≅
            ιZ X Set.univ ⋙ pull (openPointsSubspaceHom B S hS _ V hV)) := by
    rintro T rfl
    exact ⟨R, hR⟩
  exact key _ h₂

/-- Let `X` be a Noetherian algebraic space and `V ⊆ |X|` open, neither empty nor everything, with
open subspace `U`.  In every recollement `D_qc(U) → D_qc(X) → D_{qc,X∖U}(X)` the three terms are not
zero, the outer ones are weakly approximable, and `D_qc(X)` has a compact generator `G` with
`Hom(G, G[n]) = 0` for `n ≫ 0`.  So the gluing setup `GluingSetup` and the hypotheses of the gluing
theorem `isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement` hold for categories equivalent
to the three terms ([LP26, Setup 4.4 and Theorem 1.1]). -/
theorem hasGluingSetupModel_openPointsSubspace (hX : IsNoetherianSpace X) (hV : IsOpen V)
    (hne : V.Nonempty) (hne' : Vᶜ.Nonempty)
    (R : Recollement (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) (DqcZ X Set.univ)
      (DqcZ X Vᶜ)) :
    (∃ E : DqcZ (openPointsSubspace B S hS _ V hV) Set.univ, ¬ IsZero E) ∧
      (∃ E : DqcZ X Set.univ, ¬ IsZero E) ∧ (∃ E : DqcZ X Vᶜ, ¬ IsZero E) ∧
      IsWeaklyApproximable.{u} (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) ∧
      IsWeaklyApproximable.{u} (DqcZ X Vᶜ) ∧
      (∃ G : DqcZ X Set.univ, IsCompactObject.{u} G ∧ IsZeroDetecting G ∧
        ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G ⟶ G⟦n⟧, f = 0) ∧
      HasGluingSetupModel.{u} (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) (DqcZ X Set.univ)
        (DqcZ X Vᶜ) := by
  have hU := Openness.isNoetherianSpace_openPointsSubspace V hV hX
  have : TopologicalSpace.NoetherianSpace (points B S hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  have hWU := satisfiesWA_of_qcqs _ hU.1 hU.2.1 Set.univ isClosed_univ (by simp)
  have hWX := satisfiesWA_of_qcqs _ hX.1 hX.2.1 Set.univ isClosed_univ (by simp)
  have hWZ := satisfiesWA_of_qcqs _ hX.1 hX.2.1 Vᶜ hV.isClosed_compl
    (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨hc, ⟨G, -, hGc, hGg, -⟩, -⟩ :=
    dqcZ_compactlyGenerated X hX.1 hX.2.1 Set.univ isClosed_univ (by simp)
  have hG := (exists_hom_shift_eq_zero_of_recollement_dqcZ isClosed_univ isClosed_univ
    hV.isClosed_compl R hWU hWZ G hGc hGg).1 hWX
  have : HasCoproducts.{u} (DqcZ (openPointsSubspace B S hS _ V hV) Set.univ) :=
    hasCoproducts _ _ isClosed_univ
  have : HasCoproducts.{u} (DqcZ X Vᶜ) := hasCoproducts _ _ hV.isClosed_compl
  obtain ⟨v, hv⟩ := hne
  obtain ⟨y, -⟩ : v ∈ Set.range (ptsMap (openPointsSubspaceHom B S hS _ V hV)) := by
    rwa [Openness.range_ptsMap_openPointsSubspaceHom]
  exact ⟨exists_dqcZ_not_isZero hU isClosed_univ ⟨y, trivial⟩,
    exists_dqcZ_not_isZero hX isClosed_univ ⟨v, trivial⟩,
    exists_dqcZ_not_isZero hX hV.isClosed_compl hne', hWU, hWZ, ⟨G, hGc, hGg, hG⟩,
    hasGluingSetupModel_of_recollement R hWU hWZ
      ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb G).1 hGc) hGg hG⟩

/-! ### The integers with two inverted -/

/-- The algebraic space `Spec ℤ` is Noetherian. -/
theorem isNoetherianSpace_specInt (B : BigFppfSite.{0}) (hS : B.Contains (Spec (.of ℤ))) :
    IsNoetherianSpace
      (AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS)) :=
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B _ hS).obj (baseObject B _ hS)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of ℤ)))
  isNoetherian_yoneda_of_isNoetherian _

/-- The points of the algebraic space `Spec ℤ` at which `2` is invertible form an open subset that
is neither empty nor everything: the generic point lies in it, and the prime `(2)` does not.  So
`exists_recollement_openPointsSubspace` and `hasGluingSetupModel_openPointsSubspace` apply to
`Spec ℤ` and
`Spec ℤ[1/2]`. -/
theorem exists_isOpen_nonempty_compl_nonempty_specInt (B : BigFppfSite.{0})
    (hS : B.Contains (Spec (.of ℤ))) :
    ∃ V : Set (Pts (AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS))),
      IsOpen V ∧ V.Nonempty ∧ Vᶜ.Nonempty := by
  let e : Pts (AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS)) ≃ₜ PrimeSpectrum ℤ :=
    schemePointsHomeomorph B _ hS (baseObject B _ hS)
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  refine ⟨e ⁻¹' PrimeSpectrum.basicOpen (2 : ℤ),
    (PrimeSpectrum.basicOpen (2 : ℤ)).isOpen.preimage e.continuous,
    ⟨e.symm ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩, ⟨e.symm ⟨_, h2⟩, ?_⟩⟩
  · simp
  · simp

/-- The algebraic space `Spec ℤ`, as a definition that instance search does not unfold. -/
def intSpace (B : BigFppfSite.{0}) (hS : B.Contains (Spec (.of ℤ))) : AlgebraicSpaces B _ hS :=
  AlgebraicGeometry.yonedaSpace B _ hS (baseObject B _ hS)

/-- Let `T` be the closed subset of the algebraic space `X = Spec ℤ` where `2` vanishes; it is not
everything.  The category `D_{qc,T}(X)` is not zero, weakly approximable and coherent. -/
theorem exists_not_isZero_and_isWeaklyApproximable_and_isCoherent_dqcZ (B : BigFppfSite.{0})
    (hS : B.Contains (Spec (.of ℤ))) :
    let X := intSpace B hS
    let e : Pts X ≃ₜ PrimeSpectrum ℤ := schemePointsHomeomorph B _ hS (baseObject B _ hS)
    let T := e ⁻¹' PrimeSpectrum.zeroLocus {2}
    T ≠ Set.univ ∧ (∃ E : DqcZ X T, ¬ IsZero E) ∧ IsWeaklyApproximable.{0} (DqcZ X T) ∧
      IsCoherent.{0} (DqcZ X T) := by
  intro X e T
  have hX : IsNoetherianSpace X := isNoetherianSpace_specInt B hS
  have : TopologicalSpace.NoetherianSpace (points B _ hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B _ hS X.1 X.2 hX.1 hX.2.2
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two
  have hT : IsClosed T := (PrimeSpectrum.isClosed_zeroLocus {(2 : ℤ)}).preimage e.continuous
  have hc : _root_.IsCompact Tᶜ := TopologicalSpace.NoetherianSpace.isCompact _
  refine ⟨fun h ↦ ?_, exists_dqcZ_not_isZero hX hT ⟨e.symm ⟨_, h2⟩, by simp [T]⟩,
    satisfiesWA_of_qcqs X hX.1 hX.2.1 T hT hc,
    isCoherent_dqcZ_of_isNoetherianSpace X hX T hT hc⟩
  have h0 : e.symm ⟨⊥, Ideal.isPrime_bot⟩ ∈ T := h ▸ Set.mem_univ _
  simp [T] at h0

end DCAG.Examples
