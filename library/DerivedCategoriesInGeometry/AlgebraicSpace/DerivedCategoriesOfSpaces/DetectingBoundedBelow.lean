/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DetectingBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.KoszulTruncatedOrthogonality
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedGlobalSectionsCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePullbackGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectTensorFlatPullbackBound
import Preliminaries.Tags.StacksAttribute

/-!
# Detecting boundedness below on a quasi-compact quasi-separated algebraic space

Let `X` be a quasi-compact and quasi-separated algebraic space and `E` an object of
`D_QCoh(𝒪_X)`. If for every perfect object `P` of `D(𝒪_X)` the groups `Hom(P[-i], E)` vanish for
`i ≪ 0`, then `E` is bounded below. This is the implication "(7) ⇒ (1)" of Stacks 0GFI.

## Main results

* `AlgebraicGeometry.Space.exists_isLE_of_isPerfect`: a perfect object on a quasi-compact
  algebraic space is bounded above.

## References

* [Stacks Project, Tag 0GFI](https://stacks.math.columbia.edu/tag/0GFI)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Homology of `M` vanishes if that of its pullback along a faithful étale `w` does. -/
private theorem isZero_homology_of_isZero_homology_pullback {X Y : AlgebraicSpaces B S hS}
    (w : Y ⟶ X) (hw : IsEtale B S hS w.hom) [(modulePullback B S hS w).Faithful]
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    {N : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)}
    (e : (smallEtaleDerivedModulePullback B S hS w).obj M ≅ N) (k : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ k).obj N)) :
    IsZero ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) k).obj M) := by
  have hz := (h.of_iso ((DerivedCategory.homologyFunctor _ k).mapIso e)).of_iso
    (smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale w hw M k).symm
  exact (IsZero.iff_id_eq_zero _).2 ((modulePullback B S hS w).map_injective (hz.eq_of_src _ _))

/-- **A perfect object of `D(𝒪_X)` is bounded** when `X` is quasi-compact. -/
theorem exists_isGE_isLE_of_isPerfect {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    ∃ a b : ℤ, E.IsGE a ∧ E.IsLE b := by
  obtain ⟨U, φ, hUa, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hUa
  let w : schemeSpace U ⟶ X := ObjectProperty.homMk φ
  have hw : IsEtale B S hS w.hom := het
  have := faithful_modulePullback B S hS U w hw hsurj
  have hEW := isPerfect_smallEtaleDerivedModulePullback w E hE
  obtain ⟨P, hP, ⟨c, d, hc, hd⟩, ⟨eP⟩⟩ := hasStrictlyPerfectModel_of_isCompactObject_yoneda U
    ⟨_, qcohDerived_of_isPerfect_derivedCategoryB (schemeSpace U) _ hEW⟩
    (isCompactObject_of_isPerfect_yoneda U _ hEW)
  have key : ∀ k : ℤ, IsZero ((DerivedCategory.homologyFunctor _ k).obj (DerivedCategory.Q.obj P)) →
      IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) k).obj E) := fun k hPk =>
    isZero_homology_of_isZero_homology_pullback w hw E eP k hPk
  have hPc : (DerivedCategory.Q.obj P).IsGE c := by
    rw [DerivedCategory.isGE_Q_obj_iff]
    have := hc
    infer_instance
  have hPd : (DerivedCategory.Q.obj P).IsLE d := by
    rw [DerivedCategory.isLE_Q_obj_iff]
    have := hd
    infer_instance
  refine ⟨c, d, ?_, ?_⟩
  · rw [DerivedCategory.isGE_iff] at hPc ⊢
    exact fun k hk => key k (hPc k hk)
  · rw [DerivedCategory.isLE_iff] at hPd ⊢
    exact fun k hk => key k (hPd k hk)

/-- **A perfect object of `D(𝒪_X)` is bounded above** when `X` is quasi-compact. -/
theorem exists_isLE_of_isPerfect {X : AlgebraicSpaces B S hS} (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    ∃ m : ℤ, E.IsLE m :=
  let ⟨_, b, _, hb⟩ := exists_isGE_isLE_of_isPerfect hX E hE
  ⟨b, hb⟩

/-- `Hom(P[-i], E)` and `Hom(P, E[i])` vanish together. -/
theorem subsingleton_hom_shift_neg_iff {X : AlgebraicSpaces B S hS}
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (i : ℤ) :
    Subsingleton (P⟦-i⟧ ⟶ E) ↔ Subsingleton (P ⟶ E⟦i⟧) :=
  ((shiftEquiv' (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (-i) i
    (by omega)).toAdjunction.homEquiv P E).subsingleton_congr

/-- A perfect object `G` of `D(𝒪_X)` such that an object `E` of `D_QCoh(𝒪_X)` receiving no nonzero
morphism from any shift of `G` is zero is a compact weak generator of `D_QCoh(𝒪_X)`. -/
theorem isCompactObject_and_isWeakTriangulatedGenerator_of_isPerfect (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal X.1)
    (G : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hG : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect G)
    (hgen : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      (∀ n : ℤ, Subsingleton (G⟦n⟧ ⟶ E.obj)) → IsZero E.obj) :
    IsCompactObject.{u} (⟨G, qcohDerived_of_isPerfect_derivedCategoryB X G hG⟩ :
        QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) ∧
      (ObjectProperty.singleton (⟨G, qcohDerived_of_isPerfect_derivedCategoryB X G hG⟩ :
        QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)).IsWeakTriangulatedGenerator := by
  refine ⟨isCompactObject_of_isPerfect X hqc hqs _ hG, fun K hK => ?_⟩
  let ι := (QcohDerived B S hS X).ι
  refine ObjectProperty.isZero_fullSubcategory_of_isZero_obj (hgen K fun n => ⟨fun a b => ?_⟩)
  have key : ∀ x : G⟦n⟧ ⟶ K.obj, x = 0 := fun x => by
    let G' : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
      ⟨G, qcohDerived_of_isPerfect_derivedCategoryB X G hG⟩
    have h0 := hK (ι.preimage ((ι.commShiftIso n).hom.app G' ≫ x))
      ⟨G', n, Iso.refl _, (ObjectProperty.singleton_iff _ _).2 rfl⟩
    have h1 : (ι.commShiftIso n).hom.app G' ≫ x = 0 := by
      have := congrArg ι.map h0
      rwa [Functor.map_preimage, Functor.map_zero] at this
    exact (cancel_epi ((ι.commShiftIso n).hom.app G')).1 (h1.trans comp_zero.symm)
  rw [key a, key b]

/-- **`Hom(𝒪_X[0], R𝓗om(P, E)[i]) = Hom(P, E[i])`**, as an equivalence of types: the shift
adjunction, Stacks 08J8, the compatibility of `- ⊗^L P` with the shift and `𝒪_X[0] ⊗^L P ≅ P`. -/
def homUnitShiftSmallEtaleDerivedSheafHomEquiv (X : AlgebraicSpaces B S hS)
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (i : ℤ) :
    ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj
        (SheafOfModules.unit
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ⟶
      (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E)⟦i⟧) ≃ (P ⟶ E⟦i⟧) :=
  let T := smallEtaleDerivedTensorProduct B S hS X
  letI : ((smallEtaleDerivedTensor B S hS X).flip.obj P).CommShift ℤ := T.commShift_left P
  let O := (DerivedCategory.singleFunctor (Modules.{u, u} B S hS X.1 X.2) 0).obj
    (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))
  let lu : ((smallEtaleDerivedTensor B S hS X).flip.obj P).obj O ≅ P :=
    ((smallEtaleDerivedTensor B S hS X).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _)).app P ≪≫
      (T.leftSingleUnitNatIso 0).app P ≪≫ (shiftFunctorZero' _ (-0 : ℤ) (by simp)).app P
  let e₃ : ((smallEtaleDerivedTensor B S hS X).flip.obj P).obj (O⟦-i⟧) ≅ P⟦-i⟧ :=
    (((smallEtaleDerivedTensor B S hS X).flip.obj P).commShiftIso (-i)).app O ≪≫
      (shiftFunctor _ (-i)).mapIso lu
  ((shiftEquiv' (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (-i) i
      (by omega)).toAdjunction.homEquiv O _).symm.trans
    (((smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).homEquiv _ E).symm.trans
      ((Iso.homCongr e₃ (Iso.refl E)).trans
        ((shiftEquiv' (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (-i) i
          (by omega)).toAdjunction.homEquiv P E)))

/-- **`P ⊗^L E` is bounded below uniformly in `E`** for a perfect `P` on a quasi-compact `X`: there
is `c` with `P ⊗^L E ∈ D^{≥ a + c}` whenever `E ∈ D^{≥ a}`. -/
theorem exists_isGE_smallEtaleDerivedTensor_of_isPerfect {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1)
    (P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) P) :
    ∃ c : ℤ, ∀ (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a : ℤ), E.IsGE a →
      (((smallEtaleDerivedTensor B S hS X).obj P).obj E).IsGE (a + c) := by
  obtain ⟨U, φ, hUa, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hUa
  let w : schemeSpace U ⟶ X := ObjectProperty.homMk φ
  have hw : IsEtale B S hS w.hom := het
  have := faithful_modulePullback B S hS U w hw hsurj
  have hPW := isPerfect_smallEtaleDerivedModulePullback w P hP
  obtain ⟨Q, hQ, ⟨c, d, hc, hd⟩, ⟨eQ⟩⟩ := hasStrictlyPerfectModel_of_isCompactObject_yoneda U
    ⟨_, qcohDerived_of_isPerfect_derivedCategoryB (schemeSpace U) _ hPW⟩
    (isCompactObject_of_isPerfect_yoneda U _ hPW)
  have hQb : {i : ℤ | ¬ IsZero (Q.X i)}.Finite :=
    (Set.finite_Icc c d).subset fun i hi =>
      ⟨not_lt.1 fun h => hi (Q.isZero_of_isStrictlyGE c i h),
        not_lt.1 fun h => hi (Q.isZero_of_isStrictlyLE d i h)⟩
  refine ⟨c, fun E a hE => ?_⟩
  let TW := smallEtaleDerivedTensorProduct B S hS (schemeSpace U)
  let EW := (smallEtaleDerivedModulePullback B S hS w).obj E
  let OW := (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (schemeSpace U).1
      (schemeSpace U).2).O))
  have hEW : EW.IsGE a := by
    rw [DerivedCategory.isGE_iff] at hE ⊢
    intro k hk
    exact ((modulePullback B S hS w).map_isZero (hE k hk)).of_iso
      (smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale w hw E k)
  have hHL : (((smallEtaleDerivedTensor B S hS (schemeSpace U)).obj EW).obj OW).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso (TW.unitIso EW).symm a
  have hW := isGE_smallEtaleDerivedTensor_tensor_of_strictlyPerfect Q hQ hQb c
    (fun i hi => Q.isZero_of_isStrictlyGE c i hi) EW OW a hHL
  let M := ((smallEtaleDerivedTensor B S hS X).obj P).obj E
  let e : (smallEtaleDerivedModulePullback B S hS w).obj M ≅
      ((smallEtaleDerivedTensor B S hS (schemeSpace U)).obj
        (((smallEtaleDerivedTensor B S hS (schemeSpace U)).obj (DerivedCategory.Q.obj Q)).obj
          EW)).obj OW :=
    (smallEtaleDerivedPullbackTensorIso w).app (P, E) ≪≫
      ((smallEtaleDerivedTensor B S hS (schemeSpace U)).mapIso eQ).app _ ≪≫
      (TW.unitIso _).symm
  rw [DerivedCategory.isGE_iff] at hW ⊢
  intro k hk
  exact isZero_homology_of_isZero_homology_pullback w hw M e k (hW k (by omega))

/-- **`P ⊗^L E` is bounded above** for a perfect `P` on a quasi-compact `X` and `E` bounded
above. -/
theorem exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1)
    (P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) P)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (a : ℤ) (hE : E.IsLE a) :
    ∃ m : ℤ, (((smallEtaleDerivedTensor B S hS X).obj P).obj E).IsLE m := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE E a
  obtain ⟨m, hm⟩ := exists_isLE_smallEtaleDerivedTensor_of_isPerfect hX P hP K a
    (fun i hi => K.isZero_of_isStrictlyLE a i hi)
  refine ⟨m, ?_⟩
  rw [DerivedCategory.isLE_iff] at hm ⊢
  intro q hq
  exact (hm q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    (((smallEtaleDerivedTensor B S hS X).obj P).mapIso eK))

end AlgebraicGeometry.Space

end
