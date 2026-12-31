/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/StrictlyPerfectTensorCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectTensorFlatPullbackBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist

/-!
# Coherent cohomology of `P ⊗^L H` with `P` strictly perfect

On an algebraic space `Z`, a bounded complex of coherent modules has coherent cohomology, and so
has `P ⊗^L H` for `P` a bounded complex of retracts of finite free modules and `H` with coherent
cohomology, when the structure sheaf of `Z` is coherent.

## Main results

* `AlgebraicGeometry.Space.derivedCategoryB_isCoherent_Q_of_isCoherent`
* `AlgebraicGeometry.Space.derivedCategoryB_isCoherent_tensor_of_strictlyPerfect`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (Z : AlgebraicSpaces B S hS)

/-- The objects of `D(𝒪_Z)` with coherent cohomology. -/
abbrev coherentDerivedObjects : ObjectProperty
    (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))) :=
  DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS Z.1 Z.2)

/-- Coherence, read on the modules of `ringedToposStructureRingSheaf`, is a weak Serre class. -/
theorem isWeakSerre_isCoherent_smallEtale :
    WeakSerre.IsWeakSerre (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
      (isCoherent.{u, u} B S hS Z.1 Z.2) :=
  isWeakSerre_isCoherent B S hS Z.1 Z.2

/-- The objects of `D(𝒪_Z)` with coherent cohomology form a triangulated subcategory. -/
instance coherentDerived_isTriangulated : (coherentDerivedObjects Z).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isWeakSerre_isCoherent_smallEtale Z)

/-- Having coherent cohomology is invariant under isomorphisms in `D(𝒪_Z)`. -/
instance coherentDerived_isClosedUnderIsomorphisms :
    (coherentDerivedObjects Z).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (isWeakSerre_isCoherent_smallEtale Z)

/-- **A bounded complex of coherent modules has coherent cohomology.** -/
theorem derivedCategoryB_isCoherent_Q_of_isCoherent
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hG : ∀ n, IsCoherent B S hS Z.1 Z.2 (G.X n)) :
    coherentDerivedObjects Z (DerivedCategory.Q.obj G) :=
  DCAG.ExtremalDegrees.prop_map_Q_of_terms (𝟭 _) (coherentDerivedObjects Z) G hGb fun i _ ↦
    (DerivedCategoryB.derivedCategoryBPlus_singleFunctor_obj _
      (isWeakSerre_isCoherent_smallEtale Z) (G.X i) (hG i)).2

/-- **`P ⊗^L H` has coherent cohomology** for `P` a bounded complex of retracts of finite free
modules and `H` with coherent cohomology. -/
theorem derivedCategoryB_isCoherent_tensor_of_strictlyPerfect
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) ℤ)
    (hP : ∀ j, IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)) (P.X j))
    (hPb : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (H : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)))
    (hH : coherentDerivedObjects Z H) :
    coherentDerivedObjects Z
      (((smallEtaleDerivedTensor B S hS Z).obj (DerivedCategory.Q.obj P)).obj H) := by
  let T := smallEtaleDerivedTensorProduct B S hS Z
  let : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).CommShift ℤ := T.commShift_left H
  have : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).IsTriangulated := T.exact_left H
  refine DCAG.ExtremalDegrees.prop_map_Q_of_terms
    ((smallEtaleDerivedTensor B S hS Z).flip.obj H) (coherentDerivedObjects Z) P hPb fun i _ ↦ ?_
  obtain ⟨n, ι, π, hιπ⟩ := hP i
  let O := SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)
  let sΦ := DerivedCategory.singleFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) 0 ⋙
    (smallEtaleDerivedTensor B S hS Z).flip.obj H
  have hunit : coherentDerivedObjects Z (sΦ.obj O) := by
    let e₀ := (smallEtaleDerivedTensor B S hS Z).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app O) ≪≫
      T.leftSingleUnitNatIso 0 ≪≫ shiftFunctorZero' _ (-0 : ℤ) (by simp)
    exact (coherentDerivedObjects Z).prop_of_iso (e₀.app H).symm hH
  have hfree : coherentDerivedObjects Z (sΦ.obj (⨁ fun _ : Fin n ↦ O)) :=
    (coherentDerivedObjects Z).prop_of_iso (sΦ.mapBiproduct fun _ : Fin n ↦ O).symm
      ((coherentDerivedObjects Z).prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ hunit)
  have hst :=
    DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _ (isWeakSerre_isCoherent_smallEtale Z)
  exact (coherentDerivedObjects Z).prop_of_retract
    ⟨sΦ.map ι, sΦ.map π, by rw [← sΦ.map_comp, hιπ, CategoryTheory.Functor.map_id]; rfl⟩ hfree

variable {Z} in
/-- Let `U` be affine and locally Noetherian and `p : U ⟶ Z` étale.  For `E` perfect and `𝒢^•` a
bounded complex of coherent modules on `Z`, `Lp^*(E ⊗^L 𝒢^•)` has coherent cohomology. -/
theorem coherentDerivedObjects_smallEtaleDerivedModulePullback_tensor {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [Fact (HasEtaleLocalProperty B S hS (schemeSpace U).obj
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (p : schemeSpace U ⟶ Z) (hp : IsEtale B S hS p.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Z.1 Z.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hG : ∀ n, IsCoherent B S hS Z.1 Z.2 (G.X n)) :
    coherentDerivedObjects (schemeSpace U) ((smallEtaleDerivedModulePullback B S hS p).obj
      (((smallEtaleDerivedTensor B S hS Z).obj E).obj (DerivedCategory.Q.obj G))) := by
  have hEU := isPerfect_smallEtaleDerivedModulePullback p E hE
  obtain ⟨P, hP, ⟨c, d, hc, hd⟩, ⟨eP⟩⟩ := hasStrictlyPerfectModel_of_isCompactObject_yoneda U
    ⟨_, qcohDerived_of_isPerfect_derivedCategoryB (schemeSpace U) _ hEU⟩
    (isCompactObject_of_isPerfect_yoneda U _ hEU)
  let G' := ((modulePullback B S hS p).mapHomologicalComplex (ComplexShape.up ℤ)).obj G
  have hG'c := derivedCategoryB_isCoherent_Q_of_isCoherent (schemeSpace U) G'
    (hGb.subset fun i hi h ↦ hi ((modulePullback B S hS p).map_isZero h))
    fun n ↦ isCoherent_modulePullback B S hS p (G.X n) (hG n)
  have := coherentDerived_isClosedUnderIsomorphisms (schemeSpace U)
  exact (coherentDerivedObjects (schemeSpace U)).prop_of_iso
    (smallEtaleDerivedModulePullbackTensorIsoOfIsEtale p hp E G eP).symm
    (derivedCategoryB_isCoherent_tensor_of_strictlyPerfect (schemeSpace U) P hP
      (P.finite_setOf_not_isZero_X c d) _ hG'c)

variable {Z} in
/-- **`E ⊗^L 𝒢^•` has coherent cohomology** on a locally Noetherian algebraic space, for `E` perfect
and `𝒢^•` a bounded complex of coherent modules. -/
theorem derivedCategoryB_isCoherent_tensor_of_isPerfect
    (hN : HasEtaleLocalProperty B S hS Z.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Z.1 Z.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hG : ∀ n, IsCoherent B S hS Z.1 Z.2 (G.X n)) :
    coherentDerivedObjects Z
      (((smallEtaleDerivedTensor B S hS Z).obj E).obj (DerivedCategory.Q.obj G)) := by
  set K := ((smallEtaleDerivedTensor B S hS Z).obj E).obj (DerivedCategory.Q.obj G)
  have hGc := derivedCategoryB_isCoherent_Q_of_isCoherent Z G hGb hG
  have hGq : QcohDerived B S hS Z (DerivedCategory.Q.obj G) := fun n ↦
    (hGc n).toIsQuasicoherentOnSite
  have hKq : QcohDerived B S hS Z K :=
    qcohDerived_smallEtaleDerivedTensor Z E _ (qcohDerived_of_isPerfect_derivedCategoryB Z E hE) hGq
  intro k
  refine isCoherent_of_isQuasicoherentOnSite_of_forall_affine_moduleFinite B S hS Z.1 Z.2 hN _
    (hKq k) fun A hA ↦ ?_
  let U₀ := (SmallEtale.toOver B S hS Z.1).obj A
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀) := hA
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U₀) :=
    isLocallyNoetherian_chart B S hS hN A
  have : Fact (HasEtaleLocalProperty B S hS (schemeSpace U₀).obj
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hasEtaleLocalProperty_of_representable B S hS _ _ U₀ (Iso.refl _) inferInstance⟩
  let p := chartToSpace B S hS Z A
  have hp := isEtale_chartToSpace B S hS Z A
  have hW :=
    coherentDerivedObjects_smallEtaleDerivedModulePullback_tensor (U := U₀) p hp E hE G hGb hG
  have hcoh : IsCoherent B S hS (yoneda.obj U₀) (isAlgebraicSpace_yoneda B S hS U₀)
      ((etaleModulePullback.{u, u} B S hS p hp).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Z.1 Z.2) k).obj K)) :=
    isCoherent_of_iso B S hS _ (smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale p hp K k ≪≫
      (modulePullbackIsoEtaleModulePullback B S hS p hp).app _) (hW k)
  exact moduleFinite_sections_of_isCoherent B S hS (yoneda.obj U₀)
    (isAlgebraicSpace_yoneda B S hS U₀) _ hcoh (V := idEtaleChart B S hS U₀) hA

end AlgebraicGeometry.Space

end
