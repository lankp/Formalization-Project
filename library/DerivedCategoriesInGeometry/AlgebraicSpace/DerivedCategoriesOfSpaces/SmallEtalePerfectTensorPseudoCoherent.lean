/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtalePerfectTensorPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpaceDerivedCategoryPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectTensorFlatPullbackBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StrictlyPerfectTensorCoherent
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived

/-!
# `E ⊗^L K` is pseudo-coherent for `E` perfect and `K` pseudo-coherent on an algebraic space

Let `X` be an algebraic space. If `E` is a perfect and `K` a pseudo-coherent object of
`D(𝒪_X)`, then `E ⊗^L_{𝒪_X} K` is pseudo-coherent. This is the case of Stacks 09J9 (2) in which
the first factor is perfect, on the small étale site of `X`, for the derived tensor product
`AlgebraicGeometry.Space.smallEtaleDerivedTensor`.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`: `E ⊗^L K` is
  pseudo-coherent for `E` perfect and `K` pseudo-coherent, in `spaceDerivedCategory X`.
* `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_Q_of_isRetractOfFiniteFree`:
  `P ⊗^L K` is pseudo-coherent for `P` a bounded complex of retracts of finite free modules and
  `K` pseudo-coherent.
* `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_single_unit`: the case of a
  single term `𝒪_X`, and
  `isPseudoCoherent_smallEtaleDerivedTensor_single_of_isRetractOfFiniteFree` (same namespace):
  the case of a single term which is a retract of a finite free module.

## Implementation notes

All derived categories are the standard models, on which
`AlgebraicGeometry.Space.smallEtaleDerivedTensor` is defined. The intermediate results speak of
pseudo-coherence on `(smallEtaleRingedTopos B S hS X).toRingedSite`, the main result on
`smallEtaleRingedSite`; the two are the same ringed site.

## References

* [Stacks Project, Tag 09J9](https://stacks.math.columbia.edu/tag/09J9)
* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
* [Stacks Project, Tag 08FW](https://stacks.math.columbia.edu/tag/08FW)
* [Stacks Project, Tag 08H4](https://stacks.math.columbia.edu/tag/08H4)
* [Stacks Project, Tag 08H6](https://stacks.math.columbia.edu/tag/08H6)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (Z : AlgebraicSpaces B S hS)

/-- **`𝒪_Z ⊗^L H` is pseudo-coherent** for `H` pseudo-coherent. -/
theorem isPseudoCoherent_smallEtaleDerivedTensor_single_unit :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
    ∀ H : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)),
      RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite H →
        RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite
          (((smallEtaleDerivedTensor B S hS Z).obj ((DerivedCategory.singleFunctor _ 0).obj
            (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)))).obj H) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  have := RingedSite.isPseudoCoherentObject_isClosedUnderIsomorphisms
    (smallEtaleRingedTopos B S hS Z).toRingedSite
  intro H hH
  let e₀ := (smallEtaleDerivedTensor B S hS Z).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z))) ≪≫
    (smallEtaleDerivedTensorProduct B S hS Z).leftSingleUnitNatIso 0 ≪≫
      shiftFunctorZero' _ (-0 : ℤ) (by simp)
  exact ObjectProperty.prop_of_iso _ (e₀.app H).symm hH

/-- **`M ⊗^L H` is pseudo-coherent** for `M` a retract of a finite free `𝒪_Z`-module, placed in
degree `0`, and `H` pseudo-coherent. -/
theorem isPseudoCoherent_smallEtaleDerivedTensor_single_of_isRetractOfFiniteFree
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
    (hM : IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)) M) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
    ∀ H : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)),
      RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite H →
        RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite
          (((smallEtaleDerivedTensor B S hS Z).obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj
            H) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  have := RingedSite.isPseudoCoherentObject_isTriangulated
    (smallEtaleRingedTopos B S hS Z).toRingedSite
  have := RingedSite.isPseudoCoherentObject_isStableUnderRetracts
    (smallEtaleRingedTopos B S hS Z).toRingedSite
  intro H hH
  let T := smallEtaleDerivedTensorProduct B S hS Z
  let : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).CommShift ℤ := T.commShift_left H
  have : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).IsTriangulated := T.exact_left H
  obtain ⟨n, ι, π, hιπ⟩ := hM
  let O := SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)
  let sΦ := DerivedCategory.singleFunctor
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) 0 ⋙
    (smallEtaleDerivedTensor B S hS Z).flip.obj H
  have hunit : RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite
      (sΦ.obj O) :=
    isPseudoCoherent_smallEtaleDerivedTensor_single_unit Z H hH
  have hfree : RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite
      (sΦ.obj (⨁ fun _ : Fin n ↦ O)) :=
    ObjectProperty.prop_of_iso _ (sΦ.mapBiproduct fun _ : Fin n ↦ O).symm
      (ObjectProperty.prop_of_isLimit_fan _ (biproduct.isLimit _) fun _ ↦ hunit)
  exact ObjectProperty.prop_of_retract _
    ⟨sΦ.map ι, sΦ.map π, by rw [← sΦ.map_comp, hιπ, CategoryTheory.Functor.map_id]; rfl⟩ hfree

/-- **`P ⊗^L H` is pseudo-coherent** for `P` a bounded complex of retracts of finite free
`𝒪_Z`-modules and `H` pseudo-coherent, on the small étale site of an algebraic space `Z`. -/
theorem isPseudoCoherent_smallEtaleDerivedTensor_Q_of_isRetractOfFiniteFree
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)) ℤ)
    (hP : ∀ j, IsRetractOfFiniteFree
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Z)) (P.X j))
    (hPb : {i : ℤ | ¬ IsZero (P.X i)}.Finite) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
    ∀ H : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z)),
      RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite H →
        RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite
          (((smallEtaleDerivedTensor B S hS Z).obj (DerivedCategory.Q.obj P)).obj H) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  have := RingedSite.isPseudoCoherentObject_isTriangulated
    (smallEtaleRingedTopos B S hS Z).toRingedSite
  have := RingedSite.isPseudoCoherentObject_isStableUnderRetracts
    (smallEtaleRingedTopos B S hS Z).toRingedSite
  intro H hH
  let T := smallEtaleDerivedTensorProduct B S hS Z
  let : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).CommShift ℤ := T.commShift_left H
  have : ((smallEtaleDerivedTensor B S hS Z).flip.obj H).IsTriangulated := T.exact_left H
  exact DCAG.ExtremalDegrees.prop_map_Q_of_terms
    ((smallEtaleDerivedTensor B S hS Z).flip.obj H)
    (RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS Z).toRingedSite) P hPb
    fun i _ ↦
      isPseudoCoherent_smallEtaleDerivedTensor_single_of_isRetractOfFiniteFree Z (P.X i) (hP i)
        H hH

variable {Z} in
/-- Let `p : U ⟶ Z` be a morphism from an affine scheme, `E` a perfect and `K` a pseudo-coherent
object of `D(𝒪_Z)`.  Then `Lp^*(E ⊗^L K)` is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentFrom_smallEtaleDerivedModulePullback_tensor {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] (p : schemeSpace U ⟶ Z)
    (E K : spaceDerivedCategory B S hS Z) (hE : spaceIsPerfect B S hS Z E)
    (hK : letI := spaceHasDerivedCategory B S hS Z
      (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent K) (m : ℤ) :
    letI := spaceHasDerivedCategory B S hS Z
    letI := spaceHasDerivedCategory B S hS (schemeSpace U)
    (smallEtaleRingedSite B S hS (schemeSpace U).1 (schemeSpace U).2).IsPseudoCoherentFrom
      ((smallEtaleDerivedModulePullback B S hS p).obj
        (((smallEtaleDerivedTensor B S hS Z).obj E).obj K)) m := by
  let W := schemeSpace U
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS W))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))
  have hEW := isPerfect_smallEtaleDerivedModulePullback p E hE
  obtain ⟨P, hP, ⟨c, d, hc, hd⟩, ⟨eP⟩⟩ := hasStrictlyPerfectModel_of_isCompactObject_yoneda U
    ⟨_, qcohDerived_of_isPerfect _ _ _ W _ hEW⟩
    (isCompactObject_of_isPerfect_yoneda U _ hEW)
  have hK' : RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS W).toRingedSite
      ((smallEtaleDerivedModulePullback B S hS p).obj K) :=
    (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).2 fun n ↦
      isPseudoCoherentFrom_smallEtaleDerivedModulePullback_general p K n
        ((RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1 hK n)
  have hW := isPseudoCoherent_smallEtaleDerivedTensor_Q_of_isRetractOfFiniteFree W P hP
    (P.finite_setOf_not_isZero_X c d) _ hK'
  have := RingedSite.isPseudoCoherentObject_isClosedUnderIsomorphisms
    (smallEtaleRingedTopos B S hS W).toRingedSite
  exact (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1
    (ObjectProperty.prop_of_iso
      (RingedSite.isPseudoCoherentObject (smallEtaleRingedTopos B S hS W).toRingedSite)
      ((smallEtaleDerivedPullbackTensorIso p).app (E, K) ≪≫
        ((smallEtaleDerivedTensor B S hS W).mapIso eP).app _).symm hW) m

variable {Z} in
/-- **Stacks 09J9 (2), for a perfect factor, on an algebraic space.** Let `X` be an algebraic space.
If `E` is a perfect and `K` a pseudo-coherent object of `D(𝒪_X)`, then `E ⊗^L_{𝒪_X} K` is
pseudo-coherent. -/
theorem isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect
    (E K : spaceDerivedCategory B S hS Z) (hE : spaceIsPerfect B S hS Z E)
    (hK : letI := spaceHasDerivedCategory B S hS Z
      (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent K) :
    letI := spaceHasDerivedCategory B S hS Z
    (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent
      (((smallEtaleDerivedTensor B S hS Z).obj E).obj K) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  refine (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).2 fun m ↦ ?_
  refine isPseudoCoherentFrom_of_forall_isAffineChart _ m fun A hA ↦ ?_
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Z.1).obj A)) := hA
  exact isPseudoCoherentFrom_smallEtaleDerivedModulePullback_tensor
    (chartToSpace B S hS Z A) E K hE hK m

end AlgebraicGeometry.Space

end
