/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.HomClosedPoints
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RegularConnected
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StandardModelMonoidalClosed
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.Schemes.ResidueField

/-!
# Morphisms from the closed points detect bounded coherent complexes

Let $Y$ be a Noetherian Jacobson scheme with a dualizing complex.  A complex $R$ in
$D^b_{\mathrm{coh}}(Y)$ with $\operatorname{Hom}(\mathcal{O}_y, R[n]) = 0$ for every closed point
$y$ and every $n$ is zero.

## Main results

* `DCAG.Duality.TwistedInverseImageDuality.subsingleton_hom_pull_dual`: duality for a morphism $f$:
  if $\operatorname{Hom}(\mathbf{R}f_*F, M) = 0$, then $F \otimes \mathbf{L}f^*DM$ has no nonzero
  morphism to $f^!\omega$.
* `DCAG.Duality.TwistedInverseImageDuality.isZero_standard_of_forall_closedPoint`: the statement
  above.

## References

* [Stacks Project, Tag 0AU2](https://stacks.math.columbia.edu/tag/0AU2)
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

universe u

namespace DCAG.Duality.TwistedInverseImageDuality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance 10000] HasDerivedCategory.standard

section Formula

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  [CompactSpace X] [QuasiSeparatedSpace X] [IsNoetherian Y] {K : Std Y} (hK : IsDualizing K)

/-- Let $\omega$ be a dualizing complex on $Y$ and $D = \mathbf{R}\mathcal{H}om(-, \omega)$.  If
$\operatorname{Hom}(\mathbf{R}f_*F, M) = 0$, then
$\operatorname{Hom}(F \otimes \mathbf{L}f^*DM, f^!\omega) = 0$. -/
theorem subsingleton_hom_pull_dual {M : Std Y} (hM : plusCoh Y M) {F : Std X} (hF : qcoh X F)
    (h : Subsingleton ((push f).obj F ⟶ M)) :
    Subsingleton (((tensor X).obj F).obj ((pull f).obj (((sheafHom Y).obj (op M)).obj K)) ⟶
      (rightAdjointStd f).obj (dualizingObject hK)) := by
  have := isIso_projectionMap_of_qcoh f F _ hF (qcoh_dual hK M hM)
  have := isIso_bidual hK M hM
  let e₁ := adjunctionHomEquiv f (dualizingObject hK) _ (qcoh_tensor_pull f hK M hM F hF)
  let e₂ := (asIso (projectionMap f F (((sheafHom Y).obj (op M)).obj K))).homFromEquiv (Z := K)
  let e₃ := curry Y ((push f).obj F) (((sheafHom Y).obj (op M)).obj K) K
  let e₄ := (asIso (bidual Y K M)).homToEquiv (Z := (push f).obj F)
  exact @Equiv.subsingleton _ _ (((e₄.trans e₃).trans e₂).trans e₁).symm h

end Formula

/-- $\mathcal{O}_X[m] \otimes^{\mathbf{L}} G \cong G[m]$. -/
def shiftUnitTensorIso (X : Scheme.{u}) (G : Std X) (m : ℤ) :
    ((tensor X).obj ((derivedUnitObject X)⟦m⟧)).obj G ≅ G⟦m⟧ :=
  letI := (DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).commShift_left G
  (((ProjectionFormulaLocallySmall.standardTensorIso X).app _).app G).symm ≪≫
    (((DCAG.Cohomology.TorAmplitude.derTensor X.toRingedSpace).tensor.flip.obj G).commShiftIso
      m).app (derivedUnitObject X) ≪≫
        (shiftFunctor _ m).mapIso ((AlgebraicGeometry.dtenLeftUnitIso X).app G)

section Model

/-- Being a dualizing complex does not depend on the model of the derived category. -/
theorem isDualizingComplex_comparison_iff {Z : Scheme.{u}} [IsLocallyNoetherian Z] (M : Std Z) :
    @IsDualizingComplex Z _ (Scheme.Modules.hasDerivedCategory Z) ((comparison Z).functor.obj M) ↔
      IsDualizing M :=
  Iff.trans
    ⟨@isDualizingComplex_of_iso Z _ (Scheme.Modules.hasDerivedCategory Z) _ _
      ((Scheme.Modules.schemeModulesComparisonFunctorIso Z).app M),
    @isDualizingComplex_of_iso Z _ (Scheme.Modules.hasDerivedCategory Z) _ _
      ((Scheme.Modules.schemeModulesComparisonFunctorIso Z).app M).symm⟩
    (isDualizingComplex_modelEquiv_iff (HasDerivedCategory.standard _)
      (Scheme.Modules.hasDerivedCategory Z) M)

/-- The twisted inverse image of a dualizing complex under a proper morphism is dualizing. -/
theorem isDualizing_rightAdjointStd {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] {K : Std Y}
    (hK : IsDualizing K) : IsDualizing ((rightAdjointStd f).obj (dualizingObject hK)) :=
  (isDualizingComplex_comparison_iff _).1
    (@isDualizingComplex_of_iso X _ (Scheme.Modules.hasDerivedCategory X) _ _
      ((comparison X).counitIso.app _).symm
      (isDualizingComplex_properShriek f ⟨_, (dualizingObject hK).property⟩
        ((isDualizingComplex_comparison_iff K).2 hK)))

end Model

section Points

attribute [local instance] schemeModulesMonoidal

variable {Y : Scheme.{u}} [IsNoetherian Y] {K : Std Y} (hK : IsDualizing K)

/-- A dualizing complex on the spectrum of a field, given in the standard model, is a shift of the
structure sheaf. -/
theorem exists_iso_shift_of_isDualizing_field {L : Type u} [Field L]
    {ω : Std (Spec (.of L))} (hω : IsDualizing ω) :
    ∃ a : ℤ, Nonempty (ω ≅ (derivedUnitObject (Spec (.of L)))⟦a⟧) := by
  have : IsRegular (Spec (.of L)) := (AlgebraicGeometry.isRegular_spec_iff L).2 inferInstance
  obtain ⟨M, a, hM, ⟨e⟩⟩ := IsDualizingComplex.exists_isInvertible_iso_shift hω ‹_›
  obtain ⟨m⟩ := @AlgebraicGeometry.nonempty_iso_unit_of_isInvertible_spec_isLocalRing L _ _ M hM
  exact ⟨a, ⟨e ≪≫ (shiftFunctor _ a).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso m)⟩⟩

include hK in
/-- If a complex $R$ in $D^b_{\mathrm{coh}}(Y)$ receives only zero morphisms from the shifts of the
structure sheaf of a closed point $y$, then $y$ does not lie in the support of its dual. -/
theorem notMem_derivedSupp_dual {R : Std Y} (hR : boundedCoherentDerived Y R) {y : Y}
    (hy : IsClosed {y})
    (h : ∀ n : ℤ, Subsingleton ((push (Y.fromSpecResidueField y)).obj
      ((derivedUnitObject (Spec (Y.residueField y)))⟦n⟧) ⟶ R)) :
    y ∉ Scheme.Modules.derivedSupp (((sheafHom Y).obj (op R)).obj K) := by
  let i := Y.fromSpecResidueField y
  have : IsClosedImmersion i := Scheme.isClosedImmersion_fromSpecResidueField hy
  have hp : plusCoh Y R := ⟨hR.1.1, hR.2⟩
  let E := ((sheafHom Y).obj (op R)).obj K
  have hE := isPseudoCoherent_derivedSheafHom_of_isDualizingComplex hK hp
  have hi : IsDualizing ((rightAdjointStd i).obj (dualizingObject hK)) :=
    isDualizing_rightAdjointStd i hK
  obtain ⟨a, ⟨e⟩⟩ := exists_iso_shift_of_isDualizing_field hi
  have hz : IsZero ((pull i).obj E) := by
    rw [DerivedCategory.isZero_iff_forall_isZero_homology]
    intro j
    have hj := Scheme.Modules.isZero_homology_of_subsingleton_hom_derivedUnitObject_shift Y y
      ((pull i).obj E)
      (AlgebraicGeometry.DerivedFibreBetti.isPseudoCoherent_derivedPullback i E hE) (-j) ?_
    · rwa [neg_neg] at hj
    have h' := subsingleton_hom_pull_dual i hK hp (F := (derivedUnitObject _)⟦(a + j : ℤ)⟧)
      (qcoh_of_isCoherent _ (DerivedCategoryB.derivedCategoryB_shift_mem _
        (@WeakSerre.isWeakSerre_of_isWeakSerreClass _ _ _ _ (isWeakSerreClass_coherentModules _))
          (a + j)
          (boundedCoherentDerived_single
            DCAG.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit).2))
      (h _)
    let s := shiftFunctorAdd' (Std (Spec (Y.residueField y))) (-j) (a + j) a (by lia)
    have hf : (shiftFunctor (Std (Spec (Y.residueField y))) (a + j)).Faithful := inferInstance
    let c := shiftUnitTensorIso (Spec (Y.residueField y)) ((pull i).obj E) (a + j)
    let d := (s.app (derivedUnitObject (Spec (Y.residueField y)))).symm ≪≫ e.symm
    have h'' := (c.homCongr d.symm).symm.subsingleton
    have hi := hf.map_injective (X := (pull i).obj E)
      (Y := (derivedUnitObject (Spec (Y.residueField y)))⟦-j⟧)
    have h₃ (f g : (pull i).obj E ⟶ (derivedUnitObject (Spec (Y.residueField y)))⟦-j⟧) : f = g :=
      hi (h''.elim _ _)
    exact ⟨h₃⟩
  have := (Scheme.Modules.isZero_derivedPullback_Spec_iff i (E := E) (fun j ↦ ?_)
    (IsLocalRing.closedPoint _)).1 hz
  · exact fun hm ↦ this ((congrArg (· ∈ Scheme.Modules.derivedSupp E)
      (Scheme.fromSpecResidueField_apply _ _)).mpr hm)
  · exact (isCoherent_homology_derivedSheafHom_of_isDualizingComplex hK hR.2 j).isFiniteType

include hK in
/-- **Morphisms from the closed points detect bounded coherent complexes**, on a Noetherian Jacobson
scheme with a dualizing complex. -/
theorem isZero_standard_of_forall_closedPoint [JacobsonSpace Y] {R : Std Y}
    (hR : boundedCoherentDerived Y R)
    (h : ∀ y : Y, IsClosed {y} → ∀ n : ℤ, Subsingleton ((push (Y.fromSpecResidueField y)).obj
      ((derivedUnitObject (Spec (Y.residueField y)))⟦n⟧) ⟶ R)) : IsZero R := by
  have hp : plusCoh Y R := ⟨hR.1.1, hR.2⟩
  have := isIso_bidual hK R hp
  let E := ((sheafHom Y).obj (op R)).obj K
  have h₀ : IsZero E := by
    refine (Scheme.Modules.isZero_iff_derivedSupp_eq_empty (X := Y) E).2 ?_
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hs := Scheme.Modules.derivedSupp_eq_iUnion (X := Y) E
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hs ▸ hx)
    obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints ⟨x, hj⟩
      (AlgebraicGeometry.DevissageNoetherian.isClosed_supp_of_isCoherent _
        (isCoherent_homology_derivedSheafHom_of_isDualizingComplex hK hR.2 j)).isLocallyClosed
    refine notMem_derivedSupp_dual hK hR hc (h y hc) ?_
    exact hs ▸ Set.mem_iUnion.2 ⟨j, hy⟩
  have : ((sheafHom Y).flip.obj K).Additive := RingedSite.additive_derivedSheafHom_flip_obj _ K
  exact (((sheafHom Y).flip.obj K).map_isZero h₀.op).of_iso (asIso (bidual Y K R))

open DerivedPushforward DCAG.Perfect in
/-- **Morphisms from the closed points detect bounded coherent complexes**: a complex $R$ in
$D^b_{\mathrm{coh}}(Y)$ is zero if $\operatorname{Hom}(\mathcal{O}_y[n], R) = 0$ for all closed
points $y$ and all $n$. -/
theorem isZero_of_forall_closedPoint [JacobsonSpace Y] {K : Std Y} (hK : IsDualizing K)
    {R : @quasiCoherentDerivedCategory Y (Scheme.Modules.hasDerivedCategory Y)}
    (hR : boundedCoherent Y R)
    (h : ∀ y : Y, IsClosed {y} → ∀ (n : ℤ) (k : ((qcqsRestrictedDerivedPushforward
      (Y.fromSpecResidueField y)).obj (lineSingle (𝟙_ _) (isInvertible_tensorUnit _)))⟦n⟧ ⟶ R),
        k = 0) :
    IsZero R := by
  let G (Z : Scheme.{u}) := (derivedEquivalence (Scheme.Modules.hasDerivedCategory Z)
    (HasDerivedCategory.standard _)).functor
  suffices h₀ : IsZero ((G Y).obj R.obj) from ObjectProperty.isZero_fullSubcategory_of_isZero_obj
    ((IsZero.iff_id_eq_zero _).2 ((G Y).map_injective (h₀.eq_of_src _ _)))
  refine isZero_standard_of_forall_closedPoint hK ((boundedCoherentDerived_iff R).2 hR)
    fun y hy n ↦ ?_
  let i := Y.fromSpecResidueField y
  have : IsClosedImmersion i := Scheme.isClosedImmersion_fromSpecResidueField hy
  let : (push i).CommShift ℤ :=
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift
      i.toLRSHom.toShHom
  let e : (G Y).obj (((qcqsRestrictedDerivedPushforward i).obj
      (lineSingle (𝟙_ _) (isInvertible_tensorUnit _)))⟦n⟧).obj ≅
        (push i).obj ((derivedUnitObject (Spec (Y.residueField y)))⟦n⟧) :=
    (G Y).mapIso (((ObjectProperty.ι _).commShiftIso n).app _) ≪≫
      ((G Y).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      ((AnyModel.derivedPushforwardModelIso i (Scheme.Modules.hasDerivedCategory _)
        (Scheme.Modules.hasDerivedCategory _) (HasDerivedCategory.standard _)
          (HasDerivedCategory.standard _)).app _ ≪≫
        (push i).mapIso ((DCAG.DerivedModel.modelSingleFunctorIso _ _ 0).app _)) ≪≫
      (((push i).commShiftIso n).app _).symm
  have h₁ : Subsingleton ((((qcqsRestrictedDerivedPushforward i).obj
      (lineSingle (𝟙_ _) (isInvertible_tensorUnit _)))⟦n⟧).obj ⟶ R.obj) :=
    ⟨fun f g ↦ congrArg (·.hom) ((h y hy n (ObjectProperty.homMk f)).trans
      (h y hy n (ObjectProperty.homMk g)).symm)⟩
  have h₂ := ((G Y).map_surjective (X := (((qcqsRestrictedDerivedPushforward i).obj
    (lineSingle (𝟙_ _) (isInvertible_tensorUnit _)))⟦n⟧).obj) (Y := R.obj)).subsingleton
  exact (e.homFromEquiv (Z := (G Y).obj R.obj)).symm.subsingleton

end Points

end DCAG.Duality.TwistedInverseImageDuality
