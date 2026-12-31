/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedTensorClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedTensor.SheafTensorColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts

/-!
# `D_QCoh` of an algebraic space is closed under the derived tensor product

Let `X` be an algebraic space over a scheme `S`.  For `K` and `L` in `D_QCoh(𝒪_X)` the derived
tensor product `K ⊗^L L` lies in `D_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`

## References

* [Stacks Project, Tag 08F5](https://stacks.math.columbia.edu/tag/08F5)
* [Stacks Project, Tag 08F2](https://stacks.math.columbia.edu/tag/08F2)
* [Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] isGrothendieckAbelian_modules_ringUniverse

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a ring `R` in the universe `u`, the module `Shrink R` is `R`. -/
private def shrinkSelfIso (R : Type u) [CommRing R] :
    ModuleCat.of R (Shrink.{u} R) ≅ ModuleCat.of R R :=
  (Shrink.linearEquiv R R).toModuleIso

/-- If two objects of a distinguished triangle in `D(𝒪_X)` lie in `D_QCoh(𝒪_X)`, then so does the
third. -/
private theorem qcohDerived_two_out_of_three {X : AlgebraicSpaces B S hS}
    {Δ : Pretriangulated.Triangle (DerivedCategory (Modules.{u, u} B S hS X.1 X.2))}
    (hΔ : Δ ∈ Pretriangulated.distinguishedTriangles) :
    (QcohDerived B S hS X Δ.obj₁ → QcohDerived B S hS X Δ.obj₂ → QcohDerived B S hS X Δ.obj₃) ∧
    (QcohDerived B S hS X Δ.obj₁ → QcohDerived B S hS X Δ.obj₃ → QcohDerived B S hS X Δ.obj₂) ∧
    (QcohDerived B S hS X Δ.obj₂ → QcohDerived B S hS X Δ.obj₃ → QcohDerived B S hS X Δ.obj₁) :=
  ⟨(QcohDerived B S hS X).ext_of_isTriangulatedClosed₃ _ hΔ,
    (QcohDerived B S hS X).ext_of_isTriangulatedClosed₂ _ hΔ,
    (QcohDerived B S hS X).ext_of_isTriangulatedClosed₁ _ hΔ⟩

/-- On the algebraic space represented by an affine scheme with ring of global functions `R`, let
`K` be an object of `D_QCoh` and let `Φ(M)` be the derived associated module of an object `M` of
`D(R)`.  Then `K ⊗^L Φ(M)` lies in `D_QCoh`. -/
private theorem qcohDerived_smallEtaleDerivedTensor_representedAffineDerivedAssociated
    (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (K : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hK : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ K)
    (M : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) :
    QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
      (((smallEtaleDerivedTensor B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).obj
        K).obj ((representedAffineDerivedAssociated B S hS U).obj M)) := by
  set X : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  set T := smallEtaleDerivedTensorProduct B S hS X
  set Φ := representedAffineDerivedAssociated B S hS U
  set G : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ⥤ _ :=
    Φ ⋙ T.tensor.obj K
  have : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) G := fun I ↦
    have := (representedAffineDerivedAdjunction B S hS U).leftAdjoint_preservesColimits
    inferInstance
  refine (CochainComplex.KFlat.property_of_coproducts_of_two_out_of_three_of_shifts.{u, u}
    (R := Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))).2
    (fun M ↦ QcohDerived B S hS X (G.obj M)) ?_
      (fun Δ hΔ ↦ qcohDerived_two_out_of_three (G.map_distinguished Δ hΔ)) ?_ M
  · intro I Kf _ hKf
    have := isClosedUnderCoproducts_quasicoherentDerivedCategory B S hS X.1 X.2 I
      (fun Mf hMf ↦ isQuasicoherentOnSite_sigmaObj B S hS X.1 X.2 Mf hMf)
    exact (QcohDerived B S hS X).prop_of_isColimit
      (isColimitOfPreserves G (colimit.isColimit (Discrete.functor Kf))) (fun j ↦ hKf j.as)
  · intro k
    have e : G.obj (((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          (Shrink.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))))⟦k⟧) ≅ K⟦k⟧ :=
      G.mapIso ((shiftFunctor _ k).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
        (shrinkSelfIso _))) ≪≫
        (G.commShiftIso k).app _ ≪≫
        (shiftFunctor _ k).mapIso ((T.tensor.obj K).mapIso
          (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0) ≪≫ T.unitIso K)
    exact (QcohDerived B S hS X).prop_of_iso e.symm ((QcohDerived B S hS X).le_shift k K hK)

/-- On the algebraic space represented by an affine scheme, `D_QCoh` is closed under the derived
tensor product. -/
private theorem qcohDerived_smallEtaleDerivedTensor_represented
    (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (K L : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hK : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ K)
    (hL : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ L) :
    QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
      (((smallEtaleDerivedTensor B S hS
        (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)).obj
        K).obj L) := by
  obtain ⟨M, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := representedAffineDerivedAssociatedQcoh B S hS U)
    (⟨L, hL⟩ : QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
  have e' : (representedAffineDerivedAssociated B S hS U).obj M ≅ L :=
    (ObjectProperty.ι _).mapIso e
  exact (QcohDerived B S hS _).prop_of_iso
    (((smallEtaleDerivedTensor B S hS
      (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS)).obj K).mapIso e')
    (qcohDerived_smallEtaleDerivedTensor_representedAffineDerivedAssociated U K hK M)

/-- Let `X` be an algebraic space over a scheme `S`.  For `K` and `L` in `D_QCoh(𝒪_X)`, the derived
tensor product `K ⊗^L L` lies in `D_QCoh(𝒪_X)`. -/
@[stacks 08F5]
theorem qcohDerived_smallEtaleDerivedTensor (X : AlgebraicSpaces B S hS)
    (K L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : QcohDerived B S hS X K) (hL : QcohDerived B S hS X L) :
    QcohDerived B S hS X (((smallEtaleDerivedTensor B S hS X).obj K).obj L) := by
  suffices h : ∀ A : SmallEtale B S hS X.1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A)) →
      DerivedQuasicoherentPullback B S hS (chartToSpace B S hS X A)
        (isEtale_chartToSpace B S hS X A) (((smallEtaleDerivedTensor B S hS X).obj K).obj L) from
    fun n ↦ isQuasicoherentOnSite_of_forall_affine_chart B S hS _ fun A hA ↦
      (derivedQuasicoherentPullback_iff B S hS _ _ _).1 (h A hA) n
  intro A hA
  set φ := chartToSpace B S hS X A
  have e := (smallEtaleDerivedModulePullbackIsoEtale B S hS φ
      (isEtale_chartToSpace B S hS X A)).symm.app
      (((smallEtaleDerivedTensor B S hS X).obj K).obj L) ≪≫
    (smallEtaleDerivedPullbackTensorIso φ).app (K, L)
  exact (QcohDerived B S hS (chartSpace B S hS X A)).prop_of_iso e.symm
    (qcohDerived_smallEtaleDerivedTensor_represented ((SmallEtale.toOver B S hS X.1).obj A) _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ φ K hK)
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ φ L hL))

end AlgebraicGeometry.Space
