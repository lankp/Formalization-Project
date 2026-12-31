/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.Duality.CompactGeneration.QcqsPerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmpleNonvanishing.TwistOrthogonalVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.DirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackBraided
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorExact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AnyModelRightAdjoint.QcqsRightAdjointAnyModel
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonGeneration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.AmpleEmbedding
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.InvertibleTwistDerived
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import TriangulatedCategories.Generation.InvertibleGenerators

/-!
# Generation by the high powers of an ample invertible module

Let `X` be a quasi-compact scheme with an ample invertible module `ℒ`, and `N` an integer. The
powers `ℒ^{-l}` with `l ≥ N` generate `D_QCoh(𝒪_X)`, because every quasi-coherent module of finite
type is a quotient of a finite sum of such powers. The powers `ℒ^l` with `l ≥ N` generate it as
well: an object receiving no morphism from the shifts of these is zero.

## Main definitions

* `AlgebraicGeometry.tensorPowQCoh`: the object `ℒ^a[0]` of `D_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.isWeakTriangulatedGenerator_tensorPowQCohSmall_neg`: the powers `ℒ^{-l}`,
  `l ≥ N`, detect zero.
* `AlgebraicGeometry.localizingClosure_tensorPowQCoh`: the powers `ℒ^l`, `l ≥ N`, generate
  `D_QCoh(𝒪_X)` as a localizing subcategory.

## References

* [Bal09, Lemmas 5.6 and 7.12]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open DCAG.Ample DCAG.Duality

universe w u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- For an ample invertible module `ℒ` and an integer `N`, a quasi-coherent module of finite type is
a quotient of a finite direct sum of copies of `ℒ^{-n}` for some `n ≥ N`. -/
theorem exists_epi_tensorPowModule_neg_of_isAmple (hL : IsAmple X L) (N : ℤ)
    (F : X.Modules) (hF : F.IsQuasicoherent) (hF' : SheafOfModules.IsFiniteType.{u, u, u} F) :
    ∃ (n : ℤ) (r : ℕ), N ≤ n ∧
      ∃ φ : (∐ fun _ : Fin r ↦ tensorPowModule X L (-n)) ⟶ F, Epi φ := by
  obtain ⟨n₀, hgen⟩ :=
    DCAG.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL F hF hF'
  obtain ⟨σ, hσ⟩ := hgen (max n₀ N) (le_max_left _ _)
  have : Finite σ.I := hσ
  obtain ⟨b, hb, p, hp, -⟩ := DCAG.AmpleGlobalGeneration.exists_epi_biproduct_of_epi_free L
    (max n₀ N) F ((SheafOfModules.freeHomEquiv _).symm σ.s) σ.epi
  have : HasBiproduct fun _ : σ.I ↦ tensorPowModule X L (-(max n₀ N)) := ⟨⟨b, hb⟩⟩
  let M := tensorPowModule X L (-(max n₀ N))
  let e : (∐ fun _ : Fin (Nat.card σ.I) ↦ M) ≅ b.pt :=
    Sigma.whiskerEquiv (g := fun _ : σ.I ↦ M) (Finite.equivFin σ.I).symm (fun _ ↦ Iso.refl M) ≪≫
      (coproductIsCoproduct _).coconePointUniqueUpToIso hb.isColimit
  exact ⟨max n₀ N, _, le_max_right _ _, e.hom ≫ p, inferInstance⟩

/-- An object of `D_QCoh(𝒪_X)` receives only zero morphisms from a shift of `M[0]` if and only if it
does so in `D(𝒪_X)` from the shift of the complex `M[0]`, for any model of the derived category. -/
theorem forall_hom_shift_single_eq_zero_iff [HasDerivedCategory.{w} X.Modules] (M : X.Modules)
    (hM : DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)
        ((DerivedCategory.singleFunctor X.Modules 0).obj M))
    (K : quasiCoherentDerivedCategory X) (n : ℤ) :
    (∀ f : (⟨_, hM⟩ : quasiCoherentDerivedCategory X)⟦n⟧ ⟶ K, f = 0) ↔
      ∀ f : (DerivedCategory.Q.obj ((CochainComplex.singleFunctor X.Modules 0).obj M))⟦n⟧ ⟶ K.obj,
        f = 0 := by
  let j := (shiftFunctor _ n).mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app M)
  refine (ObjectProperty.forall_hom_shift_eq_zero_iff _ _ _ n).trans
    ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · exact (cancel_epi j.hom).1 ((h _).trans comp_zero.symm)
  · exact (cancel_epi j.inv).1 ((h _).trans comp_zero.symm)

section LocallySmall

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The object `ℒ^a[0]` of `D_QCoh(𝒪_X)`, for the derived category with small morphisms. -/
noncomputable def tensorPowQCohSmall (a : ℤ) : quasiCoherentDerivedCategory X :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L a),
    DerivedPushforward.derivedCategoryB_singleFunctor_obj _ inferInstance⟩

/-- The unit `𝒪_X[0]` of `D_QCoh(𝒪_X)` is `ℒ^a[0] ⊗ ℒ^{-a}[0]`. -/
noncomputable def tensorPowQCohSmallTensorIso (a : ℤ) :
    tensorPowQCohSmall L a ⊗ tensorPowQCohSmall L (-a) ≅ 𝟙_ (quasiCoherentDerivedCategory X) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (derivedTensorSingleSingleIsoOfFlat _ _
        (DCAG.AmpleNonvanishing.isFlat_tensorPowModule X L (-a)) 0 ≪≫
      (DerivedCategory.singleFunctor X.Modules 0).mapIso
        (tensorPowModuleAddIso X L a (-a) ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫
          tensorPowModuleZeroIso X L))

/-- The objects `ℒ^a[0]` are compact. -/
theorem isCompactObject_tensorPowQCohSmall [CompactSpace X] [QuasiSeparatedSpace X] (a : ℤ) :
    IsCompactObject.{u} (tensorPowQCohSmall L a) :=
  DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect X _
    ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace _).2
      (isPerfect_singleFunctor_of_isFiniteLocallyFree X _
        (DCAG.Algebraization.isFiniteLocallyFree_tensorPowModule L a)))

/-- The powers `ℒ^{-l}` with `l ≥ N` detect zero in `D_QCoh(𝒪_X)`. -/
theorem isWeakTriangulatedGenerator_tensorPowQCohSmall_neg [CompactSpace X] [QuasiSeparatedSpace X]
    (hL : IsAmple X L) (N : ℤ) :
    (ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦
      tensorPowQCohSmall L (-(N + l.down))).IsWeakTriangulatedGenerator := by
  intro K hK
  rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff] at hK
  refine DCAG.AmpleNonvanishing.isZero_of_hom_single_eq_zero X L hL
    (fun M ↦ ∃ l : ℕ, M = tensorPowModule X L (-(N + l))) (fun F hF hF' ↦ ?_) K ?_
  · obtain ⟨n, r, hn, φ, hφ⟩ := exists_epi_tensorPowModule_neg_of_isAmple L hL N F hF hF'
    exact ⟨r, _, fun _ ↦ ⟨(n - N).toNat, by rw [Int.toNat_of_nonneg (by lia)]; simp⟩, φ, hφ⟩
  · rintro _ ⟨l, rfl⟩ p f
    let e := ((DerivedCategory.singleFunctors X.Modules).shiftIso (-p) p 0 (by ring)).app
      (tensorPowModule X L (-(N + l)))
    let i := ((DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.commShiftIso (-p)).app
        (tensorPowQCohSmall L (-(N + l)))
    have h := congrArg (fun t ↦ t.hom)
      (hK ⟨l⟩ (-p) (ObjectProperty.homMk (i.hom ≫ e.hom ≫ f)))
    exact (cancel_epi (i ≪≫ e).hom).1 ((Category.assoc _ _ _).trans (h.trans comp_zero.symm))

/-- The two descriptions of the functor `- ⊗ᴸ M` on `D_QCoh(𝒪_X)`. -/
noncomputable def quasiCoherentTensorRightIso (M : quasiCoherentDerivedCategory X) :
    (quasiCoherentDerivedTensor X).flip.obj M ≅ tensorRight M :=
  ((flipFunctor _ _ _).mapIso (quasiCoherentCurriedTensorIso X).symm).app M

/-- The functor `- ⊗ᴸ M` on `D_QCoh(𝒪_X)` commutes with the shifts. -/
noncomputable instance instCommShiftQuasiCoherentTensorRight (M : quasiCoherentDerivedCategory X) :
    (tensorRight M).CommShift ℤ :=
  Functor.CommShift.ofIso (quasiCoherentTensorRightIso M) ℤ

/-- The functor `- ⊗ᴸ M` on `D_QCoh(𝒪_X)` is exact. -/
instance instIsTriangulatedQuasiCoherentTensorRight (M : quasiCoherentDerivedCategory X) :
    (tensorRight M).IsTriangulated :=
  have := Functor.CommShift.ofIso_compatibility (quasiCoherentTensorRightIso M) ℤ
  Functor.isTriangulated_of_iso (quasiCoherentTensorRightIso M)

/-- The powers `ℒ^l` with `l ≥ N` detect zero in `D_QCoh(𝒪_X)`. -/
theorem isWeakTriangulatedGenerator_tensorPowQCohSmall [CompactSpace X] [QuasiSeparatedSpace X]
    (hL : IsAmple X L) (N : ℤ) :
    (ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦
      tensorPowQCohSmall L (N + l.down)).IsWeakTriangulatedGenerator := by
  have := DerivedPushforward.hasCoproducts_quasiCoherentDerivedCategory X
  have (M : quasiCoherentDerivedCategory X) (J : Type u) :
      PreservesColimitsOfShape (Discrete J) (tensorRight M) :=
    preservesColimitsOfShape_of_natIso (quasiCoherentTensorRightIso M)
  exact ObjectProperty.isWeakTriangulatedGenerator_of_tensorObj_iso_tensorUnit.{u}
    (DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect X
      (DerivedPushforward.derivedStructureSheaf X)
      ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace _).2
        (isPerfect_singleFunctor_of_isFiniteLocallyFree X _ (isFiniteLocallyFree_unit X)))) _ _
    (fun l ↦ tensorPowQCohSmallTensorIso L (N + l.down))
    (ObjectProperty.localizingClosure_ofObj_eq_top.{u} _
      (fun _ ↦ isCompactObject_tensorPowQCohSmall L _)
      (isWeakTriangulatedGenerator_tensorPowQCohSmall_neg L hL N))

end LocallySmall

section Standard

attribute [local instance 100000] HasDerivedCategory.standard

/-- The object `ℒ^a[0]` of `D_QCoh(𝒪_X)`. -/
noncomputable def tensorPowQCoh (a : ℤ) : quasiCoherentDerivedCategory X :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L a),
    DerivedPushforward.derivedCategoryB_singleFunctor_obj _ inferInstance⟩

/-- The objects `ℒ^a[0]` are compact. -/
theorem isCompactObject_tensorPowQCoh [CompactSpace X] [QuasiSeparatedSpace X] (a : ℤ) :
    IsCompactObject.{u} (tensorPowQCoh L a) :=
  DCAG.Duality.isCompactObject_of_isPerfect _
    (isPerfect_singleFunctor_of_isFiniteLocallyFree X _
      (DCAG.Algebraization.isFiniteLocallyFree_tensorPowModule L a))

/-- `D_QCoh(𝒪_X)` has small groups of morphisms. -/
instance instLocallySmallQuasiCoherentDerivedCategory :
    LocallySmall.{u} (quasiCoherentDerivedCategory X) := by
  have := SheafOfModules.isGrothendieckAbelianU.{u, u, u} X.ringCatSheaf
  have : LocallySmall.{u} (DerivedCategory X.Modules) :=
    DerivedCategory.locallySmall_of_isGrothendieckAbelian X.Modules
  exact locallySmall_of_faithful (ObjectProperty.ι _)

/-- The powers `ℒ^l` with `l ≥ N` detect zero in `D_QCoh(𝒪_X)`. -/
theorem isWeakTriangulatedGenerator_tensorPowQCoh [CompactSpace X] [QuasiSeparatedSpace X]
    (hL : IsAmple X L) (N : ℕ) :
    (ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦
      tensorPowQCoh L (N + l.down : ℕ)).IsWeakTriangulatedGenerator := by
  intro K hK
  rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff] at hK
  let h₁ := HasDerivedCategory.standard X.Modules
  let h₂ := AlgebraicGeometry.Scheme.Modules.hasDerivedCategory X
  let e := DCAG.Duality.AnyModel.quasiCoherentModelEquiv X h₁ h₂
  refine IsZero.of_iso (e.inverse.map_isZero ?_) (e.unitIso.app K)
  have hsmall := isWeakTriangulatedGenerator_tensorPowQCohSmall L hL N
  simp only [← Nat.cast_add] at hsmall
  refine hsmall (e.functor.obj K) ?_
  rw [Pretriangulated.rightOrthogonal_shiftClosure_ofObj_iff]
  exact fun l n ↦ (@forall_hom_shift_single_eq_zero_iff X h₂ _ _ (e.functor.obj K) n).2
    (DCAG.DerivedModel.forall_hom_shift_eq_zero_modelEquiv h₁ h₂ _ K.obj
      (fun m ↦ (@forall_hom_shift_single_eq_zero_iff X h₁ _ _ K m).1 (hK l m)) n)

/-- **Generation by high powers of an ample module.** Let `ℒ` be ample on a quasi-compact and
quasi-separated scheme `X` and `N` a natural number. The objects `ℒ^l[0]` with `l ≥ N` generate
`D_QCoh(𝒪_X)` as a localizing subcategory. -/
theorem localizingClosure_tensorPowQCoh [CompactSpace X] [QuasiSeparatedSpace X]
    (hL : IsAmple X L) (N : ℕ) :
    (ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦
      tensorPowQCoh L (N + l.down : ℕ)).localizingClosure.{u} = ⊤ :=
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory X) :=
    hasCoproducts_quasicoherentDerivedCategory X
  ObjectProperty.localizingClosure_ofObj_eq_top.{u} _ (fun _ ↦ isCompactObject_tensorPowQCoh L _)
    (isWeakTriangulatedGenerator_tensorPowQCoh L hL N)

end Standard

end AlgebraicGeometry
