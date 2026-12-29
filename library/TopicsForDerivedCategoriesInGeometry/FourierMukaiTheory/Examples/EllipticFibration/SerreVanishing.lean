/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkLength
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Categories
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.ElementaryDistinguishedSquare
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.GenusCurve.DualizingDegree
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.CohenMacaulay
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.CohenMacaulay
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Sets.Closeds
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissageGlue.Basic
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.GenericStalk
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.SubobjectChains
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.Divisors.AssociatedPoints.Mono
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.PicardSchemesOfCurves.Curves.GenusCurve.Basic
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.ClosedLift.Basic
public import SchemeTheory.Varieties.ComponentDegreeReduction.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Reduced
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.CurveDegreeTensor.Devissage
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.Varieties.Smooth.Regular
public import SchemeTheory.Varieties.TensorEulerZeroDim.FiniteRank
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.EndUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreField
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FieldPoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic

/-!
# Serre vanishing on a genus-one curve

Guisado Villalgordo–Lank (GL26), §11, proof of **Theorem 1.7**
(`thm:elliptic_fibration_autoequivalence`).
For a proper Gorenstein curve `π : W ⟶ Spec k` of genus one over a field-valued point
`x : Spec k ⟶ X` and `F ∈ D^b_coh(W)` with `Hom(𝒪_W[n], F) = 0` for all `n`, also
`Hom(F, 𝒪_W[n]) = 0` for all `n`.

## Main definitions

* `isoShiftSingleOfHomology`: A complex with cohomology only in degree `-n` is a shifted object.
* `rightAdjointStructureSheafIso`: `a(𝒪_{Spec k}) ≅ 𝒪_W[1]`.

## Main results

* `isTrivial_dualizingSheafOverField`: `ω_X ≅ 𝒪_X` on a proper Gorenstein curve of genus one.
* `isZero_homology_dualizingComplexOverField_of_ne`: `ω_X^•` has cohomology only in degree `-1`.
* `isZero_push_of_forall_hom_eq_zero`: `Rg_*F = 0` over a field-valued point when `RΓ(F) = 0`.
* `hom_shift_structureObj_eq_zero_of_isGenusOneCurve`: Serre vanishing on the fibre.

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 071Q, 08GK, 0AWT, 0B40, 0C00, 0C19,
  0E55, 0E6E.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace DCAG.Examples.Elliptic

universe u

/-- **A complex with cohomology only in degree `-n` is a shifted object**: if `Hʲ K = 0` for
`j ≠ -n` and `H^{-n} K ≅ M`, then `K ≅ M[n]`. -/
def isoShiftSingleOfHomology {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    (K : DerivedCategory A) (M : A) (n : ℤ)
    (hz : ∀ j : ℤ, j ≠ -n → IsZero ((DerivedCategory.homologyFunctor A j).obj K))
    (eM : (DerivedCategory.homologyFunctor A (-n)).obj K ≅ M) :
    K ≅ ((DerivedCategory.singleFunctor A 0).obj M)⟦n⟧ :=
  haveI : K.IsGE (-n) := (DerivedCategory.isGE_iff _ _).2 fun j hj ↦ hz j (by lia)
  haveI : K.IsLE (-n) := (DerivedCategory.isLE_iff _ _).2 fun j hj ↦ hz j (by lia)
  have hex := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-n)
  let e : K ≅ (DerivedCategory.singleFunctor A (-n)).obj hex.choose := hex.choose_spec.some
  let eH : M ≅ hex.choose :=
    eM.symm ≪≫ (DerivedCategory.homologyFunctor A (-n)).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A (-n)).app _
  e ≪≫ (DerivedCategory.singleFunctor A (-n)).mapIso eH.symm ≪≫
    ((DerivedCategory.singleFunctors A).shiftIso n (-n) 0 (by lia)).symm.app M

/-! ### The scheme: `ω_W ≅ 𝒪_W` and `ω_W^• = ω_W[1]` -/

section Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **`ω_X ≅ 𝒪_X` on a proper Gorenstein curve of genus one** over a field: `ω_X` is invertible
(AxiomMath's `isInvertible_dualizingSheafOverField_of_connectedSpace`), of degree `2g - 2 = 0`
(Stacks 0C19, `invertibleCurveDegree_dualizingSheafOverField`) with a nonzero global section
(`dim H⁰(ω_X) = g = 1`, `finrank_cohomologyOverField_zero_dualizingSheafOverField`), hence trivial
on the integral curve `X` (Stacks 0B40 (4), `isTrivial_of_invertibleCurveDegree_nonpos`). -/
theorem isTrivial_dualizingSheafOverField (hf : IsGenusOneCurve f) [IsProper f]
    [IsGorenstein X] :
    AlgebraicGeometry.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField f) := by
  have := hf.isIso_globalSections
  have hdim : topologicalKrullDim X = 1 := hf.topologicalKrullDim_eq_one
  have : IsIntegral X := hf.isIntegral
  have := connectedSpace_of_isIso_globalSections k f
  have hN := isInvertible_dualizingSheafOverField_of_connectedSpace k f hdim
  have hdeg := invertibleCurveDegree_dualizingSheafOverField k f hdim
  have hg : genus f = 1 := hf.genus_eq_one
  have hsec : Nontrivial Γ(DCAG.Duality.dualizingSheafOverField f, ⊤) := by
    have h : 0 < Module.finrank k (cohomologyOverField k f
        (DCAG.Duality.dualizingSheafOverField f) 0) := by
      rw [DCAG.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField f hdim.le, hg]
      exact Nat.one_pos
    have := Module.nontrivial_of_finrank_pos h
    exact (cohomologyOverFieldZeroLinearIso k f _).toLinearEquiv.toEquiv.symm.nontrivial
  obtain ⟨σ, hσ⟩ := exists_ne (0 : Γ(DCAG.Duality.dualizingSheafOverField f, ⊤))
  let sσ := (DCAG.NonvanishingSpelling.sectionsEquiv X _).symm σ
  have hs : sσ.eval (op ⊤) = σ :=
    (DCAG.NonvanishingSpelling.sectionsEquiv X _).apply_symm_apply σ
  have hN' : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (DCAG.Duality.dualizingSheafOverField f) := hN
  refine isTrivial_of_invertibleCurveDegree_nonpos k f hdim.le _ sσ (hs ▸ hσ) ?_
  rw [hg] at hdeg
  exact hdeg.le.trans (by norm_num)

/-- **`ω_X^•` has cohomology only in degree `-1`** on a proper Gorenstein curve of genus one over
a field: `X` is Cohen–Macaulay (Stacks 0C00) and equidimensional of dimension one, so AxiomMath's
`isZero_homology_relativeDualizingComplex_of_ne_of_isProper` (Stacks 0AWT) applies. -/
theorem isZero_homology_dualizingComplexOverField_of_ne (hf : IsGenusOneCurve f)
    [IsProper f] [IsGorenstein X] (j : ℤ) (hj : j ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj
      (DCAG.Duality.dualizingComplexOverField f).obj) := by
  have := hf.isIso_globalSections
  have hdim : topologicalKrullDim X = 1 := hf.topologicalKrullDim_eq_one
  have hequi := equidimensional_of_isIso_globalSections_of_dimension_one k f hdim
  refine DCAG.Duality.isZero_homology_relativeDualizingComplex_of_ne_of_isProper f
    (isCohenMacaulay_of_isGorenstein X) hequi j ?_
  rw [DCAG.Duality.neg_toNat_getD_topologicalKrullDim_eq (d := 1) (by exact_mod_cast hdim)]
  exact_mod_cast hj

end Scheme

/-! ### The algebraic space `h_W` -/

section Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

open AlgebraicGeometry.Space DCAG.AlgebraicSpace DCAG.IntegralTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Rg_*F = 0` over a field-valued point when `RΓ(F) = 0`**: for `g : C ⟶ Spec k` proper and
`F ∈ D^b_coh(C)` with `Hom(𝒪_C[n], F) = 0` for all `n`, `Rg_*F ∈ D^b_coh(Spec k)` (Stacks 08GK) is a
finite coproduct of shifts `𝒪[n_i]` (`Elliptic.exists_isColimit_cofan_of_dbCoh`) whose injections
vanish, since `Hom(𝒪[n], Rg_*F) = Hom(Lg^*𝒪[n], F) = Hom(𝒪_C[n], F) = 0`. -/
theorem isZero_push_of_forall_hom_eq_zero
    {X : AlgebraicSpaces B S hS} (x : Representative X) {C : AlgebraicSpaces B S hS}
    (g : C ⟶ x.space) (hg : IsProperHom g) (F : D B S hS C) (hF : DbCoh C F)
    (h : ∀ (n : ℤ) (a : (structureObj C)⟦n⟧ ⟶ F), a = 0) :
    IsZero ((push g).obj F) := by
  have hD : DbCoh x.space ((push g).obj F) :=
    BaseChange.dbCoh_push_of_isProper
      g
      (BaseChange.isNoetherianSpace_space x) hg hF
  obtain ⟨ι, _, n, a, ⟨hc⟩⟩ := exists_isColimit_cofan_of_dbCoh x _ hD
  have := (pullPushAdj g).isRightAdjoint
  let : (pull g).CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS g
  have ha : ∀ i, a i = 0 := fun i ↦ by
    let e : (pull g).obj ((structureObj x.space)⟦n i⟧) ≅ (structureObj C)⟦n i⟧ :=
      ((pull g).commShiftIso (n i)).app _ ≪≫
        (shiftFunctor _ (n i)).mapIso (Elliptic.pullStructureIso g)
    have h0 : ((pullPushAdj g).homEquiv _ _).symm (a i) = 0 :=
      calc ((pullPushAdj g).homEquiv _ _).symm (a i)
          = e.hom ≫ (e.inv ≫ ((pullPushAdj g).homEquiv _ _).symm (a i)) :=
            (e.hom_inv_id_assoc _).symm
        _ = 0 := by rw [h _ (e.inv ≫ _), comp_zero]
    rw [← ((pullPushAdj g).homEquiv _ _).apply_symm_apply (a i), h0, Adjunction.homEquiv_unit,
      Functor.map_zero, comp_zero]
  refine (IsZero.iff_id_eq_zero _).2 (Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_)
  rw [cofan_mk_inj, ha i, zero_comp, zero_comp]

variable {X : AlgebraicSpaces B S hS} (x : Representative X) {W : BigFppfOver B S hS}
  (π : W ⟶ x.siteObject B S hS X.1)
  (hXqc : IsQuasiCompactSpace B S hS (yoneda.obj W))
  (hXqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal (yoneda.obj W))
  (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj (x.siteObject B S hS X.1)))
  (hYqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal
    (yoneda.obj (x.siteObject B S hS X.1)))

section RightAdjoint

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective

/-- **`a(𝒪_{Spec k}) ≅ 𝒪_W[1]`** for the right adjoint `a` of `Rπ_*` on `D_QCoh` (Stacks 0E55) of a
proper Gorenstein curve of genus one over a field-valued point: the cohomology sheaves of `a(𝒪)`
are the pullbacks of those of `ω_W^•` (Stacks 0E6E, 071Q; AxiomMath's
`homologyRightAdjointStructureSheafIso`), which vanish outside degree `-1`
(`isZero_homology_dualizingComplexOverField_of_ne`), where it is `ω_W ≅ 𝒪_W`
(`isTrivial_dualizingSheafOverField`), pulled back to `𝒪`. -/
def rightAdjointStructureSheafIso
    (hπ : IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π))
    [IsProper ((BigFppfOver.toScheme B S hS).map π)]
    [IsGorenstein ((BigFppfOver.toScheme B S hS).obj W)] :
    ((quasicoherentDerivedRightAdjoint B.contains_terminal (schemeSpaceMap π) hXqc hXqs hYqs).obj
      (derivedStructureSheaf B S hS (schemeSpace (x.siteObject B S hS X.1)).1
        (schemeSpace (x.siteObject B S hS X.1)).2)).obj ≅
      (structureObj (schemeSpace W))⟦(1 : ℤ)⟧ :=
  letI := AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
    ((BigFppfOver.toScheme B S hS).obj W)
  isoShiftSingleOfHomology _ _ 1
    (fun j hj ↦
      ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS W).map_isZero
        (isZero_homology_dualizingComplexOverField_of_ne
          ((BigFppfOver.toScheme B S hS).map π) hπ j hj)).of_iso
        (C1764Prereq.homologyRightAdjointStructureSheafIso B.contains_terminal π hXqc hXqs hYqc hYqs
          j))
    (C1764Prereq.homologyRightAdjointStructureSheafIso B.contains_terminal π hXqc hXqs hYqc hYqs
      (-1) ≪≫
      (representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS W).mapIso
        (isTrivial_dualizingSheafOverField ((BigFppfOver.toScheme B S hS).map π) hπ).some ≪≫
      (representedZariskiModulePullbackAssociatedModuleIsoRepresentedZariskiModuleAdjunction
        B S hS W).app _ ≪≫
      representedAssociatedModuleObjUnitIso B S hS W (isAlgebraicSpace_yoneda B S hS W))

end RightAdjoint

/-- **Morphisms into the right adjoint of `Rg_*` vanish on objects with `Rg_*F = 0`**: for the right
adjoint `a` of `Rg_*` on `D_QCoh` (Stacks 0E55) and `F ∈ D_qc(X)` with `Rg_*F = 0`, every morphism
`F[m] ⟶ L` to an object `L ≅ a(K)` is zero, since `Hom(F[m], a(K)) = Hom(Rg_*F[m], K)`. -/
theorem hom_shift_rightAdjoint_eq_zero {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (hYqs : IsQuasiSeparatedSpace Y) {F : D B S hS X}
    (hF : AlgebraicSpace.Dqc X F) (hpush : IsZero ((push g).obj F)) (m : ℤ)
    (K : (AlgebraicSpace.Dqc Y).FullSubcategory)
    {L : D B S hS X} (e : L ≅ ((quasicoherentDerivedRightAdjoint B.contains_terminal g hXqc hXqs
      hYqs).obj K).obj)
    (ψ : F⟦m⟧ ⟶ L) : ψ = 0 := by
  have hgqc := isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.2 hYqs hXqc g.hom
  have hgqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal X.2
    hXqs g.hom
  let adj := quasicoherentDerivedRightAdjointAdjunction B.contains_terminal g hXqc hXqs hYqs hgqc
    hgqs
  let F' : (AlgebraicSpace.Dqc X).FullSubcategory :=
    ⟨F⟦m⟧, (AlgebraicSpace.Dqc X).le_shift m _ hF⟩
  have h₁ : IsZero ((push g).obj (F⟦m⟧)) :=
    ((shiftFunctor _ m).map_isZero hpush).of_iso (((push g).commShiftIso m).app F)
  have hP : IsZero ((quasicoherentDerivedPushforward B S hS g hgqc hgqs).obj F') :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ h₁
  have : Subsingleton (F' ⟶ (quasicoherentDerivedRightAdjoint B.contains_terminal g hXqc hXqs
    hYqs).obj K) :=
    ⟨fun u v ↦ (adj.homEquiv F' K).symm.injective (hP.eq_of_src _ _)⟩
  have key : ψ ≫ e.hom = (0 : F⟦m⟧ ⟶ L) ≫ e.hom := congrArg (fun ψ ↦ ψ.hom) (Subsingleton.elim
    (ObjectProperty.homMk (ψ ≫ e.hom) : F' ⟶ _) (ObjectProperty.homMk (0 ≫ e.hom)))
  exact (Iso.cancel_iso_hom_right _ _ e).1 key

/-- **Serre vanishing**, on a proper Gorenstein `k`-curve of genus one `π : W ⟶ Spec k` over a
field-valued point `x : Spec k ⟶ X`, seen as an algebraic space: for `F ∈ D^b_coh(W)` with
`Hom(𝒪_W[n], F) = 0` for all `n` (that is, `RΓ(W, F) = 0`), also `Hom(F, 𝒪_W[n]) = 0` for all `n`
(Serre duality with `ω_W ≅ 𝒪_W`).  The curve is given over the site object of the representative
`x`, as in Reminder 11.2 (`IsEllipticFibration.exists_fibre`), so that `π` is a morphism of the site
and `π^×` (Stacks 0E55) is available for it.  For GL26 Theorem 1.7
(`thm:elliptic_fibration_autoequivalence`). -/
theorem hom_shift_structureObj_eq_zero_of_isGenusOneCurve {X : AlgebraicSpaces B S hS}
    (x : Representative X)
    {W : BigFppfOver B S hS} (π : W ⟶ x.siteObject B S hS X.1)
    (hπ : IsGenusOneCurve ((BigFppfOver.toScheme B S hS).map π))
    (hprop : IsProper ((BigFppfOver.toScheme B S hS).map π))
    (hG : IsGorenstein ((BigFppfOver.toScheme B S hS).obj W)) (F : D B S hS (schemeSpace W))
    (hF : DbCoh (schemeSpace W) F)
    (hRΓ : ∀ (n : ℤ) (a : (structureObj (schemeSpace W))⟦n⟧ ⟶ F), a = 0) (n : ℤ)
    (b : F ⟶ (structureObj (schemeSpace W))⟦n⟧) : b = 0 := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    isAffine_toScheme_obj_siteObject B S hS x
  have hYqc := isQuasiCompactSpace_yoneda_of_isAffine B S hS (x.siteObject B S hS X.1)
    inferInstance
  have hYqs := isAbsolutelyQuasiSeparated_of_isAffineSpace B S hS B.contains_terminal
    (isAffineSpace_yoneda B S hS (x.siteObject B S hS X.1) inferInstance)
  have hXqc := isQuasiCompactSpace_yoneda B S hS W
    (QuasiCompact.compactSpace_of_compactSpace ((BigFppfOver.toScheme B S hS).map π))
  have hXqs := (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS B.contains_terminal
    W).2
    (quasiSeparatedSpace_of_quasiSeparated ((BigFppfOver.toScheme B S hS).map π))
  let g := schemeSpaceMap (B := B) (S := S) (hS := hS) π
  have hg : IsProperHom g := (isProper_yoneda_map_iff π).2 hprop
  have hpush : IsZero ((push g).obj F) := isZero_push_of_forall_hom_eq_zero x g hg F hF hRΓ
  let a := quasicoherentDerivedRightAdjoint B.contains_terminal g hXqc hXqs hYqs
  let O := derivedStructureSheaf B S hS (schemeSpace (x.siteObject B S hS X.1)).1
    (schemeSpace (x.siteObject B S hS X.1)).2
  let eA := rightAdjointStructureSheafIso x π hXqc hXqs hYqc hYqs hπ
  let m : ℤ := n - 1
  let e1 : (structureObj (schemeSpace W))⟦n⟧ ≅ ((a.obj O).obj)⟦m⟧ :=
    (shiftFunctorAdd' _ 1 m n (by lia)).app _ ≪≫ (shiftFunctor _ m).mapIso eA.symm
  let φ : ((structureObj (schemeSpace W))⟦n⟧)⟦-m⟧ ≅ (a.obj O).obj :=
    (shiftFunctor _ (-m)).mapIso e1 ≪≫ (shiftFunctorCompIsoId _ m (-m) (by lia)).app _
  have h2 : b⟦-m⟧' = 0 := hom_shift_rightAdjoint_eq_zero g hXqc hXqs hYqs
    (BaseChange.dbCoh_le_dqc _ hF) hpush (-m) O φ _
  exact (shiftFunctor _ (-m)).map_injective (h2.trans (CategoryTheory.Functor.map_zero _ _ _).symm)

end Space

end DCAG.Examples.Elliptic
