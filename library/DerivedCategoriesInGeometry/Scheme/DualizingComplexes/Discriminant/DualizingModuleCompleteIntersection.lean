/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleCompleteIntersection.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCriteria
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
public import Preliminaries.CommutativeAlgebra.Artinian.FiniteType
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinLocalCompleteIntersection
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
import Preliminaries.MoreOnAlgebra.Absolute
import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
import Preliminaries.MoreOnAlgebra.Flat
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate

/-!
# Dualizing modules of zero-dimensional global complete intersections

Let `k` be a field and let `B` be a global complete intersection over `k` of dimension `0`, that is
`B = k[x_1, …, x_n]/(f_1, …, f_n)` with `dim B = 0`. Then the relative dualizing module `ω_{B/k}`
of `k → B` is an invertible `B`-module.

## Main results

* `DCAG.Discriminant.isGorensteinRing_of_invertible_dual`: a finite algebra over a field whose dual
  is invertible is Gorenstein, the converse of
  `DCAG.Discriminant.invertible_dual_of_isGorensteinRing`.

## References

* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- Over a field `k`, the complex `k` placed in degree zero is K-injective. -/
private theorem isKInjective_single_self (k : Type u) [Field k] :
    ((CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).IsKInjective := by
  let I := (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  have : I.IsStrictlyGE 0 := by dsimp [I]; infer_instance
  have (i : ℤ) : Injective (I.X i) := by
    by_cases hi : i = 0
    · subst i
      have : Module.Injective k k := Module.injective_of_isSemisimpleRing k _
      exact Module.injective_object_of_injective_module k _
    · change Injective (((HomologicalComplex.single (ModuleCat k)
        (ComplexShape.up ℤ) 0).obj (ModuleCat.of k k)).X i)
      exact (HomologicalComplex.isZero_single_obj_X
        (ComplexShape.up ℤ) 0 (ModuleCat.of k k) i hi).injective
  exact CochainComplex.isKInjective_of_injective I 0

/-- An additive functor `F` applied to the complex `M[0]`, as an object of the derived category, is
`F(M)[0]`. -/
private noncomputable def mapHomotopyCategoryQhSingleIso {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive] (M : A) :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj
        ((HomotopyCategory.singleFunctor A 0).obj M) ≅
      (DerivedCategory.singleFunctor B 0).obj (F.obj M) :=
  (Functor.isoWhiskerRight
    (CategoryTheory.Functor.mapHomotopyCategorySingleFunctor F 0) DerivedCategory.Qh).app M ≪≫
    ((DerivedCategory.singleFunctorIsoCompQh B 0).app (F.obj M)).symm

/-- Over a field `k`, the derived Hom along `k → B` of `k` placed in degree zero is the
coextension of scalars of `k`, placed in degree zero. -/
private noncomputable def derivedHomSingleCoextendScalarsIso
    {k B : Type u} [Field k] [CommRing B] [Algebra k B] :
    (Dualizing.derivedHom.{u, u} (algebraMap k B)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj
        ((ModuleCat.coextendScalars (algebraMap k B)).obj (ModuleCat.of k k)) := by
  let f := algebraMap k B
  let I := (CochainComplex.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  let F := (ModuleCat.coextendScalars f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)
  let RF := Dualizing.derivedHom.{u, u} f
  let α := F.totalRightDerivedUnit DerivedCategory.Qh W
  have : IsIso (α.app
      ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).obj I)) := by
    have hh := Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      F fun K ↦ (CochainComplex.exists_quasiIso_isKInjective K).imp fun J ⟨g, hg, hJ⟩ ↦
        ⟨g, hJ, hg⟩
    have : RF.IsRightDerivedFunctor α W := Dualizing.derivedHom_isRightDerivedFunctor f
    exact hh.2 (L := DerivedCategory.Qh) (RF := RF) (α := α) I (isKInjective_single_self k)
  let eα := asIso (α.app
      ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).obj I))
  let eI : (HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).obj I ≅
      (HomotopyCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) :=
    (HomotopyCategory.singleFunctorPostcompQuotientIso (ModuleCat.{u} k) 0).app
      (ModuleCat.of k k) |>.symm
  exact RF.mapIso ((DerivedCategory.singleFunctorIsoCompQh (ModuleCat.{u} k) 0).app
      (ModuleCat.of k k) ≪≫ DerivedCategory.Qh.mapIso eI.symm) ≪≫ eα.symm ≪≫ F.mapIso eI ≪≫
    mapHomotopyCategoryQhSingleIso (ModuleCat.coextendScalars f) (ModuleCat.of k k)

/-- Cohomology of a derived localization away from an element, as a localized module. -/
private noncomputable def derivedAwayHomologyLinearEquiv
    {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{u} R))
    (f : R) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
      ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away f))).functor.obj K)) ≃ₗ[Localization.Away f]
      LocalizedModule.Away f
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K) := by
  let N := (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
    ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.Away f))).functor.obj K)
  let N' := (ModuleCat.restrictScalars (algebraMap R (Localization.Away f))).obj N
  letI : Module (Localization.Away f) N' := inferInstanceAs (Module (Localization.Away f) N)
  let e : N' ≃ₗ[R] LocalizedModule.Away f
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K) :=
    ((CochainComplex.DerivedTensor.derivedExtensionScalarsAwayHomologyIso.{u, u} f n).app
      K).toLinearEquiv
  have : IsScalarTower R (Localization.Away f) N' :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  exact e.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)

/-- Let `f ∉ 𝔭`, with `𝔭` in the support of `H⁰(K)`. If the derived localization `K_f` is
isomorphic to `R_f[-n]`, then `n = 0`. -/
private theorem eq_zero_of_derivedExtensionScalars_away_iso_single {R : Type u} [CommRing R]
    {K : DerivedCategory (ModuleCat.{u} R)} {f : R} {p : PrimeSpectrum R}
    (hp : p ∈ Module.support R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K))
    (hf : f ∉ p.asIdeal) {n : ℤ}
    (e : (totalDerivedExtensionScalars.{u, u, u} (algebraMap R (Localization.Away f))).functor.obj
        K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) n).obj
      (ModuleCat.of (Localization.Away f) (Localization.Away f))) : n = 0 := by
  by_contra hne
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) 0
  have hz : IsZero (H.obj ((DerivedCategory.singleFunctor
      (ModuleCat.{u} (Localization.Away f)) n).obj
        (ModuleCat.of (Localization.Away f) (Localization.Away f)))) := by
    rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE _ n 0 hlt
    · exact DerivedCategory.isZero_of_isLE _ n 0 hgt
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  have hsub := ((H.mapIso e).toLinearEquiv.symm.trans
    (derivedAwayHomologyLinearEquiv K f 0)).symm.injective.subsingleton
  exact hf ((PrimeSpectrum.mem_zeroLocus p {f}).mp
    ((LocalizedModule.subsingleton_iff_support_subset.mp hsub) hp) rfl)

/-- Let `f ∉ 𝔭`. If `H⁰(K)` is finite projective and the derived localization `K_f` is isomorphic
to `R_f[0]`, then `H⁰(K)` has rank one at `𝔭`. -/
private theorem rankAtStalk_homology_eq_one_of_away_iso_single {R : Type u} [CommRing R]
    {K : DerivedCategory (ModuleCat.{u} R)}
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K)]
    [Module.Projective R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K)]
    {f : R} {p : PrimeSpectrum R} (hf : f ∉ p.asIdeal)
    (e : (totalDerivedExtensionScalars.{u, u, u} (algebraMap R (Localization.Away f))).functor.obj
        K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) 0).obj
      (ModuleCat.of (Localization.Away f) (Localization.Away f))) :
    Module.rankAtStalk ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K) p = 1 := by
  let H0 := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K
  let j := ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) 0).mapIso
    e).toLinearEquiv.symm.trans (derivedAwayHomologyLinearEquiv K f 0)
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (Localization.Away f),
      q.comap (algebraMap R (Localization.Away f)) = p :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm.le hf
  change Module.rankAtStalk H0 p = 1
  rw [← hq, ← Module.rankAtStalk_isBaseChange
    (LocalizedModule.isBaseChange (Submonoid.powers f) H0) q]
  have : Nontrivial (Localization.Away f) := q.nontrivial
  have hself := congrFun (Module.rankAtStalk_eq_of_equiv
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} (Localization.Away f)) 0).app
        (ModuleCat.of (Localization.Away f) (Localization.Away f))).toLinearEquiv)) q
  exact (congrFun (Module.rankAtStalk_eq_of_equiv j) q).symm.trans
    (hself.trans (congrFun Module.rankAtStalk_self q))

/-- A faithful module whose single-term complex is invertible in the derived category is an
invertible module. -/
private theorem module_invertible_of_derived_single_invertible
    {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (hfaith : FaithfulSMul R M)
    (hinv : letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
      MonoidalCategory.IsInvertible
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)) :
    Module.Invertible R M := by
  let D := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  have hcriterion := DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit D
  let H0 := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj D
  let eH0 : H0 ≃ₗ[R] M :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app
      M).toLinearEquiv
  obtain ⟨_, _⟩ : Module.Finite R H0 ∧ Module.Projective R H0 := (hcriterion.2 hinv).2.2.1 0
  let : Module.Finite R M := Module.Finite.equiv eH0
  let : Module.Projective R M := Module.Projective.of_equiv eH0
  have hfaith0 : FaithfulSMul R H0 :=
    ⟨fun hab ↦ hfaith.eq_of_smul_eq_smul fun x ↦ by simpa using congrArg eH0 (hab (eH0.symm x))⟩
  have hsupp0 : Module.support R H0 = Set.univ := by
    rw [Module.support_eq_zeroLocus, Module.annihilator_eq_bot.mpr hfaith0]
    simp
  have hrank : Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1 := by
    funext p
    obtain ⟨f, hf, n, ⟨e⟩⟩ := hcriterion.1.mp hinv p.asIdeal p.isPrime
    obtain rfl :=
      eq_zero_of_derivedExtensionScalars_away_iso_single (p := p) (by simp [H0, D, hsupp0]) hf e
    exact (congrFun (Module.rankAtStalk_eq_of_equiv eH0.symm) p).trans
      (rankAtStalk_homology_eq_one_of_away_iso_single hf e)
  exact (Module.finite_projective_rankAtStalk_one_tfae_invertible_exists_tensor_inverse.{u, u, u}
    (R := R) (M := M)).1.out 1 2 |>.mp
      (show Module.Finite R M ∧ Module.Projective R M ∧
          Module.rankAtStalk M = Function.const (PrimeSpectrum R) 1 from
        ⟨inferInstance, inferInstance, hrank⟩)

/-- The dual of a finite algebra over a field is a faithful module over the algebra. -/
private theorem faithfulSMul_dual
    {k B : Type u} [Field k] [CommRing B] [Algebra k B] [Module.Finite k B] :
    FaithfulSMul B (Module.Dual k B) := by
  have : Module.Projective k B := inferInstance
  refine ⟨?_⟩
  intro b c h
  apply sub_eq_zero.mp
  apply Module.eval_apply_injective k (V := B)
  ext φ
  have hsub : (b - c) • φ = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (h φ)
  have hv := congrArg (fun ψ : Module.Dual k B ↦ ψ 1) hsub
  simpa [algebraDualModule_smul_apply, Module.Dual.eval_apply] using hv

/-- Transport of a dual along a ring isomorphism of the base, on underlying functions. -/
private def dualMapOfRingEquiv
    {K B : Type v} {k : Type u} [CommRing K] [CommRing k] [CommRing B]
    [Algebra K k] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
    (e : K ≃+* k) (hcomp : ∀ x : K,
      algebraMap K B x = algebraMap k B (e x)) (φ : Module.Dual K B) :
    Module.Dual k B := {
    toFun := fun x ↦ e (φ x)
    map_add' x y := by simp
    map_smul' := by
      intro a x
      have h : (a : k) • x = (e.symm a : K) • x := by
        rw [Algebra.smul_def, Algebra.smul_def, hcomp (e.symm a)]
        simp
      calc
        e (φ (a • x)) = e (φ ((e.symm a) • x)) := by rw [h]
        _ = e ((e.symm a) • φ x) := by rw [map_smul]
        _ = a • e (φ x) := by simp
  }

/-- The inverse transport of a dual along a ring isomorphism of the base. -/
private def invDualMapOfRingEquiv
    {K B : Type v} {k : Type u} [CommRing K] [CommRing k] [CommRing B]
    [Algebra K k] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
    (e : K ≃+* k) (hcomp : ∀ x : K,
      algebraMap K B x = algebraMap k B (e x)) (ψ : Module.Dual k B) :
    Module.Dual K B := {
    toFun := fun x ↦ e.symm (ψ x)
    map_add' x y := by simp
    map_smul' := by
      intro a x
      have h : (a : K) • x = (e a : k) • x := by
        rw [Algebra.smul_def, Algebra.smul_def, hcomp a]
      calc
        e.symm (ψ (a • x)) = e.symm (ψ ((e a) • x)) := by rw [h]
        _ = e.symm ((e a) • ψ x) := by rw [map_smul]
        _ = a • e.symm (ψ x) := by simp
  }

/-- Transport of a dual along a ring isomorphism of the base is linear over the algebra. -/
private def dualFwdLinearOfRingEquiv
    {K B : Type v} {k : Type u} [CommRing K] [CommRing k] [CommRing B]
    [Algebra K k] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
    [Module B (Module.Dual K B)] [Module B (Module.Dual k B)]
    (e : K ≃+* k) (hcomp : ∀ x : K,
      algebraMap K B x = algebraMap k B (e x))
    (hsmulK : ∀ (b x : B) (φ : Module.Dual K B), (b • φ) x = φ (b * x))
    (hsmulk : ∀ (b x : B) (φ : Module.Dual k B), (b • φ) x = φ (b * x)) :
    Module.Dual K B →ₗ[B] Module.Dual k B := by
  let fAdd : Module.Dual K B →+ Module.Dual k B :=
    AddMonoidHom.mk' (dualMapOfRingEquiv e hcomp)
      (by intro φ ψ; ext x; simp [dualMapOfRingEquiv])
  exact LinearMap.mk fAdd (by
    intro b φ
    ext x
    change e ((b • φ) x) = (b • dualMapOfRingEquiv e hcomp φ) x
    rw [hsmulK, hsmulk]
    rfl)

/-- The inverse transport of a dual along a ring isomorphism of the base is linear. -/
private def dualInvLinearOfRingEquiv
    {K B : Type v} {k : Type u} [CommRing K] [CommRing k] [CommRing B]
    [Algebra K k] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
    [Module B (Module.Dual K B)] [Module B (Module.Dual k B)]
    (e : K ≃+* k) (hcomp : ∀ x : K,
      algebraMap K B x = algebraMap k B (e x))
    (hsmulK : ∀ (b x : B) (φ : Module.Dual K B), (b • φ) x = φ (b * x))
    (hsmulk : ∀ (b x : B) (φ : Module.Dual k B), (b • φ) x = φ (b * x)) :
    Module.Dual k B →ₗ[B] Module.Dual K B := by
  let fAdd : Module.Dual k B →+ Module.Dual K B :=
    AddMonoidHom.mk' (invDualMapOfRingEquiv e hcomp)
      (by intro φ ψ; ext x; simp [invDualMapOfRingEquiv])
  exact LinearMap.mk fAdd (by
    intro b φ
    ext x
    change e.symm ((b • φ) x) = (b • invDualMapOfRingEquiv e hcomp φ) x
    rw [hsmulk, hsmulK]
    rfl)

/-- A ring isomorphism of the base induces an isomorphism of the duals, linear over the
algebra. -/
private noncomputable def dualEquivOfRingEquiv
    {K B : Type v} {k : Type u} [CommRing K] [CommRing k] [CommRing B]
    [Algebra K k] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
    [Module B (Module.Dual K B)] [Module B (Module.Dual k B)]
    (e : K ≃+* k) (hcomp : ∀ x : K,
      algebraMap K B x = algebraMap k B (e x))
    (hsmulK : ∀ (b x : B) (φ : Module.Dual K B), (b • φ) x = φ (b * x))
    (hsmulk : ∀ (b x : B) (φ : Module.Dual k B), (b • φ) x = φ (b * x)) :
    Module.Dual K B ≃ₗ[B] Module.Dual k B := by
  let fwd := dualFwdLinearOfRingEquiv e hcomp hsmulK hsmulk
  let inv := dualInvLinearOfRingEquiv e hcomp hsmulK hsmulk
  exact {
    toFun := fwd
    invFun := inv
    left_inv := by
      intro φ
      ext x
      simp [fwd, inv, dualFwdLinearOfRingEquiv, dualInvLinearOfRingEquiv,
        dualMapOfRingEquiv, invDualMapOfRingEquiv]
    right_inv := by
      intro φ
      ext x
      simp [fwd, inv, dualFwdLinearOfRingEquiv, dualInvLinearOfRingEquiv,
        dualMapOfRingEquiv, invDualMapOfRingEquiv]
    map_add' := by intro φ ψ; ext x; simp [fwd]
    map_smul' := by
      intro b φ
      ext x
      simp [fwd]
  }

/-- Coextension of scalars along `k → B` applied to `k` is the dual `Hom_k(B, k)`, as a
`B`-module. -/
private noncomputable def coextendScalarsDualEquiv
    {K B : Type v} [Field K] [CommRing B] [Algebra K B]
    [Module B (Module.Dual K B)]
    (hsmul : ∀ (b x : B) (φ : Module.Dual K B), (b • φ) x = φ (b * x)) :
    ((ModuleCat.coextendScalars (algebraMap K B)).obj (ModuleCat.of K K)) ≃ₗ[B]
      Module.Dual K B := by
  let f := algebraMap K B
  let E : ModuleCat K := ModuleCat.of K K
  let D : ModuleCat K := (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)
  let eD : D ≃ₗ[K] B := {
    toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun a x ↦
      (ModuleCat.restrictScalars.smul_def f a x).trans
        ((smul_eq_mul (α := B) (f a) x).trans (Algebra.smul_def (A := B) a x).symm) }
  let eE : E ≃ₗ[K] K := (LinearEquiv.refl K K : K ≃ₗ[K] K)
  let eHom : (D →ₗ[K] E) ≃ₗ[K] (B →ₗ[K] K) := eD.arrowCongr eE
  let gMap : ↑((ModuleCat.coextendScalars f).obj E) → Module.Dual K B :=
    fun g ↦ eHom (ModuleCat.CoextendScalars.equiv f E g)
  let fAdd : ((ModuleCat.coextendScalars f).obj E) →+ Module.Dual K B :=
    AddMonoidHom.mk' gMap (by intro x y; ext z; simp [gMap, eHom])
  let toDual : ((ModuleCat.coextendScalars f).obj E) →ₗ[B] Module.Dual K B :=
    LinearMap.mk fAdd (by
      intro b g
      ext x
      rw [hsmul]
      change eE (ModuleCat.CoextendScalars.equiv f E g (x * b))
        = eE (ModuleCat.CoextendScalars.equiv f E g (b * x))
      rw [mul_comm])
  have hbij : Function.Bijective toDual :=
    eHom.bijective.comp (ModuleCat.CoextendScalars.equiv f E).bijective
  exact LinearEquiv.ofBijective toDual hbij

/-- Invertibility of an object of a monoidal category transfers along an isomorphism. -/
private theorem isInvertible_of_iso {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (e : X ≅ Y) (h : MonoidalCategory.IsInvertible X) : MonoidalCategory.IsInvertible Y := by
  obtain ⟨h⟩ := h
  exact ⟨{
    inv := h.inv
    isoLeft := tensorIso e.symm (Iso.refl h.inv) ≪≫ h.isoLeft
    isoRight := tensorIso (Iso.refl h.inv) e.symm ≪≫ h.isoRight }⟩

/-- A Noetherian algebra `B`, finite over a field `K`, is Gorenstein iff the coextension of
scalars of `K` to `B`, placed in degree zero, is invertible in `D(B)`. -/
private theorem isGorensteinRing_iff_isInvertible_single_coextendScalars
    {K B : Type v} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B] [IsNoetherianRing B] :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
    Dualizing.IsGorensteinRing B ↔ MonoidalCategory.IsInvertible
      ((DerivedCategory.singleFunctor (ModuleCat.{v} B) 0).obj
        ((ModuleCat.coextendScalars (algebraMap K B)).obj (ModuleCat.of K K))) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory B).choose
  have hK : Dualizing.IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{v} K) 0).obj (ModuleCat.of K K)) :=
    Dualizing.IsRegularLocalRing.isGorensteinLocalRing K
  have hDB := Dualizing.isDualizingComplex_derivedHom_of_finite (algebraMap K B)
    (RingHom.finite_algebraMap.mpr inferInstance) _ hK
  rw [Dualizing.isGorensteinRing_iff_isInvertible_canonical _ hDB]
  let eCo := derivedHomSingleCoextendScalarsIso (k := K) (B := B)
  exact ⟨isInvertible_of_iso eCo, isInvertible_of_iso eCo.symm⟩

/-- A finite algebra `B` over a field `k` is also finite over a field `K` in the universe of `B`
for which the coextension of scalars of `K` to `B` is the dual `Hom_k(B, k)`. -/
private theorem exists_field_coextendScalars_equiv_dual
    {k : Type u} {B : Type v} [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]
    [Nontrivial B] :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra K B), Module.Finite K B ∧
      Nonempty (((ModuleCat.coextendScalars (algebraMap K B)).obj (ModuleCat.of K K)) ≃ₗ[B]
        Module.Dual K B) ∧ Nonempty (Module.Dual K B ≃ₗ[B] Module.Dual k B) := by
  let : Small.{v} k := small_of_injective (FaithfulSMul.algebraMap_injective k B)
  let K := Shrink.{v} k
  let e : K ≃+* k := Shrink.ringEquiv k
  let : Algebra K k := e.toRingHom.toAlgebra
  let : Algebra K B := ((algebraMap k B).comp e.toRingHom).toAlgebra
  let : IsScalarTower K k B := IsScalarTower.of_algebraMap_eq (fun x ↦ rfl)
  have : Module.Finite K B := by
    let : Module.Finite K k := e.finite
    exact Module.Finite.trans k B
  exact ⟨K, inferInstance, inferInstance, inferInstance,
    ⟨coextendScalarsDualEquiv (K := K) (B := B)
      (fun b x φ ↦ algebraDualModule_smul_apply K B b x φ)⟩,
    ⟨dualEquivOfRingEquiv (K := K) (k := k) (B := B) e (fun x ↦ rfl)
      (fun b x φ ↦ algebraDualModule_smul_apply K B b x φ)
      (fun b x φ ↦ algebraDualModule_smul_apply k B b x φ)⟩⟩

/-- The dual `Hom_k(B, k)` of a finite Gorenstein algebra over a field is an invertible
`B`-module. -/
theorem invertible_dual_of_isGorensteinRing
    {k : Type u} {B : Type v} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Nontrivial B] [IsNoetherianRing B]
    (hG : Dualizing.IsGorensteinRing B) :
    Module.Invertible B (Module.Dual k B) := by
  obtain ⟨K, _, _, _, ⟨q⟩, ⟨eDual⟩⟩ :=
    exists_field_coextendScalars_equiv_dual (k := k) (B := B)
  have hSingleInv := isGorensteinRing_iff_isInvertible_single_coextendScalars (K := K) (B := B)
    |>.mp hG
  have hfaithC : FaithfulSMul B ((ModuleCat.coextendScalars (algebraMap K B)).obj
      (ModuleCat.of K K)) := by
    refine ⟨fun {b c} hbc ↦ (faithfulSMul_dual (k := K) (B := B)).eq_of_smul_eq_smul fun φ ↦ ?_⟩
    simpa only [map_smul, q.apply_symm_apply] using congrArg q (hbc (q.symm φ))
  have : Module.Invertible B ((ModuleCat.coextendScalars (algebraMap K B)).obj
      (ModuleCat.of K K)) :=
    module_invertible_of_derived_single_invertible _ hfaithC hSingleInv
  have : Module.Invertible B (Module.Dual K B) := Module.Invertible.congr q
  exact Module.Invertible.congr eDual

/-- An invertible module placed in degree zero is an invertible object of the derived category.
-/
theorem isInvertible_single_of_invertible {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    [Module.Invertible R M] :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
    MonoidalCategory.IsInvertible
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) := by
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  refine ((DerivedCategory.Invertible.isInvertible_iff_locallyShiftedUnit _).1).mpr ?_
  intro p hp
  obtain ⟨s, hs, hfree⟩ := Module.Invertible.exists_finset_free_localization (R := R) (M := M)
  obtain ⟨r, hrs, hrp⟩ : ∃ r ∈ s, r ∉ p := Set.not_subset.mp fun h ↦
    hp.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  refine ⟨r, hrp, 0, ?_⟩
  let Rr := Localization.Away r
  have hflat : (algebraMap R Rr).Flat := by
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  have := hfree r hrs
  let eB : Rr ⊗[R] M ≃ₗ[Rr] LocalizedModule.Away r M :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers r) Rr
      (LocalizedModule.mkLinearMap (Submonoid.powers r) M)).equiv
  have : Module.Free Rr (Rr ⊗[R] M) := Module.Free.of_equiv eB.symm
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := Rr) (M := Rr ⊗[R] M)).mp this
  exact ⟨Dualizing.totalDerivedExtensionScalarsSingleIsoOfFlat (algebraMap R Rr) hflat M ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} Rr) 0).mapIso
      (DCAG.TensorProductPushout.extendScalarsObjIso M ≪≫ LinearEquiv.toModuleIso e)⟩

/-- Let `k` be a field and `B` a nonzero finite `k`-algebra. If `Hom_k(B, k)` is an invertible
`B`-module, then `B` is a Gorenstein ring. -/
theorem isGorensteinRing_of_invertible_dual
    {k : Type u} {B : Type v} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Nontrivial B] [IsNoetherianRing B]
    [Module.Invertible B (Module.Dual k B)] :
    Dualizing.IsGorensteinRing B := by
  obtain ⟨K, _, _, _, ⟨q⟩, ⟨eDual⟩⟩ :=
    exists_field_coextendScalars_equiv_dual (k := k) (B := B)
  have : Module.Invertible B ((ModuleCat.coextendScalars (algebraMap K B)).obj
      (ModuleCat.of K K)) := Module.Invertible.congr (q.trans eDual).symm
  exact (isGorensteinRing_iff_isInvertible_single_coextendScalars (K := K) (B := B)).mpr
    (isInvertible_single_of_invertible _)

end DCAG.Discriminant
