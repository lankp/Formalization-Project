/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/FiniteLengthMatlisDuality/DerivedHomHeart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complex.Local
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.Matlis
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived Hom into a dualizing complex on modules of finite length

Let `K` be a normalized dualizing complex over a Noetherian local ring `A`.  For a module `N` of
finite length, `RHom_A(N, K)` is concentrated in degree `0`, and its cohomology there has finite
length.  This gives a contravariant self-equivalence of the category of modules of finite length.

## Main definitions

* `Dualizing.derivedHomFiniteLengthFunctor`: the functor `N ↦ RHom_A(N, K)` on modules of finite
  length.
* `Dualizing.matlisDualFiniteLengthFunctor`: the functor `N ↦ Hom_A(N, E)[0]` on modules of finite
  length.

## Main results

* `Dualizing.finite_homology_singleFunctor_obj`: the cohomology of a finite module in degree `0` is
  finite.
* `Module.supportDim_le_of_support_subset`: the dimension of the support is monotone in the support.
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe u v u' v' w'

namespace Dualizing

/-- A simple module killed by an ideal `I` is simple over `A / I`. -/
private lemma isSimpleModule_quotient_of_torsion
    (A : Type u) [CommRing A] (I : Ideal A)
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    [IsSimpleModule A M]
    (hT : Module.IsTorsionBySet A M (I : Set A)) :
    letI := hT.module
    IsSimpleModule (A ⧸ I) M := by
  let := hT.module
  let e := Submodule.orderIsoOfAlgebraMapSurjective
    (R := A) (S := A ⧸ I) (M := M) (Ideal.Quotient.mk_surjective (I := I))
  have : IsSimpleOrder (Submodule A M) :=
    (isSimpleModule_iff A M).mp inferInstance
  exact (isSimpleModule_iff (A ⧸ I) M).mpr e.isSimpleOrder

/-- The contravariant functor `N ↦ RHom_A(N, K)` on modules of finite length. -/
public noncomputable def derivedHomFiniteLengthFunctor (A : Type u) [CommRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) :
    (FiniteLengthModules.{u, v} A)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{max v u} A) :=
  Functor.prod'
      ((ObjectProperty.ι
          (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)).op ⋙
        (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).op)
      ((Functor.const _).obj K) ⋙
    (derivedHomAdjunctionOverRing.{u, v} A).hom

/-- The contravariant functor `N ↦ Hom_A(N, E)[0]` on modules of finite length. -/
public noncomputable abbrev matlisDualFiniteLengthFunctor (A : Type u) [CommRing A]
    (E : ModuleCat.{max v u} A) :
    (FiniteLengthModules.{u, v} A)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{max v u} A) :=
  (ObjectProperty.ι
      (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)).op ⋙
    MonoidalClosed.internalHom ⋙
  (evaluation (ModuleCat.{max v u} A) (ModuleCat.{max v u} A)).obj E ⋙
    DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0

/-- A finite module placed in degree zero has finite cohomology in every degree. -/
lemma finiteCohomology_single
    (A : Type u) [CommRing A]
    (M : ModuleCat.{max v u} A) [Module.Finite A M] (i : ℤ) :
    Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M)) := by
  let H : ModuleCat.{max v u} A :=
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M)
  by_cases hi : i = 0
  · subst i
    let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} A) 0).app M
    let f : M →ₗ[A] H := ModuleCat.homEquiv e.inv
    have hf : Function.Surjective f := by
      intro x
      refine ⟨ModuleCat.homEquiv e.hom x, ?_⟩
      change e.inv (e.hom x) = x
      exact congrArg (fun g : H ⟶ H => g x) e.hom_inv_id
    exact Module.Finite.of_surjective f hf
  · let : ((DerivedCategory.Plus.singleFunctor (ModuleCat.{max v u} A) 0).obj M).IsGE
        0 := inferInstance
    let : ((DerivedCategory.Plus.singleFunctor (ModuleCat.{max v u} A) 0).obj M).IsLE
        0 := inferInstance
    let N := (DerivedCategory.Plus.homologyFunctor (ModuleCat.{max v u} A) i).obj
      ((DerivedCategory.Plus.singleFunctor (ModuleCat.{max v u} A) 0).obj M)
    have hz : Limits.IsZero N := by
      by_cases hlt : i < 0
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hlt
      · have hgt : 0 < i := by omega
        exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hgt
    have hzero : ∀ x : N, x = 0 := fun x => by
      have hh := congrArg (fun f : N ⟶ N => f x) (hz.eq_of_tgt (0 : N ⟶ N) (𝟙 N))
      simpa using hh.symm
    have htop : (⊤ : Submodule A N) = ⊥ := by ext x; simp [hzero x]
    change Module.Finite A N
    exact Module.Finite.of_fg_top (htop.symm ▸ Submodule.fg_bot)

/-- The cohomology modules of a finite module, as a complex in degree `0`, are finite. -/
lemma finite_homology_singleFunctor_obj
    (A : Type u) [CommRing A]
    (M : ModuleCat.{max v u} A) [Module.Finite A M] (i : ℤ) :
    Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M)) := by
  by_cases hi : i = 0
  · subst i
    have : Module.Finite A ((𝟭 (ModuleCat.{max v u} A)).obj M) := ‹Module.Finite A M›
    exact Module.Finite.equiv ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} A) 0).app M).symm.toLinearEquiv
  · have hz : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M)) := by
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact DerivedCategory.isZero_of_isGE _ 0 i hlt
      · exact DerivedCategory.isZero_of_isLE _ 0 i hgt
    have := ModuleCat.subsingleton_of_isZero hz
    infer_instance

/-- A module of finite length is Noetherian. -/
private lemma isNoetherian_of_isFiniteLength
    {A : Type u} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) : IsNoetherian A M :=
  (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1

/-- The support of a module of finite length over a local ring is contained in the closed point. -/
private lemma support_subset_closedPoint_of_isFiniteLength
    {A : Type*} [CommRing A] [IsLocalRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) : Module.support A M ⊆ {IsLocalRing.closedPoint A} := by
  have : IsNoetherian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  rcases subsingleton_or_nontrivial M with _ | _
  · rw [Module.support_eq_empty]
    exact Set.empty_subset _
  · exact (support_eq_closedPoint_of_isFiniteLength hM).subset

/-- An element that kills `M` kills `Ext^i_A(M, K)`. -/
private lemma annihilator_le_ext_annihilator
    (A : Type u) [CommRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ) :
    Module.annihilator A M ≤
      Module.annihilator A
        (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M)) K i) := by
  intro a ha
  rw [Module.mem_annihilator] at ha ⊢
  intro x
  let S := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
    (ModuleCat.of A M)
  have hzero : LinearMap.lsmul A M a = 0 := by
    ext m
    exact ha m
  have hmap : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
      (ModuleCat.ofHom (LinearMap.lsmul A M a)) = a • 𝟙 S := by
    have hcat : ModuleCat.ofHom (LinearMap.lsmul A M a) =
        a • 𝟙 (ModuleCat.of A M) := by
      apply ModuleCat.hom_ext
      ext m
      simp [LinearMap.lsmul_apply]
    rw [hcat, Functor.map_smul, CategoryTheory.Functor.map_id]
  change a • (x : S ⟶ K⟦i⟧) = 0
  calc
    a • x = (a • 𝟙 S) ≫ x := by simp
    _ = (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
          (ModuleCat.ofHom (LinearMap.lsmul A M a)) ≫ x := by rw [hmap]
    _ = 0 := by rw [hzero]; simp

/-- The support of `Ext^i_A(M, K)` is contained in that of `M`, for `M` finite. -/
private lemma ext_support_subset
    (A : Type u) [CommRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ) :
    Module.support A
        (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M)) K i) ⊆ Module.support A M := by
  intro p hp
  exact (Module.mem_support_iff_of_finite (R := A) (M := M)).2
    ((annihilator_le_ext_annihilator A M K i).trans
      (Module.annihilator_le_of_mem_support hp))

/-- If the support of `M` is contained in that of `N`, its dimension is at most that of the support
of `N`. -/
lemma _root_.Module.supportDim_le_of_support_subset
    {A : Type u} [CommRing A]
    {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (h : Module.support A M ⊆ Module.support A N) :
    Module.supportDim A M ≤ Module.supportDim A N := by
  change Order.krullDim (Module.support A M) ≤
    Order.krullDim (Module.support A N)
  exact Order.krullDim_le_of_strictMono
    (fun p : Module.support A M ↦ ⟨p.1, h p.2⟩) fun _ _ ↦ id

/-- `Ext^i_A(M, K)` has finite length if it is finite and `M` has finite length. -/
private lemma finiteLength_ext_of_finiteLength
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ)
    (hM : IsFiniteLength A M)
    [Module.Finite A
      (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A M)) K i)] :
    IsFiniteLength A
      (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A M)) K i) := by
  let : IsNoetherian A M := isNoetherian_of_isFiniteLength hM
  exact isFiniteLength_of_support_subset
    ((ext_support_subset A M K i).trans (support_subset_closedPoint_of_isFiniteLength hM))

/-- `Ext^i_A(M, K)` has finite length for `K` a dualizing complex and `M` of finite length. -/
private lemma finiteLength_ext_into_dualizing
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K) (i : ℤ)
    (hM : IsFiniteLength A M) :
    IsFiniteLength A
      (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A M)) K i) := by
  let : IsNoetherian A M := isNoetherian_of_isFiniteLength hM
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
    (ModuleCat.of A M)
  have hX : ∀ j : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj X) :=
    finite_homology_singleFunctor_obj A (ModuleCat.of A M)
  have hH := dualizingDerivedHom_finiteCohomology A K hK X hX i
  let e := extIntoOmegaAtLinearEquiv A K i (ModuleCat.of A M)
  have : Module.Finite A
      (DerivedCategory.Ext X K i) :=
    Module.Finite.equiv e.symm
  exact finiteLength_ext_of_finiteLength A M K i hM

/-- `Ext^n_A(κ, K) = 0` for `n ≠ 0`, for `κ` the residue field and `K` a normalized dualizing
complex. -/
private lemma residueField_ext_eq_zero_of_ne_zero
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ φ : ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
      ((ModuleCat.uliftFunctor.{v} A).obj
        (ModuleCat.of A (IsLocalRing.ResidueField A)))) ⟶ K⟦n⟧,
      φ = 0 := by
  let k := IsLocalRing.ResidueField A
  let f := IsLocalRing.residue A
  let R := ModuleCat.restrictScalars.{max v u} f
  let F := derivedHom.{u, v} f
  let : F.CommShift ℤ := by
    dsimp [F, derivedHom]
    infer_instance
  let M_k := (ModuleCat.uliftFunctor.{v} k).obj (ModuleCat.of k k)
  let S_k := (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj M_k
  obtain ⟨e⟩ := hK.2
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} f
  let α := R.mapDerivedCategorySingleFunctor 0
  intro φ
  let u : R.mapDerivedCategory.obj S_k ⟶ K⟦n⟧ := α.hom.app M_k ≫ φ
  let w : S_k ⟶ F.obj (K⟦n⟧) := (adj.homEquiv S_k (K⟦n⟧)) u
  let β := (F.commShiftIso n).app K
  let γ := (shiftFunctor (DerivedCategory (ModuleCat.{max v u} k)) n).mapIso e
  have hw : w ≫ β.hom ≫ γ.hom = 0 :=
    residueSingle_shift_hom_eq_zero k n hn _
  have hw' : w ≫ β.hom = 0 :=
    (Preadditive.IsIso.comp_right_eq_zero (w ≫ β.hom) γ.hom).mp
      (by simpa only [Category.assoc] using hw)
  have hw'' : w = 0 :=
    (Preadditive.IsIso.comp_right_eq_zero _ _).mp hw'
  have hu : u = 0 := by
    apply (adj.homEquiv S_k (K⟦n⟧)).injective
    simpa [w] using hw''
  have : IsIso (α.hom.app M_k) := (α.app M_k).isIso_hom
  exact (Preadditive.IsIso.comp_left_eq_zero (α.hom.app M_k) φ).mp hu

/-- `Ext^n_A(M, K) = 0` for `n ≠ 0`, for `M` simple and `K` a normalized dualizing complex. -/
private lemma simpleModule_ext_eq_zero_of_ne_zero
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    [IsSimpleModule A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (n : ℤ) (hn : n ≠ 0) :
    ∀ φ : ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
      (ModuleCat.of A M)) ⟶ K⟦n⟧, φ = 0 := by
  obtain ⟨e⟩ := IsLocalRing.nonempty_linearEquiv_residueField A M
  let e' : M ≃ₗ[A] ULift.{v} (IsLocalRing.ResidueField A) :=
    e.trans ULift.moduleEquiv.symm
  let eM : ModuleCat.of A M ≅
      (ModuleCat.uliftFunctor.{v} A).obj
        (ModuleCat.of A (IsLocalRing.ResidueField A)) := e'.toModuleIso
  let eD := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).mapIso eM
  intro φ
  have hz := residueField_ext_eq_zero_of_ne_zero A K hK n hn
    (eD.inv ≫ φ)
  exact (Preadditive.IsIso.comp_left_eq_zero eD.inv φ).mp hz

/-- `Ext^n_A(M, K) = 0` for `n ≠ 0`, for `M` of finite length and `K` a normalized dualizing
complex. -/
private lemma finiteLength_ext_eq_zero_of_ne_zero
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (n : ℤ) (hn : n ≠ 0) (hM : IsFiniteLength A M) :
    ∀ φ : ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
      (ModuleCat.of A M)) ⟶ K⟦n⟧, φ = 0 := by
  induction hM with
  | @of_subsingleton M _ _ _ =>
      have hzero : Limits.IsZero (ModuleCat.of A M) :=
        (ModuleCat.isZero_iff_subsingleton).2 inferInstance
      have hzero' : Limits.IsZero
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M)) :=
        Functor.map_isZero _ hzero
      intro φ
      exact hzero'.eq_of_src φ 0
  | @of_simple_quotient M _ _ N _ _ ih =>
      let S : ShortComplex (ModuleCat.{max v u} A) :=
        ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ
          (LinearMap.exact_subtype_mkQ N).linearMap_comp_eq_zero
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
        (LinearMap.exact_subtype_mkQ N) N.subtype_injective N.mkQ_surjective
      let T := hS.singleTriangle
      have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{max v u} A)) :=
        hS.singleTriangle_distinguished
      intro φ
      have hz : T.mor₁ ≫ φ = 0 := ih _
      obtain ⟨ψ, hψ⟩ := T.yoneda_exact₂ hT φ hz
      have hψ0 : ψ = 0 :=
        simpleModule_ext_eq_zero_of_ne_zero A (M ⧸ N) K hK n hn ψ
      rw [hψ0] at hψ
      simpa using hψ

/-- `RHom_A(M, K)` is concentrated in degree `0`, for `M` of finite length and `K` a normalized
dualizing complex. -/
private lemma finiteLength_derivedHom_isGE_and_isLE
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (hM : IsFiniteLength A M) :
    let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
      (ModuleCat.of A M)
    let Y := (dualizingDerivedHomFunctor A K).obj (.op X)
    Y.IsGE 0 ∧ Y.IsLE 0 := by
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
    (ModuleCat.of A M)
  let Y := (dualizingDerivedHomFunctor A K).obj (.op X)
  have hzero (i : ℤ) (hi : i ≠ 0) :
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj Y) := by
    let H := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj Y
    let e := extIntoOmegaAtLinearEquiv A K i (ModuleCat.of A M)
    have hz : ∀ x : H, x = 0 := by
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [finiteLength_ext_eq_zero_of_ne_zero A M K hK i hi hM y]
      exact map_zero e
    exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  exact ⟨(DerivedCategory.isGE_iff Y 0).2 fun i hi ↦ hzero i (by lia),
    (DerivedCategory.isLE_iff Y 0).2 fun i hi ↦ hzero i (by lia)⟩

/-- `H^0(RHom_A(M, K))` has finite length, for `M` of finite length and `K` a normalized dualizing
complex. -/
private lemma finiteLength_derivedHom_homologyZero
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (hM : IsFiniteLength A M) :
    IsFiniteLength A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
        ((dualizingDerivedHomFunctor A K).obj (.op
          ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
            (ModuleCat.of A M))))) := by
  let e := extIntoOmegaAtLinearEquiv A K 0 (ModuleCat.of A M)
  exact e.isFiniteLength
    (finiteLength_ext_into_dualizing A M K hK.1 0 hM)

/-- The functor `N ↦ H^0(RHom_A(N, K))` on modules of finite length. -/
private noncomputable def derivedHomFiniteLengthHeartFunctor
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    (FiniteLengthModules.{u, v} A)ᵒᵖ ⥤ FiniteLengthModules.{u, v} A where
  obj N := ⟨
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
      ((derivedHomFiniteLengthFunctor A K).obj N),
    finiteLength_derivedHom_homologyZero A N.unop.obj K hK N.unop.property⟩
  map {N N'} f := ⟨
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).map
      ((derivedHomFiniteLengthFunctor A K).map f)⟩
  map_id N := by
    ext
    simp
  map_comp f g := by
    ext
    simp [Functor.map_comp]

/-- An isomorphism between the cohomologies in degree `0` of two objects concentrated in degree `0`
comes from an isomorphism of the objects. -/
private lemma exists_iso_homologyFunctor_map_eq
    {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{w'} C]
    {Y Z : DerivedCategory C} (hY : Y.IsLE 0) (hY' : Y.IsGE 0) (hZ : Z.IsLE 0) (hZ' : Z.IsGE 0)
    (m : (DerivedCategory.homologyFunctor C 0).obj Y ≅
      (DerivedCategory.homologyFunctor C 0).obj Z) :
    ∃ e : Y ≅ Z, (DerivedCategory.homologyFunctor C 0).map e.hom = m.hom := by
  obtain ⟨f, hf⟩ := (DerivedCategory.bijective_homologyFunctor_map 0 Y Z hY hY' hZ hZ').2 m.hom
  obtain ⟨g, hg⟩ := (DerivedCategory.bijective_homologyFunctor_map 0 Z Y hZ hZ' hY hY').2 m.inv
  dsimp only at hf hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (DerivedCategory.bijective_homologyFunctor_map 0 Y Y hY hY' hY hY').1
    simp [hf, hg]
  · apply (DerivedCategory.bijective_homologyFunctor_map 0 Z Z hZ hZ' hZ hZ').1
    simp [hf, hg]

/-- A functor to the derived category with values concentrated in degree `0` is its cohomology in
degree `0`. -/
private noncomputable def isoCompSingleFunctorOfIsLEOfIsGE
    {J : Type u} [Category.{v} J]
    {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{w'} C]
    (B : J ⥤ DerivedCategory C)
    (hLE : ∀ j, (B.obj j).IsLE 0)
    (hGE : ∀ j, (B.obj j).IsGE 0) :
    B ≅ (B ⋙ DerivedCategory.homologyFunctor C 0) ⋙
      DerivedCategory.singleFunctor C 0 := by
  let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  let G := (B ⋙ DerivedCategory.homologyFunctor C 0) ⋙ DerivedCategory.singleFunctor C 0
  have hLE' (j : J) : (G.obj j).IsLE 0 := inferInstanceAs
    (((DerivedCategory.singleFunctor C 0).obj
      ((DerivedCategory.homologyFunctor C 0).obj (B.obj j))).IsLE 0)
  have hGE' (j : J) : (G.obj j).IsGE 0 := inferInstanceAs
    (((DerivedCategory.singleFunctor C 0).obj
      ((DerivedCategory.homologyFunctor C 0).obj (B.obj j))).IsGE 0)
  choose e he using fun j ↦ exists_iso_homologyFunctor_map_eq (hLE j) (hGE j) (hLE' j) (hGE' j)
    (ε.app ((DerivedCategory.homologyFunctor C 0).obj (B.obj j))).symm
  refine NatIso.ofComponents e fun {j k} u ↦ ?_
  apply (DerivedCategory.bijective_homologyFunctor_map 0 (B.obj j) (G.obj k)
    (hLE j) (hGE j) (hLE' k) (hGE' k)).1
  dsimp only
  rw [Functor.map_comp, Functor.map_comp, he, he]
  exact ε.inv.naturality ((DerivedCategory.homologyFunctor C 0).map (B.map u))

/-- `RHom_A(N, K)` is its cohomology in degree `0`, naturally in the module `N` of finite length. -/
private noncomputable def derivedHomFiniteLengthIsoSingleHomology
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    derivedHomFiniteLengthFunctor A K ≅
      (derivedHomFiniteLengthHeartFunctor A K hK ⋙
        ObjectProperty.ι
          (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)) ⋙
        DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0 :=
  isoCompSingleFunctorOfIsLEOfIsGE _
    (fun N ↦ (finiteLength_derivedHom_isGE_and_isLE A N.unop.obj K hK N.unop.property).2)
    (fun N ↦ (finiteLength_derivedHom_isGE_and_isLE A N.unop.obj K hK N.unop.property).1)

/-- A module of finite length, in degree `0`, as an object of the coherent derived category. -/
private noncomputable def finiteLengthSingleToCoherent
    (A : Type u) [CommRing A] :
    FiniteLengthModules.{u, v} A ⥤
      CoherentDerivedCategory A where
  obj M := ⟨
    (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj M.obj,
    fun i ↦ by
      let : IsNoetherian A M.obj := isNoetherian_of_isFiniteLength M.property
      exact finite_homology_singleFunctor_obj A M.obj i⟩
  map {M N} f := ⟨(DerivedCategory.singleFunctor
    (ModuleCat.{max v u} A) 0).map f.hom⟩
  map_id M := by
    ext
    simp
  map_comp f g := by
    ext
    simp [Functor.map_comp]

/-- `finiteLengthSingleToCoherent` is fully faithful. -/
private noncomputable def fullyFaithfulFiniteLengthSingleToCoherent (A : Type u) [CommRing A] :
    (finiteLengthSingleToCoherent.{u, v} A).FullyFaithful where
  preimage {X Y} f := ⟨(DerivedCategory.singleFunctor
    (ModuleCat.{max v u} A) 0).preimage f.hom⟩
  map_preimage f := by
    ext
    simp [finiteLengthSingleToCoherent]
  preimage_map f := by
    ext
    simp [finiteLengthSingleToCoherent]

/-- `N ↦ RHom_A(N, K)` is the restriction of the duality of the coherent derived category. -/
private lemma derivedHomFiniteLengthFunctor_eq_coherentRestriction
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    derivedHomFiniteLengthFunctor A K =
      (finiteLengthSingleToCoherent A).op ⋙
        coherentDualizingDerivedHomFunctor A K hK.1 ⋙
          ObjectProperty.ι
            (P := fun X : DerivedCategory (ModuleCat.{max v u} A) =>
              ∀ i : ℤ, Module.Finite A
                ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj X)) := by
  rfl

/-- `N ↦ H^0(RHom_A(N, K))` is fully faithful on modules of finite length. -/
private noncomputable def fullyFaithfulDerivedHomFiniteLengthHeartFunctor
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    (derivedHomFiniteLengthHeartFunctor A K hK).FullyFaithful := by
  let G := coherentDualizingDerivedHomFunctor.{u, v} A K hK.1
  let P : ObjectProperty (DerivedCategory (ModuleCat.{max v u} A)) :=
    fun X ↦ ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj X)
  let I := ObjectProperty.ι P
  haveI : G.IsEquivalence :=
    coherentDualizingDerivedHom_isEquivalence A K hK.1
  have hR : (derivedHomFiniteLengthFunctor A K).FullyFaithful := by
    rw [derivedHomFiniteLengthFunctor_eq_coherentRestriction A K hK]
    exact ((fullyFaithfulFiniteLengthSingleToCoherent A).op.comp
      (Functor.FullyFaithful.ofFullyFaithful G)).comp
        (Functor.FullyFaithful.ofFullyFaithful I)
  let J := ObjectProperty.ι
    (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)
  let S := DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0
  have hComp : ((derivedHomFiniteLengthHeartFunctor A K hK ⋙ J) ⋙ S).FullyFaithful :=
    hR.ofIso (derivedHomFiniteLengthIsoSingleHomology A K hK)
  exact Functor.FullyFaithful.ofCompFaithful
    (F := derivedHomFiniteLengthHeartFunctor A K hK) (G := J ⋙ S) hComp

/-- `N ↦ H^0(RHom_A(N, K))` is essentially surjective on modules of finite length. -/
private lemma derivedHomFiniteLengthHeartFunctor_essSurj
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    (derivedHomFiniteLengthHeartFunctor A K hK).EssSurj := by
  let H := derivedHomFiniteLengthHeartFunctor A K hK
  let S := finiteLengthSingleToCoherent.{u, v} A
  let G := coherentDualizingDerivedHomFunctor.{u, v} A K hK.1
  let P : ObjectProperty (DerivedCategory (ModuleCat.{max v u} A)) :=
    fun X ↦ ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj X)
  let I := ObjectProperty.ι P
  let h₀ := DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0
  let σ := DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0
  let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{max v u} A) 0
  let β := coherentDerivedBidualityIso A K hK.1
  constructor
  intro N
  let M := H.obj (.op N)
  let X := S.obj N
  let Y := G.obj (.op X)
  let eD := (derivedHomFiniteLengthIsoSingleHomology A K hK).app (.op N)
  let eC : Y ≅ S.obj M := P.isoMk eD
  let eC' : G.obj (.op (S.obj M)) ≅ X :=
    G.mapIso eC.op ≪≫ (β.app X).symm
  let eH := h₀.mapIso (I.mapIso eC') ≪≫ ε.app N.obj
  exact ⟨.op M, ⟨(ObjectProperty.isoMk
    (P := fun L : ModuleCat.{max v u} A ↦ IsFiniteLength A L) eH)⟩⟩

/-- `N ↦ H^0(RHom_A(N, K))` is a contravariant self-equivalence of the category of modules of finite
length. -/
private lemma derivedHomFiniteLengthHeartFunctor_isEquivalence
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    (derivedHomFiniteLengthHeartFunctor A K hK).IsEquivalence := by
  let hFF := fullyFaithfulDerivedHomFiniteLengthHeartFunctor A K hK
  exact ⟨hFF.faithful, hFF.full,
    derivedHomFiniteLengthHeartFunctor_essSurj A K hK⟩

/-- A module of finite length over `A` killed by an ideal `I` with `A / I` Artinian has finite
length over `A / I`. -/
private lemma finiteLength_over_artinian_quotient
    (A : Type u) [CommRing A] (I : Ideal A)
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) (hI : I ≤ Module.annihilator A M)
    (hAI : IsArtinianRing (A ⧸ I)) :
    let hT : Module.IsTorsionBySet A M
      ((I : Ideal A) : Set A) := by
      intro x a
      exact Module.mem_annihilator.mp (hI a.2) x
    letI := hT.module
    IsFiniteLength (A ⧸ I) M := by
  let hT : Module.IsTorsionBySet A M
    ((I : Ideal A) : Set A) := by
    intro x a
    exact Module.mem_annihilator.mp (hI a.2) x
  let := hT.module
  let : IsScalarTower A (A ⧸ I) M := hT.isScalarTower
  let : IsNoetherian A M := isNoetherian_of_isFiniteLength hM
  exact ((IsArtinianRing.tfae (A ⧸ I) M).out 1 4).mp
    (Module.Finite.of_restrictScalars_finite A (A ⧸ I) M)

end Dualizing

end
