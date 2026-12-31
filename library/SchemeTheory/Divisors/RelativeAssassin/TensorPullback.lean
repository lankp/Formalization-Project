/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RelativeAssassin/TensorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen
public import SchemeTheory.MoreOnMorphisms.FibreStalk
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# The associated points of a flat tensor product

Let `f : X ⟶ S` be a morphism of schemes, `F` a module on `X` flat over `S` and `G` a module on `S`.
The associated points of `F ⊗ f^* G` contain the associated points of the restriction of `F` to the
fiber over each associated point of `G`. If `S` is locally Noetherian, there are no others. On
stalks this is the statement on associated primes of a flat tensor product.

## Main results

* `AlgebraicGeometry.relativeAssassin_subset_associatedPoints_tensor_pullback`
* `AlgebraicGeometry.associatedPoints_tensor_pullback_eq_relativeAssassin`

## References

* [Stacks Project, Tag 05DB](https://stacks.math.columbia.edu/tag/05DB)
-/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Associated primes of isomorphic modules -/

/-- Isomorphic modules have the same associated primes. -/
private lemma assStacks_eq_of_linearEquiv
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    strictlyAssociatedPrimes R M = strictlyAssociatedPrimes R N :=
  (strictlyAssociatedPrimes_subset_of_injective (f := e.toLinearMap) e.injective).antisymm
    (strictlyAssociatedPrimes_subset_of_injective (f := e.symm.toLinearMap) e.symm.injective)

/-- An ideal is associated to a module if and only if it is associated to an isomorphic one. -/
private lemma mem_assStacks_congr
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {p : Ideal R} :
    p ∈ strictlyAssociatedPrimes R M ↔ p ∈ strictlyAssociatedPrimes R N := by
  rw [assStacks_eq_of_linearEquiv e]

/-! ### Associated primes of a flat tensor product -/

/-- Let `N` be flat over `R` and `p` an associated prime of `M`. The associated primes of `N ⧸ pN`
over `S` are associated to `N ⊗[R] M`. -/
private lemma exact_associated_primes_tensor_flat_fiber_subset
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] [Module.Flat R N]
    (p : Ideal R) (hp : p ∈ strictlyAssociatedPrimes R M)
    (q : Ideal S)
    (hq : q ∈ strictlyAssociatedPrimes S
      (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) :
    q ∈ strictlyAssociatedPrimes S (N ⊗[R] M) := by
  refine (strictlyAssociatedPrimes_tensorProduct_of_flat (R := R) (S := S) (M := M) (N := N)).1 ?_
  simp only [Set.mem_iUnion]
  exact ⟨p, hp, hq⟩

/-- Let `N` be flat over a Noetherian ring `R`. The associated primes of `N ⊗[R] M` over `S` are
those of `N ⧸ pN` for the associated primes `p` of `M`. -/
private lemma exact_associated_primes_tensor_flat_fiber_eq
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] [Module.Flat R N] [IsNoetherianRing R] :
    strictlyAssociatedPrimes S (N ⊗[R] M) =
      ⋃ p ∈ associatedPrimes R M,
        strictlyAssociatedPrimes S
          (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N))) :=
  (strictlyAssociatedPrimes_tensorProduct_of_flat (R := R) (S := S) (M := M) (N := N)).2
    inferInstance

/-- Let `N` be flat over `R` and `p` a prime ideal. An element outside `p` is a nonzerodivisor on `N
⧸ pN`. -/
private lemma eq_zero_of_smul_eq_zero_of_notMem {R S N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [Module.Flat R N] (p : Ideal R) [p.IsPrime] {r : R} (hr : r ∉ p)
    {w : N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N))} (hw : algebraMap R S r • w = 0) :
    w = 0 := by
  have hsub : (p.map (algebraMap R S) • (⊤ : Submodule S N)).restrictScalars R =
      p • (⊤ : Submodule R N) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  let e : N ⊗[R] (R ⧸ p) ≃ₗ[R] N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)) :=
    (TensorProduct.tensorQuotEquivQuotSMul N p).trans
    ((Submodule.quotEquivOfEq _ _ hsub.symm).trans
      (Submodule.Quotient.restrictScalarsEquiv R
        (p.map (algebraMap R S) • (⊤ : Submodule S N))))
  have hreg : IsSMulRegular (R ⧸ p) r := by
    refine IsSMulRegular.of_right_eq_zero_of_smul fun a ha ↦ ?_
    rw [Algebra.smul_def] at ha
    exact (mul_eq_zero.mp ha).resolve_left fun h ↦ hr (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hw' : r • e.symm w = 0 := by
    rw [← LinearEquiv.map_smul, ← IsScalarTower.algebraMap_smul S r w, hw, LinearEquiv.map_zero]
  have hreg' : IsSMulRegular (N ⊗[R] (R ⧸ p)) r := hreg.lTensor N
  exact (LinearEquiv.map_eq_zero_iff e.symm).mp (hreg'.right_eq_zero_of_smul hw')

/-- Let `N` be flat over a local ring `R` and `p` a prime ideal. If the maximal ideal of `S` is
associated to `N ⧸ pN`, then `p` is the maximal ideal. -/
private lemma maximalIdeal_eq_of_maximalIdeal_associated_quotient
    {R S N : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] [Module.Flat R N]
    (p : Ideal R) (hp : p.IsPrime) (hpmax : p ≤ IsLocalRing.maximalIdeal R)
    (hq : IsLocalRing.maximalIdeal S ∈ strictlyAssociatedPrimes S
      (N ⧸ (p.map (algebraMap R S) • (⊤ : Submodule S N)))) :
    p = IsLocalRing.maximalIdeal R := by
  by_contra hne
  have hplt : p < IsLocalRing.maximalIdeal R := lt_of_le_of_ne hpmax hne
  have hnot : ¬ IsLocalRing.maximalIdeal R ≤ p := not_le_of_gt hplt
  change ¬ (IsLocalRing.maximalIdeal R : Set R) ⊆ (p : Set R) at hnot
  obtain ⟨r, hrmax, hrp⟩ := Set.not_subset.mp hnot
  obtain ⟨_, z, hz⟩ := mem_strictlyAssociatedPrimes_iff_colon_singleton.mp hq
  have hrkill : algebraMap R S r • z = 0 := by
    have h : algebraMap R S r ∈ IsLocalRing.maximalIdeal S := map_nonunit _ r hrmax
    rwa [← hz, Submodule.mem_colon_singleton, Submodule.mem_bot] at h
  rw [eq_zero_of_smul_eq_zero_of_notMem p hrp hrkill] at hz
  refine (IsLocalRing.maximalIdeal.isMaximal S).ne_top (hz.symm.trans ?_)
  ext a
  simp [Submodule.mem_colon_singleton]

/-- Let `R → S` be a surjective homomorphism of local rings. The maximal ideal of `S` is associated
to an `S`-module if and only if that of `R` is. -/
private lemma maximalIdeal_mem_assStacks_surjective_iff
    {R S M : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] (hsurj : Function.Surjective (algebraMap R S)) :
    IsLocalRing.maximalIdeal S ∈ strictlyAssociatedPrimes S M ↔
      IsLocalRing.maximalIdeal R ∈ strictlyAssociatedPrimes R M := by
  have hcomap (m : M) :
      Ideal.comap (algebraMap R S) ((⊥ : Submodule S M).colon {m}) =
        (⊥ : Submodule R M).colon {m} := by
    ext r
    simp only [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot]
    rw [IsScalarTower.algebraMap_smul S]
  rw [mem_strictlyAssociatedPrimes_iff_colon_singleton,
    mem_strictlyAssociatedPrimes_iff_colon_singleton]
  constructor
  · rintro ⟨_, m, hm⟩
    refine ⟨(IsLocalRing.maximalIdeal.isMaximal R).isPrime, m, ?_⟩
    calc
      (⊥ : Submodule R M).colon {m} =
          Ideal.comap (algebraMap R S) ((⊥ : Submodule S M).colon {m}) := (hcomap m).symm
      _ = Ideal.comap (algebraMap R S) (IsLocalRing.maximalIdeal S) := by rw [hm]
      _ = IsLocalRing.maximalIdeal R := IsLocalRing.maximalIdeal_comap _
  · rintro ⟨_, m, hm⟩
    refine ⟨(IsLocalRing.maximalIdeal.isMaximal S).isPrime, m, ?_⟩
    calc
      (⊥ : Submodule S M).colon {m} =
          Ideal.map (algebraMap R S)
            (Ideal.comap (algebraMap R S) ((⊥ : Submodule S M).colon {m})) :=
        (Ideal.map_comap_of_surjective _ hsurj _).symm
      _ = Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) := by rw [hcomap m, hm]
      _ = IsLocalRing.maximalIdeal S :=
        IsLocalRing.map_maximalIdeal_of_surjective _ hsurj

/-- Let `M` be flat over a Noetherian local ring `R`. The maximal ideal of `A` is associated to `M
⊗[R] N` if and only if the maximal ideal `m` of `R` is associated to `N` and that of `A` to `M ⧸
mM`. -/
private lemma maximalIdeal_mem_assStacks_tensor_iff
    {R A M N : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [IsLocalHom (algebraMap R A)]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] [Module.Flat R M]
    [AddCommGroup N] [Module R N] :
    IsLocalRing.maximalIdeal A ∈ strictlyAssociatedPrimes A (M ⊗[R] N) ↔
      IsLocalRing.maximalIdeal R ∈ strictlyAssociatedPrimes R N ∧
        IsLocalRing.maximalIdeal A ∈ strictlyAssociatedPrimes A
          (M ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R A) •
            (⊤ : Submodule A M)) := by
  constructor
  · intro h
    rw [exact_associated_primes_tensor_flat_fiber_eq (R := R) (S := A) (M := N) (N := M)] at h
    simp only [Set.mem_iUnion] at h
    obtain ⟨p, hp, hq⟩ := h
    have hprime : p.IsPrime := by
      rw [AssociatedPrimes.mem_iff] at hp
      exact hp.1
    have hpmax : p ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal hprime.ne_top
    have hp_eq : p = IsLocalRing.maximalIdeal R :=
      maximalIdeal_eq_of_maximalIdeal_associated_quotient p hprime hpmax hq
    subst p
    refine ⟨?_, hq⟩
    rwa [strictlyAssociatedPrimes_eq_associatedPrimes]
  · rintro ⟨hp, hq⟩
    exact exact_associated_primes_tensor_flat_fiber_subset
      (R := R) (S := A) (M := N) (N := M)
      (IsLocalRing.maximalIdeal R) hp (IsLocalRing.maximalIdeal A) hq

/-! ### Base change of stalks -/

/-- If `T ≃ N ⊗[A] P` and `P ≃ A ⊗[R] M`, then `T ≃ N ⊗[R] M`. -/
private noncomputable def tensorCancelBaseChangeEquiv
    {R A T N P M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module R M]
    (eT : T ≃ₗ[A] N ⊗[A] P) (eP : P ≃ₗ[A] A ⊗[R] M) :
    T ≃ₗ[A] N ⊗[R] M :=
  eT.trans ((TensorProduct.congr (LinearEquiv.refl A N) eP).trans
    (AlgebraTensorModule.cancelBaseChange R A A N M))

/-- If `C ≃ A ⧸ I` and `L ≃ C ⊗[A] M`, then `L ≃ M ⧸ IM`. -/
noncomputable def quotientBaseChangeStalkEquiv
    {A C M L : Type*} [CommRing A] [CommRing C] [Algebra A C]
    [AddCommGroup L] [Module C L] [Module A L] [IsScalarTower A C L]
    [AddCommGroup M] [Module A M] (I : Ideal A)
    (eAlg : (A ⧸ I) ≃ₐ[A] C) (eL : L ≃ₗ[C] C ⊗[A] M) :
    L ≃ₗ[A] M ⧸ (I • (⊤ : Submodule A M)) :=
  (eL.restrictScalars A).trans
    ((TensorProduct.comm A C M).trans
      ((TensorProduct.congr (LinearEquiv.refl A M) eAlg.symm.toLinearEquiv).trans
        (TensorProduct.tensorQuotEquivQuotSMul M I)))

/-! ### The two module structures on the stalk of a sheaf of modules -/

/-- The module structure on stalks used for the stalk of a tensor product is the usual one. -/
lemma stalkModule_eq_moduleStalk {X : Scheme.{u}} (F : X.Modules) (x : X) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace F.val x =
      Scheme.Modules.moduleStalk F x :=
  rfl

/-- A linear equivalence with a tensor product, for equal module structures. -/
noncomputable def transportLinearEquivTensor {R T M N : Type*} [CommRing R]
    [AddCommGroup T] [AddCommGroup M] [AddCommGroup N]
    {mT mT' : Module R T} {mM mM' : Module R M} {mN mN' : Module R N}
    (hT : mT = mT') (hM : mM = mM') (hN : mN = mN')
    (e : letI : Module R T := mT
         letI : Module R M := mM
         letI : Module R N := mN
         T ≃ₗ[R] M ⊗[R] N) :
    letI : Module R T := mT'
    letI : Module R M := mM'
    letI : Module R N := mN'
    T ≃ₗ[R] M ⊗[R] N := by
  subst hT
  subst hM
  subst hN
  exact e

/-- The stalk of the tensor product of two modules on a scheme is the tensor product of the stalks.
-/
@[ega "I 9.1.12" "special case"]
noncomputable def tensorSheafStalkEquiv {X : Scheme.{u}} (F G T : X.Modules)
    (hT : T = (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) (x : X)
      :
    TopCat.Presheaf.stalk (C := Ab.{u}) T.val.presheaf x ≃ₗ[X.presheaf.stalk x]
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x ⊗[X.presheaf.stalk x]
        TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf x) := by
  subst hT
  exact transportLinearEquivTensor
    (stalkModule_eq_moduleStalk
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G)) :
          X.Modules) x)
    (stalkModule_eq_moduleStalk F x) (stalkModule_eq_moduleStalk G x)
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X.toRingedSpace x F G)

/-! ### The criterion on stalks -/

/-- The stalk of the pullback of a module is the base change of the stalk. -/
private noncomputable def pullbackStalkEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    (x : X) :
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    TopCat.Presheaf.stalk (C := Ab.{u}) ((Scheme.Modules.pullback f).obj F).val.presheaf x
      ≃ₗ[X.presheaf.stalk x] (X.presheaf.stalk x) ⊗[Y.presheaf.stalk (f x)]
        TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (f x) :=
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  Classical.choose (RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom F x)

/-- The point `x` is associated to the restriction of `F` to its fiber if and only if the maximal
ideal of the stalk at `x` is associated to the quotient of the stalk of `F` by the maximal ideal of
`f x`. -/
private lemma mem_associatedPoints_fiber_iff {X S : Scheme.{u}}
    (f : X ⟶ S) (F : X.Modules) (x : X) :
    f.asFiber x ∈ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) ↔
      IsLocalRing.maximalIdeal (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x))) ∈
        strictlyAssociatedPrimes (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf
              (f.fiberι (f x) (f.asFiber x)) ⧸
            (Ideal.map (f.stalkMap (f.fiberι (f x) (f.asFiber x))).hom
                (IsLocalRing.maximalIdeal
                  (S.presheaf.stalk (f (f.fiberι (f x) (f.asFiber x))))) •
              (⊤ : Submodule (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
                (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf
                  (f.fiberι (f x) (f.asFiber x)))))) := by
  let : Algebra (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
    ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom.toAlgebra
  let : Module (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).val.presheaf (f.asFiber x)) :=
    Module.compHom _ ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
  let : IsScalarTower (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (TopCat.Presheaf.stalk (C := Ab.{u})
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).val.presheaf (f.asFiber x)) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  have hsurj : Function.Surjective
      (algebraMap (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
        ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) :=
    (f.fiberι (f x)).stalkMap_surjective (f.asFiber x)
  have hlocal : IsLocalHom
      (algebraMap (X.presheaf.stalk (f.fiberι (f x) (f.asFiber x)))
        ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) :=
    (f.fiberι (f x)).toLRSHom.prop (f.asFiber x)
  let eAlg := AlgEquiv.ofRingEquiv (f := Classical.choose (quotientStalk_bridge f x))
    (Classical.choose_spec (quotientStalk_bridge f x))
  exact (maximalIdeal_mem_assStacks_surjective_iff hsurj).trans (mem_assStacks_congr
    (quotientBaseChangeStalkEquiv _ eAlg (pullbackStalkEquiv (f.fiberι (f x)) F
      (f.asFiber x))))

/-- Let `F` be flat over `S`. If `f x` is associated to `G` and `x` to the restriction of `F` to its
fiber, then `x` is associated to `F ⊗ f^* G`. The converse holds if the stalk of `S` at `f x` is
Noetherian. -/
private lemma mem_associatedPoints_tensor_criterion {X S : Scheme.{u}}
    (f : X ⟶ S) (F : X.Modules) (G : S.Modules) (T : X.Modules)
    (hT : T = (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj
          (((Scheme.Modules.pullback f).obj G))))
    (hF : IsFlatOver f.toLRSHom.toShHom F) (x : X) :
    ((f x ∈ DCAG.Divisors.associatedPoints G ∧
        f.asFiber x ∈ DCAG.Divisors.associatedPoints
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) →
      x ∈ DCAG.Divisors.associatedPoints T) ∧
    (IsNoetherianRing (S.presheaf.stalk (f x)) →
      x ∈ DCAG.Divisors.associatedPoints T →
        f x ∈ DCAG.Divisors.associatedPoints G ∧
          f.asFiber x ∈ DCAG.Divisors.associatedPoints
            ((Scheme.Modules.pullback (f.fiberι (f x))).obj F)) := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (f.stalkMap x).hom.toAlgebra
  let : Module (S.presheaf.stalk (f x))
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    Module.compHom _ (f.stalkMap x).hom
  let : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  have hlocal : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    f.toLRSHom.prop x
  have hflat : Module.Flat (S.presheaf.stalk (f x))
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) := hF x
  -- The stalk of `F ⊗ f^* G` is the tensor product of the stalks of `F` and `G`.
  let eT := tensorCancelBaseChangeEquiv
    (tensorSheafStalkEquiv F ((Scheme.Modules.pullback f).obj G) T hT x)
    (pullbackStalkEquiv f G x)
  have hassoc := mem_assStacks_congr eT (p := IsLocalRing.maximalIdeal _)
  have hfib := mem_associatedPoints_fiber_iff f F x
  rw [Scheme.Hom.fiberι_asFiber f x] at hfib
  constructor
  · rintro ⟨hGx, hXx⟩
    exact hassoc.2 (exact_associated_primes_tensor_flat_fiber_subset
      _ hGx _ (hfib.1 hXx))
  · intro hnoeth hx
    have hsplit := (maximalIdeal_mem_assStacks_tensor_iff
      (R := S.presheaf.stalk (f x)) (A := X.presheaf.stalk x)
      (M := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
      (N := TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (f x))).1 (hassoc.1 hx)
    exact ⟨hsplit.1, hfib.2 hsplit.2⟩

/-! ### The main results -/

/-- Let `F` be flat over `S`. The associated points of `F ⊗ f^* G` contain the associated points of
the restriction of `F` to the fiber over each associated point of `G`. -/
@[stacks 05DB "the inclusion",
  ega "IV 3.3.1" "inclusion (3.3.1.1)",
  ega "IV 3.3.6" "⊇ only, one factor ="]
theorem relativeAssassin_subset_associatedPoints_tensor_pullback
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    (⋃ s ∈ DCAG.Divisors.associatedPoints G,
      f.fiberι s ''
        DCAG.Divisors.associatedPoints
          ((Scheme.Modules.pullback (f.fiberι s)).obj F)) ⊆
    DCAG.Divisors.associatedPoints
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toLocallyRingedSpace.toRingedSpace)).presheaf,
            ((X.toLocallyRingedSpace.toRingedSpace)).IsSheaf⟩).obj (F)).obj
              (((Scheme.Modules.pullback f).obj G)))) := by
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_image] at hx
  obtain ⟨s, hsG, y, hy, hxy⟩ := hx
  have hfs : f x = s := by
    have hm : f.fiberι s y ∈ f ⁻¹' ({s} : Set S) := (f.range_fiberι s).le ⟨y, rfl⟩
    have hm' : f (f.fiberι s y) = s := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hm
    simpa [hxy] using hm'
  subst s
  have hyx : y = f.asFiber x := by
    apply (f.fiberι (f x)).isEmbedding.injective
    calc
      (f.fiberι (f x)) y = x := hxy
      _ = (f.fiberι (f x)) (f.asFiber x) := (Scheme.Hom.fiberι_asFiber f x).symm
  subst y
  exact (mem_associatedPoints_tensor_criterion f F G _ rfl hF x).1 ⟨hsG, hy⟩

/-- Let `F` be flat over a locally Noetherian scheme `S`. The associated points of `F ⊗ f^* G` are
those of the restrictions of `F` to the fibers over the associated points of `G`. -/
@[stacks 05DB "equality for a locally Noetherian base",
  ega "IV 3.3.1" "equality (Noetherian)",
  ega "IV 3.3.6" "one factor = base"]
theorem associatedPoints_tensor_pullback_eq_relativeAssassin
    {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    (hF : IsFlatOver f.toLRSHom.toShHom F)
    [IsLocallyNoetherian S] :
    DCAG.Divisors.associatedPoints
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toLocallyRingedSpace.toRingedSpace)).presheaf,
            ((X.toLocallyRingedSpace.toRingedSpace)).IsSheaf⟩).obj (F)).obj
              (((Scheme.Modules.pullback f).obj G)))) =
      ⋃ s ∈ DCAG.Divisors.associatedPoints G,
        f.fiberι s ''
          DCAG.Divisors.associatedPoints
            ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (relativeAssassin_subset_associatedPoints_tensor_pullback f F G hF)
  obtain ⟨hG, hXx⟩ :=
    (mem_associatedPoints_tensor_criterion f F G _ rfl hF x).2 inferInstance hx
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨f x, hG, f.asFiber x, hXx, Scheme.Hom.fiberι_asFiber f x⟩

end AlgebraicGeometry
