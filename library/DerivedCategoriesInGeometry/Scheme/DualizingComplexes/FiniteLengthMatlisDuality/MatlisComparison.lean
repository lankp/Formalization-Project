/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/FiniteLengthMatlisDuality/MatlisComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

import Mathlib.RingTheory.AdicCompletion.RingHom
import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.DerivedHomHeart
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.Matlis
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.DerivedHomHeart
import Preliminaries.CommutativeAlgebra.AdicCompletion.LiftToComplete
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Duality on modules of finite length

Let `A` be a Noetherian local ring, `K` a normalized dualizing complex and `E` an injective hull of
the residue field.  On modules `N` of finite length, `RHom_A(N, K)` and `Hom_A(N, E)[0]` are
naturally isomorphic.  Both are `A`-linear contravariant self-equivalences of the category of
modules of finite length, and an `A`-linear self-equivalence of this category is isomorphic to the
identity functor.

## Main results

* `Dualizing.derivedHomFiniteLengthIsoMatlisDual`: the isomorphism of the two functors.

## Implementation notes

`D(A)` is the standard model, the one in which `Dualizing.IsNormalizedDualizingComplex` is defined.

## References

* [Stacks Project, Tag 0A7P](https://stacks.math.columbia.edu/tag/0A7P)
* [Stacks Project, Tag 0A7Q](https://stacks.math.columbia.edu/tag/0A7Q)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe u v u' v' w'

namespace Dualizing

/-! ### The Matlis dual of a module of finite length -/

/-- A module of finite length is a module of finite length over some `A / 𝔪^(n+1)`. -/
private lemma exists_isFiniteLength_quotient_maximalIdeal_pow
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (hM : IsFiniteLength A M) :
    ∃ n : ℕ, ∃ hT : Module.IsTorsionBySet A M
      ((IsLocalRing.maximalIdeal A ^ (n + 1) : Ideal A) : Set A),
      letI := hT.module
      IsFiniteLength (A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)) M := by
  obtain ⟨n, hn⟩ := hM.exists_maximalIdeal_pow_le_annihilator
  have hI : IsLocalRing.maximalIdeal A ^ (n + 1) ≤ Module.annihilator A M :=
    (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn
  let hT : Module.IsTorsionBySet A M
      ((IsLocalRing.maximalIdeal A ^ (n + 1) : Ideal A) : Set A) := by
    intro x a
    exact Module.mem_annihilator.mp (hI a.2) x
  refine ⟨n, hT, ?_⟩
  let := hT.module
  exact finiteLength_over_artinian_quotient A _ M hM hI
    (IsLocalRing.isArtinianRing_quotient_maximalIdeal_pow A n)

/-- `Hom_A(M, E) ≃ Hom_A(M, E[I])` for a module `M` killed by `I`. -/
private noncomputable def linearMapTorsionBySetEquiv
    (A : Type u) [CommRing A]
    (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hT : Module.IsTorsionBySet A M (I : Set A)) :
    (M →ₗ[A] E) ≃ₗ[A]
      (M →ₗ[A] Submodule.torsionBySet A E (I : Set A)) where
  toFun f := f.codRestrict _ (by
    intro x
    rw [Submodule.mem_torsionBySet_iff]
    intro a
    rw [← f.map_smul, hT (x := x) (a := a), map_zero])
  invFun g := (Submodule.torsionBySet A E (I : Set A)).subtype.comp g
  left_inv f := by
    ext x
    rfl
  right_inv g := by
    ext x
    rfl
  map_add' f g := by
    ext x
    rfl
  map_smul' a f := by
    ext x
    rfl

/-- An element that kills `M` kills `Hom_A(M, E)`. -/
private lemma annihilator_le_linearMap_annihilator
    (A : Type u) [CommRing A]
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E] :
    Module.annihilator A M ≤ Module.annihilator A (M →ₗ[A] E) := by
  intro a ha
  rw [Module.mem_annihilator] at ha ⊢
  intro f
  ext x
  change a • f x = 0
  rw [← f.map_smul, ha x, map_zero]

/-- `Hom_A(M, E)` has finite length if `M` and `E[𝔪^(n+1)]` have and `𝔪^(n+1)` kills `M`. -/
private lemma finiteLength_hom_of_finiteLength_torsion
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E] (hM : IsFiniteLength A M)
    (n : ℕ)
    (hT : Module.IsTorsionBySet A M
      ((IsLocalRing.maximalIdeal A ^ (n + 1) : Ideal A) : Set A))
    (hE : IsFiniteLength A
      (Submodule.torsionBySet A E
        ((IsLocalRing.maximalIdeal A ^ (n + 1) : Ideal A) : Set A))) :
    IsFiniteLength A (M →ₗ[A] E) := by
  let T := Submodule.torsionBySet A E
    ((IsLocalRing.maximalIdeal A ^ (n + 1) : Ideal A) : Set A)
  let : IsNoetherian A M :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  let : Module.Finite A M := inferInstance
  let : IsNoetherian A T :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hE).1
  let : IsNoetherian A (M →ₗ[A] T) := inferInstance
  let e := linearMapTorsionBySetEquiv A _ M E hT
  let : IsNoetherian A (M →ₗ[A] E) :=
    isNoetherian_of_linearEquiv e.symm
  let : Module.Finite A (M →ₗ[A] E) := inferInstance
  refine isFiniteLength_of_support_subset (Set.Subset.trans (fun p hp ↦ ?_)
    (support_subset_closedPoint_of_isFiniteLength hM))
  exact (Module.mem_support_iff_of_finite (R := A) (M := M)).mpr
    ((annihilator_le_linearMap_annihilator A M E).trans
      ((Module.mem_support_iff_of_finite (R := A) (M := M →ₗ[A] E)).mp hp))

/-- `E[𝔪^(n+1)]` is an injective hull of the residue field of `A / 𝔪^(n+1)`. -/
private lemma exists_isInjectiveHull_maximalIdealPowTorsion
    (A : Type u) [CommRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) (n : ℕ) :
    let B := A ⧸ IsLocalRing.maximalIdeal A ^ (n + 1)
    letI : IsLocalRing B := IsLocalRing.isLocalRing_quotient_maximalIdeal_pow A n
    let T := maximalIdealPowTorsion A E n
    ∃ (j : residueFieldModule.{u, v} B ⟶ ModuleCat.of B T),
      ∃ hj : Mono j, letI := hj; Module.IsInjectiveHull j := by
  let I : Ideal A := IsLocalRing.maximalIdeal A ^ (n + 1)
  let B := A ⧸ I
  let : IsLocalRing B := IsLocalRing.isLocalRing_quotient_maximalIdeal_pow A n
  let K : ModuleCat.{max v u} A :=
    (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A))
  let e : IsLocalRing.ResidueField A ≃ₗ[A] K :=
    (ULift.moduleEquiv : K ≃ₗ[A] IsLocalRing.ResidueField A).symm
  let hT := isTorsionBySet_maximalIdeal_pow_of_equiv A K e n
  let := hT.module
  have : IsSimpleModule A (IsLocalRing.ResidueField A) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal A))
  have : IsSimpleModule A K :=
    IsSimpleModule.congr (ULift.moduleEquiv : K ≃ₗ[A] IsLocalRing.ResidueField A)
  have : IsSimpleModule B K :=
    isSimpleModule_quotient_of_torsion A I K hT
  obtain ⟨eB⟩ := IsLocalRing.nonempty_linearEquiv_residueField B K
  let q : residueFieldModule.{u, v} B ≃ₗ[B] K :=
    (ULift.moduleEquiv :
      residueFieldModule.{u, v} B ≃ₗ[B]
        IsLocalRing.ResidueField B).trans eB.symm
  let j := residueFieldToMaximalIdealPowTorsion A e i n
  let : Mono (ModuleCat.ofHom j) :=
    (ModuleCat.mono_iff_injective _).2
      (residueFieldToMaximalIdealPowTorsion_injective A e i
        ((ModuleCat.mono_iff_injective i).1 (by infer_instance)) n)
  have hj : Module.IsInjectiveHull (ModuleCat.ofHom j) :=
    isInjectiveHull_maximalIdealPowTorsion A K E e i hi n
  refine ⟨q.toModuleIso.hom ≫ ModuleCat.ofHom j, inferInstance, ?_⟩
  exact Module.IsInjectiveHull.iso_comp q.toModuleIso (ModuleCat.ofHom j) hj

/-- An injective hull of the residue field of an Artinian local ring is finite. -/
private lemma finite_of_isInjectiveHull_residueFieldModule
    (B : Type u) [CommRing B] [IsArtinianRing B] [IsLocalRing B] (E : ModuleCat.{max v u} B)
    (j : residueFieldModule.{u, v} B ⟶ E) [Mono j] (hj : Module.IsInjectiveHull j) :
    Module.Finite B E := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    IsAdicComplete.of_isNilpotent _
      ((isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance)
  let X : ArtinianModules.{u, v} B :=
    ⟨(ModuleCat.uliftFunctor.{v} B).obj (ModuleCat.of B B),
      isArtinian_of_linearEquiv (ULift.moduleEquiv : ULift.{v} B ≃ₗ[B] B).symm⟩
  have : IsNoetherian B (((matlisDuality B E j hj).functor ⋙ ObjectProperty.ι
      (fun M : ModuleCat.{max v u} B ↦ IsNoetherian B M)).obj (.op X)) :=
    ((matlisDuality B E j hj).functor.obj (.op X)).property
  have : IsNoetherian B (X.obj ⟶ E) :=
    isNoetherian_of_linearEquiv ((matlisDualityFunctorIso B E j hj).app (.op X)).toLinearEquiv
  let e : (X.obj ⟶ E) ≃ₗ[B] E :=
    ModuleCat.homLinearEquiv.trans
      ((LinearEquiv.arrowCongr
        (ULift.moduleEquiv : ULift.{v} B ≃ₗ[B] B)
        (LinearEquiv.refl B E)).trans (LinearMap.ringLmapEquivSelf B B E))
  have : IsNoetherian B E := isNoetherian_of_linearEquiv e
  infer_instance

/-- `E[𝔪^(n+1)]` has finite length. -/
private lemma isFiniteLength_maximalIdealPowTorsion
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) (n : ℕ) :
    IsFiniteLength A (maximalIdealPowTorsion A E n) := by
  let I : Ideal A := IsLocalRing.maximalIdeal A ^ (n + 1)
  let B := A ⧸ I
  let T := maximalIdealPowTorsion A E n
  let : IsLocalRing B := IsLocalRing.isLocalRing_quotient_maximalIdeal_pow A n
  let : IsArtinianRing B := IsLocalRing.isArtinianRing_quotient_maximalIdeal_pow A n
  obtain ⟨j, hj, hHull⟩ := exists_isInjectiveHull_maximalIdealPowTorsion A E i hi n
  have : Module.Finite B T :=
    finite_of_isInjectiveHull_residueFieldModule B (ModuleCat.of B T) j hHull
  have : Module.Finite A T := Module.Finite.trans B T
  have : IsArtinian A T :=
    isArtinian_of_surjective_algebraMap
      (Ideal.Quotient.mk_surjective (I := I))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, inferInstance⟩

/-- `Hom_A(M, E)` has finite length for `M` of finite length. -/
private lemma finiteLength_matlisDual
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) (hM : IsFiniteLength A M) :
    IsFiniteLength A (M →ₗ[A] E) := by
  obtain ⟨n, hT, _⟩ := exists_isFiniteLength_quotient_maximalIdeal_pow A M hM
  exact finiteLength_hom_of_finiteLength_torsion A M E hM n hT
    (isFiniteLength_maximalIdealPowTorsion A E i hi n)

/-! ### Biduality -/

/-- `Hom_A(M, N) ≃ Hom_{A / I}(M, N)` for modules killed by `I`. -/
private def quotientLinearMapEquiv
    (A : Type u) [CommRing A] (I : Ideal A)
    (M N : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (hM : Module.IsTorsionBySet A M (I : Set A))
    (hN : Module.IsTorsionBySet A N (I : Set A)) :
    letI := hM.module
    letI := hN.module
    (M →ₗ[A] N) ≃ₗ[A] (M →ₗ[A ⧸ I] N) := by
  letI := hM.module
  letI := hN.module
  exact
    { toFun := fun f ↦
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun q x ↦ Quotient.inductionOn' q fun r ↦ f.map_smul r x }
      invFun := fun g ↦ g.restrictScalars A
      left_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- `Hom_A(M, E) ≃ Hom_{A / I}(M, E[I])` over `A`, for a module `M` killed by `I`. -/
private def matlisDualQuotientLinearEquiv
    (A : Type u) [CommRing A] (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hM : Module.IsTorsionBySet A M (I : Set A)) :
    letI := hM.module
    (M →ₗ[A] E) ≃ₗ[A]
      (M →ₗ[A ⧸ I] Submodule.torsionBySet A E (I : Set A)) := by
  let hT := Submodule.torsionBySet_isTorsionBySet (R := A) (M := E) (I : Set A)
  exact (linearMapTorsionBySetEquiv A I M E hM).trans
    (quotientLinearMapEquiv A I M _ hM hT)

/-- `Hom_A(M, E)` is killed by `I` if `M` is. -/
private lemma matlisDual_isTorsionBySet
    (A : Type u) [CommRing A] (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hM : Module.IsTorsionBySet A M (I : Set A)) :
    Module.IsTorsionBySet A (M →ₗ[A] E) (I : Set A) := by
  intro f a
  have hI : I ≤ Module.annihilator A M := fun r hr ↦
    Module.mem_annihilator.mpr fun x ↦ hM (x := x) (a := ⟨r, hr⟩)
  exact Module.mem_annihilator.mp
    ((hI.trans (annihilator_le_linearMap_annihilator A M E)) a.2) f

/-- `Hom_A(M, E) ≃ Hom_{A / I}(M, E[I])` over `A / I`, for a module `M` killed by `I`. -/
private def matlisDualQuotientLinearEquivOverQuotient
    (A : Type u) [CommRing A] (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hM : Module.IsTorsionBySet A M (I : Set A)) :
    letI := hM.module
    let hD := matlisDual_isTorsionBySet A I M E hM
    letI := hD.module
    (M →ₗ[A] E) ≃ₗ[A ⧸ I]
      (M →ₗ[A ⧸ I] Submodule.torsionBySet A E (I : Set A)) := by
  letI := hM.module
  let hD := matlisDual_isTorsionBySet A I M E hM
  letI := hD.module
  let e := matlisDualQuotientLinearEquiv A I M E hM
  exact {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun q f ↦ Quotient.inductionOn' q fun r ↦ e.map_smul r f }

/-- The double duals of a module `M` killed by `I`, with respect to `E` over `A` and to `E[I]` over
`A / I`, are isomorphic. -/
private def matlisBidualQuotientLinearEquiv
    (A : Type u) [CommRing A] (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hM : Module.IsTorsionBySet A M (I : Set A)) :
    letI := hM.module
    ((M →ₗ[A] E) →ₗ[A] E) ≃ₗ[A]
      ((M →ₗ[A ⧸ I] Submodule.torsionBySet A E (I : Set A)) →ₗ[A ⧸ I]
        Submodule.torsionBySet A E (I : Set A)) := by
  letI := hM.module
  let hD := matlisDual_isTorsionBySet A I M E hM
  letI := hD.module
  let e₁ := matlisDualQuotientLinearEquivOverQuotient A I M E hM
  let e₂ := matlisDualQuotientLinearEquiv A I (M →ₗ[A] E) E hD
  exact e₂.trans
    ((LinearEquiv.arrowCongr e₁
      (LinearEquiv.refl (A ⧸ I) (Submodule.torsionBySet A E (I : Set A)))).restrictScalars A)

/-- `matlisBidualQuotientLinearEquiv` is compatible with the evaluation maps. -/
private lemma matlisBidualQuotientLinearEquiv_evaluation
    (A : Type u) [CommRing A] (I : Ideal A)
    (M E : Type (max v u)) [AddCommGroup M] [Module A M]
    [AddCommGroup E] [Module A E]
    (hM : Module.IsTorsionBySet A M (I : Set A)) (m : M) :
    letI := hM.module
    (matlisBidualQuotientLinearEquiv A I M E hM)
      ((LinearMap.applyₗ : M →ₗ[A] ((M →ₗ[A] E) →ₗ[A] E)) m) =
        (LinearMap.applyₗ : M →ₗ[A ⧸ I]
          ((M →ₗ[A ⧸ I] Submodule.torsionBySet A E (I : Set A)) →ₗ[A ⧸ I]
            Submodule.torsionBySet A E (I : Set A))) m := by
  let := hM.module
  ext f
  rfl

/-- The canonical map from a module of finite length to its double Matlis dual is an isomorphism. -/
private lemma isIso_matlisEvaluation_of_isFiniteLength
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type (max v u)) [AddCommGroup M] [Module A M]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) (hM : IsFiniteLength A M) :
    IsIso ((matlisEvaluation A E).app (ModuleCat.of A M)) := by
  obtain ⟨n, hT, hB⟩ := exists_isFiniteLength_quotient_maximalIdeal_pow A M hM
  let I : Ideal A := IsLocalRing.maximalIdeal A ^ (n + 1)
  let B := A ⧸ I
  let := hT.module
  let : IsLocalRing B := IsLocalRing.isLocalRing_quotient_maximalIdeal_pow A n
  let : IsArtinianRing B := IsLocalRing.isArtinianRing_quotient_maximalIdeal_pow A n
  let : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    IsAdicComplete.of_isNilpotent _
      ((isArtinianRing_iff_isNilpotent_maximalIdeal B).mp inferInstance)
  let : IsArtinian B M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hB).2
  obtain ⟨j, hj, hHull⟩ := exists_isInjectiveHull_maximalIdealPowTorsion A E i hi n
  let E' : ModuleCat.{max v u} B := ModuleCat.of B (maximalIdealPowTorsion A E n)
  have hb := (isIso_matlisEvaluation_app_iff B E' (ModuleCat.of B M)).mp
    (isIso_matlisEvaluation_of_isArtinian B E' (ModuleCat.of B M) j hHull)
  exact (isIso_matlisEvaluation_app_iff A E (ModuleCat.of A M)).mpr
    (((matlisBidualQuotientLinearEquiv A I M E hT).bijective.iff_of_comp_eq
      (matlisBidualQuotientLinearEquiv_evaluation A I M E hT)).mpr hb)

/-! ### Matlis duality on modules of finite length -/

/-- The functor `N ↦ Hom_A(N, E)` on modules of finite length. -/
private noncomputable def matlisDualFiniteLengthHeartFunctor
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (FiniteLengthModules.{u, v} A)ᵒᵖ ⥤ FiniteLengthModules.{u, v} A := by
  let F := (ObjectProperty.ι
      (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)).op ⋙
    (linearYoneda A (ModuleCat.{max v u} A)).obj E
  exact {
    obj := fun N ↦ ⟨F.obj N, by
      change IsFiniteLength A (N.unop.obj ⟶ E)
      exact (ModuleCat.homLinearEquiv
        (M := N.unop.obj) (N := E) (S := A)).symm.isFiniteLength
          (finiteLength_matlisDual A N.unop.obj E i hi N.unop.property)⟩
    map := fun f ↦ ⟨F.map f⟩
    map_id := by
      intro N
      ext
      simp
    map_comp := by
      intro X Y Z f g
      ext
      simp [Functor.map_comp] }

/-- A module of finite length is naturally isomorphic to its double Matlis dual. -/
private noncomputable def matlisFiniteLengthEvaluationIso
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    𝟭 (FiniteLengthModules.{u, v} A) ≅
      opOp (FiniteLengthModules.{u, v} A) ⋙
        (matlisDualFiniteLengthHeartFunctor A E i hi).op ⋙
        matlisDualFiniteLengthHeartFunctor A E i hi := by
  refine NatIso.ofComponents (fun M ↦ ?_) ?_
  · letI : IsIso ((matlisEvaluation A E).app M.obj) :=
      isIso_matlisEvaluation_of_isFiniteLength A M.obj E i hi M.property
    let e : M.obj ≅ (matlisBidual A E).obj M.obj :=
      asIso ((matlisEvaluation A E).app M.obj)
    apply ObjectProperty.isoMk
      (P := fun N : ModuleCat.{max v u} A ↦ IsFiniteLength A N)
    exact e
  · intro X Y f
    apply ObjectProperty.hom_ext
    exact (matlisEvaluation A E).naturality f.hom

/-- A module of finite length is naturally isomorphic to its double Matlis dual, in the opposite
category. -/
private noncomputable def matlisFiniteLengthOpEvaluationIso
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    let C := FiniteLengthModules.{u, v} A
    let H := matlisDualFiniteLengthHeartFunctor A E i hi
    𝟭 Cᵒᵖ ≅ H ⋙ opOp C ⋙ H.op := by
  let C := FiniteLengthModules.{u, v} A
  let H := matlisDualFiniteLengthHeartFunctor A E i hi
  let η := matlisFiniteLengthEvaluationIso A E i hi
  refine NatIso.ofComponents (fun X ↦ ?_) ?_
  · exact (η.app X.unop).op.symm
  · intro X Y f
    apply Quiver.Hom.unop_inj
    convert (η.inv.naturality f.unop).symm using 1
    all_goals simp

/-- `N ↦ Hom_A(N, E)` is a contravariant self-equivalence of the category of modules of finite
length.  See also [SGA 2, IV 5.1]. -/
private lemma matlisDualFiniteLengthHeartFunctor_isEquivalence
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (matlisDualFiniteLengthHeartFunctor A E i hi).IsEquivalence := by
  exact Functor.IsEquivalence.mk'
    (opOp (FiniteLengthModules.{u, v} A) ⋙ (matlisDualFiniteLengthHeartFunctor A E i hi).op)
    (matlisFiniteLengthOpEvaluationIso A E i hi) (matlisFiniteLengthEvaluationIso A E i hi).symm

/-! ### Linearity -/

/-- `N ↦ Hom_A(N, E)` is `A`-linear. -/
private lemma matlisDualFiniteLengthHeartFunctor_linear
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    (matlisDualFiniteLengthHeartFunctor A E i hi).Linear A := by
  constructor
  intro X Y f r
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext g
  change (Linear.leftComp A E (r • f.unop.hom)) g =
    r • (Linear.leftComp A E f.unop.hom) g
  simp [Linear.leftComp, CategoryTheory.Linear.smul_comp]

/-- `N ↦ H^0(RHom_A(N, K))` is `A`-linear. -/
private lemma derivedHomFiniteLengthHeartFunctor_linear
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K) :
    (derivedHomFiniteLengthHeartFunctor A K hK).Linear A := by
  apply (Functor.linear_iff A _).2
  intro X r
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext y
  let M := X.unop.obj
  let e := extIntoOmegaAtLinearEquiv A K 0 M
  obtain ⟨x, rfl⟩ := e.surjective y
  have hn := extIntoOmegaAtLinearEquiv_naturality A K 0
    (r • (𝟙 M)) x
  change e ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
      (r • (𝟙 M)) ≫ x) =
    ((derivedHomFiniteLengthHeartFunctor A K hK).map
      (r • (𝟙 X))) (e x) at hn
  rw [Functor.map_smul,
    (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map_id M] at hn
  simp only [CategoryTheory.Linear.smul_comp, Category.id_comp, map_smul] at hn
  change ((derivedHomFiniteLengthHeartFunctor A K hK).map
      (r • (𝟙 X))).hom (e x) = r • e x
  exact hn.symm

/-! ### Linear self-equivalences in a larger universe -/

/-- For an isomorphism `e : R ≃ S` of rings, a module has finite length over `R` if and only if it
has over `S`. -/
private lemma isFiniteLength_restrictScalars_ringEquiv_iff
    {R : Type u} {S : Type u'} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat.{v'} S) :
    IsFiniteLength R ((ModuleCat.restrictScalars e.toRingHom).obj M) ↔
      IsFiniteLength S M := by
  let : Algebra R S := e.toRingHom.toAlgebra
  let : Module R M := Module.compHom M e.toRingHom
  let : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  let q := Submodule.orderIsoOfAlgebraMapSurjective
    (R := R) (S := S) (M := M) e.surjective
  rw [isFiniteLength_iff_isNoetherian_isArtinian,
    isFiniteLength_iff_isNoetherian_isArtinian]
  constructor
  · intro h
    exact ⟨isNoetherian_mk (q.dual.toOrderEmbedding.wellFounded h.1.wf),
      q.toOrderEmbedding.wellFounded h.2⟩
  · intro h
    exact ⟨isNoetherian_mk (q.symm.dual.toOrderEmbedding.wellFounded h.1.wf),
      q.symm.toOrderEmbedding.wellFounded h.2⟩

/-- Isomorphic rings have equivalent categories of modules of finite length. -/
private noncomputable def finiteLengthRingEquiv
    {R : Type u} {S : Type u'} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{v'} S ↦ IsFiniteLength S M) ≌
      ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{v'} R ↦ IsFiniteLength R M) := by
  let F := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u', v'} e
  let P : ObjectProperty (ModuleCat.{v'} S) := fun M ↦ IsFiniteLength S M
  let Q : ObjectProperty (ModuleCat.{v'} R) := fun M ↦ IsFiniteLength R M
  letI : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h ↦ e.toLinearEquiv.isFiniteLength h⟩
  have h : Q.inverseImage F.functor = P := by
    ext M
    exact isFiniteLength_restrictScalars_ringEquiv_iff e M
  exact F.congrFullSubcategory h

/-- `finiteLengthRingEquiv` is semilinear. -/
private lemma finiteLengthRingEquiv_functor_map_smul
    {R : Type u} {S : Type u'} [CommRing R] [CommRing S]
    (e : R ≃+* S)
    {X Y : ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{v'} S ↦ IsFiniteLength S M)}
    (f : X ⟶ Y) (r : R) :
    (finiteLengthRingEquiv.{u, u', v'} e).functor.map ((e r) • f) =
      r • (finiteLengthRingEquiv.{u, u', v'} e).functor.map f := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The inverse of `finiteLengthRingEquiv` is semilinear. -/
private lemma finiteLengthRingEquiv_inverse_map_smul
    {R : Type u} {S : Type u'} [CommRing R] [CommRing S]
    (e : R ≃+* S)
    {X Y : ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{v'} R ↦ IsFiniteLength R M)}
    (f : X ⟶ Y) (r : R) :
    (finiteLengthRingEquiv.{u, u', v'} e).inverse.map (r • f) =
      (e r) • (finiteLengthRingEquiv.{u, u', v'} e).inverse.map f := by
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  ext x
  change (r • f.hom.hom) x = (e.symm (e r) • f.hom.hom) x
  simp

/-- An endofunctor whose conjugate by an equivalence is isomorphic to the identity functor is
isomorphic to the identity functor. -/
private noncomputable def isoIdOfConjugate
    {C : Type u'} {D : Type w'}
    [Category.{v'} C] [Category.{v} D]
    (e : C ≌ D) (F : C ⥤ C)
    (η : (e.inverse ⋙ F ⋙ e.functor) ≅ 𝟭 D) :
    F ≅ 𝟭 C := by
  let α (X : C) : F.obj X ≅ X :=
    e.functor.preimageIso
      (e.functor.mapIso (F.mapIso (e.unitIso.app X)) ≪≫
        η.app (e.functor.obj X))
  refine NatIso.ofComponents α ?_
  intro X Y f
  apply e.functor.map_injective
  simp only [Functor.map_comp]
  dsimp [α]
  simp only [Functor.preimageIso_hom, Functor.map_preimage]
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  have hunit := congrArg (fun h ↦ e.functor.map (F.map h))
    (e.unitIso.hom.naturality f)
  have hη := η.hom.naturality (e.functor.map f)
  simp only [Functor.comp_map, Functor.id_map] at hunit hη
  calc
    e.functor.map (F.map f) ≫ e.functor.map (F.map (e.unitIso.hom.app Y)) ≫
        η.hom.app (e.functor.obj Y) =
      e.functor.map (F.map (e.unitIso.hom.app X)) ≫
        e.functor.map (F.map (e.inverse.map (e.functor.map f))) ≫
          η.hom.app (e.functor.obj Y) := by
            simpa only [Functor.map_comp, Category.assoc, Iso.app_hom] using
              congrArg (fun h ↦ h ≫ η.hom.app (e.functor.obj Y)) hunit
    _ = _ := by
      simpa only [Functor.map_comp, Category.assoc, Iso.app_hom] using
        congrArg (fun h ↦ e.functor.map (F.map (e.unitIso.hom.app X)) ≫ h) hη

/-- A linear self-equivalence of the category of modules of finite length, in any universe above
that of `A`, is isomorphic to the identity functor.  See also [Stacks, Tag 0A7P]. -/
private lemma nonempty_iso_id_of_linear_finiteLengthModules
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (F : FiniteLengthModules.{u, v} A ≌ FiniteLengthModules.{u, v} A)
    [F.functor.Linear A] : Nonempty (F.functor ≅ 𝟭 _) := by
  let B := ULift.{v} A
  let e : B ≃+* A := ULift.ringEquiv
  let : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e.symm
  let : IsLocalRing B := e.symm.isLocalRing
  let T := finiteLengthRingEquiv.{max u v, u, max u v} e
  let G := (T.symm.trans F).trans T
  have : G.functor.Linear B := by
    constructor
    intro X Y f r
    change T.functor.map (F.functor.map (T.inverse.map (r • f))) =
      r • T.functor.map (F.functor.map (T.inverse.map f))
    rw [finiteLengthRingEquiv_inverse_map_smul e f r,
      F.functor.map_smul, finiteLengthRingEquiv_functor_map_smul e]
  obtain ⟨η⟩ := FiniteLengthModules.nonempty_iso_id_of_linear B G
  exact ⟨isoIdOfConjugate T F.functor η⟩

/-! ### The comparison -/

/-- `H^0(RHom_A(N, K))` and `Hom_A(N, E)` are naturally isomorphic on modules of finite length. -/
private lemma nonempty_derivedHomFiniteLengthHeartFunctor_iso
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    Nonempty (derivedHomFiniteLengthHeartFunctor A K hK ≅
      matlisDualFiniteLengthHeartFunctor A E i hi) := by
  let C := FiniteLengthModules.{u, v} A
  let D := derivedHomFiniteLengthHeartFunctor A K hK
  let H := matlisDualFiniteLengthHeartFunctor A E i hi
  let J := opOp C ⋙ H.op
  have : D.IsEquivalence := derivedHomFiniteLengthHeartFunctor_isEquivalence A K hK
  have : H.IsEquivalence := matlisDualFiniteLengthHeartFunctor_isEquivalence A E i hi
  have : J.IsEquivalence := inferInstance
  have : (J ⋙ D).IsEquivalence := inferInstance
  let F := (J ⋙ D).asEquivalence
  have : D.Linear A := derivedHomFiniteLengthHeartFunctor_linear A K hK
  have : H.Linear A := matlisDualFiniteLengthHeartFunctor_linear A E i hi
  have : J.Linear A := by
    constructor
    intro X Y f r
    apply Quiver.Hom.unop_inj
    change H.map (r • f.op) = r • H.map f.op
    exact H.map_smul r f.op
  have : F.functor.Linear A := by
    change (J ⋙ D).Linear A
    infer_instance
  obtain ⟨α⟩ := nonempty_iso_id_of_linear_finiteLengthModules A F
  let μ := matlisFiniteLengthOpEvaluationIso A E i hi
  exact ⟨(Functor.leftUnitor D).symm ≪≫
    Functor.isoWhiskerRight μ D ≪≫
    Functor.associator H J D ≪≫
    Functor.isoWhiskerLeft H α ≪≫
    Functor.rightUnitor H⟩

/-- **[Stacks, Tag 0A7Q].**  Let `A` be a Noetherian local ring, `K` a normalized dualizing complex
and `E` an injective hull of the residue field.  On modules `N` of finite length, `RHom_A(N, K)` and
`Hom_A(N, E)[0]` are naturally isomorphic. -/
@[stacks 0A7Q]
public theorem derivedHomFiniteLengthIsoMatlisDual
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex K)
    (E : ModuleCat.{max v u} A)
    (i : (ModuleCat.uliftFunctor.{v} A).obj
      (ModuleCat.of A (IsLocalRing.ResidueField A)) ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    Nonempty
      (derivedHomFiniteLengthFunctor A K ≅ matlisDualFiniteLengthFunctor A E) := by
  obtain ⟨β⟩ := nonempty_derivedHomFiniteLengthHeartFunctor_iso A K hK E i hi
  let J := ObjectProperty.ι
    (P := fun M : ModuleCat.{max v u} A ↦ IsFiniteLength A M)
  let S := DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0
  exact ⟨derivedHomFiniteLengthIsoSingleHomology A K hK ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight β J) S⟩

end Dualizing

end
