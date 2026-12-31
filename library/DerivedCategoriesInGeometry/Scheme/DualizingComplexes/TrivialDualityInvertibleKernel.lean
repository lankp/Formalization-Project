/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityInvertibleKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctoriality

/-!
# Trivial duality for a surjection with invertible kernel

Let `R ⟶ A` be a surjective homomorphism of commutative rings whose kernel `I` is an invertible
`R`-module, and let `N` be the dual of the invertible `A`-module `A ⊗ I`. Then `RHom_R(A, R)` is `N`
in degree one.

## Main definitions

* `DCAG.TrivialDuality.unitObject`: the ring `R` in degree zero in `D(R)`.
* `Dualizing.InvertibleKernel.conormal`, `Dualizing.InvertibleKernel.conormalInverse`: the modules
  `A ⊗ I` and `N`.
* `Dualizing.InvertibleKernel.extOneEquivConormalInverse`: the module `Ext¹_R(A, R)` is `N`.
* `Dualizing.InvertibleKernel.derivedHomUnitObjectIsoSingle`: the isomorphism of `RHom_R(A, R)` with
  `N` in degree one.
* `Dualizing.InvertibleKernel.derivedTensorIsoOfDerivedIso`: the functor `K ↦ K ⊗ L` depends only on
  the class of `L` in the derived category.

## Main results

* `Dualizing.InvertibleKernel.surjective_and_invertible_ker_quotient`: the assumptions hold for the
  quotient by a nonzerodivisor.

## References

* [Stacks Project, Tag 0BZH](https://stacks.math.columbia.edu/tag/0BZH)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [Stacks Project, Tag 0A71](https://stacks.math.columbia.edu/tag/0A71)
* [Stacks Project, Tag 0BYK](https://stacks.math.columbia.edu/tag/0BYK)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u v

section

attribute [local instance] HasDerivedCategory.standard

/-- The ring `R` in degree zero, in the universe of the modules, as an object of `D(R)`. -/
noncomputable def DCAG.TrivialDuality.unitObject (R : Type u) [CommRing R] :
    DerivedCategory (ModuleCat.{max v u} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
    (ModuleCat.of R (ULift.{max v u} R))

end

namespace Dualizing.InvertibleKernel

noncomputable section Algebraic

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The kernel of `R ⟶ A` in the universe of the modules. It is reducible so that the instances of
the underlying type apply. -/
abbrev kernelModule : Type (max v u) := ULift.{v} (RingHom.ker (algebraMap R A))

/-- The `A`-module `A ⊗ I` for the kernel `I` of `R ⟶ A`. It is reducible so that the instances of
the underlying type apply. -/
abbrev conormal : Type (max v u) := A ⊗[R] kernelModule.{u, v} R A

/-- The dual of the `A`-module `A ⊗ I`, its inverse if `I` is invertible. It is reducible so that
the instances of the underlying type apply. -/
abbrev conormalInverse : Type (max v u) := Module.Dual A (conormal.{u, v} R A)

variable {R A}

/-- If the kernel is invertible, then so is its copy in the universe of the modules. -/
theorem kernelModule_invertible (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    Module.Invertible R (kernelModule.{u, v} R A) :=
  Module.Invertible.congr
    (ULift.moduleEquiv (R := R) (M := (RingHom.ker (algebraMap R A) : Type u))).symm

/-! ### The cokernel of `R ⟶ Hom(I, R)` -/

/-- The inclusion `I ⟶ R` as a linear form on `I`. -/
def kernelInclusion : Module.Dual R (kernelModule.{u, v} R A) :=
  (RingHom.ker (algebraMap R A)).subtype ∘ₗ
    (ULift.moduleEquiv (R := R)
      (M := (RingHom.ker (algebraMap R A) : Type u))).toLinearMap

/-- The value of `kernelInclusion` on an element of the kernel is this element. -/
@[simp]
theorem kernelInclusion_apply (x : kernelModule.{u, v} R A) :
    kernelInclusion.{u, v} (A := A) x = (x.down : R) := rfl

/-- The map `R ⟶ Hom(I, R)` that sends `r` to multiplication by `r`. -/
def kernelDualRestriction : R →ₗ[R] Module.Dual R (kernelModule.{u, v} R A) :=
  LinearMap.toSpanSingleton R _ (kernelInclusion.{u, v} (A := A))

/-- The linear form `kernelDualRestriction r` sends `x` to `r * x`. -/
@[simp]
theorem kernelDualRestriction_apply (r : R) (x : kernelModule.{u, v} R A) :
    kernelDualRestriction.{u, v} (R := R) (A := A) r x = r * (x.down : R) := rfl

/-- An element of `R` that annihilates an invertible ideal is zero. -/
theorem eq_zero_of_mul_kernel_eq_zero
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) (r : R)
    (hr : ∀ x : RingHom.ker (algebraMap R A), r * (x : R) = 0) : r = 0 := by
  let e := Module.Invertible.linearEquiv R (RingHom.ker (algebraMap R A))
  have hzero : r • e.symm 1 = 0 := by
    induction e.symm 1 using TensorProduct.inductionOn with
    | tmul φ x =>
        have hx : r • x = 0 := Subtype.ext (by simpa using hr x)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hx]
        simp
    | add x y hx hy => simp [hx, hy]
  calc r = e (r • e.symm 1) := by simp
    _ = 0 := by rw [hzero, map_zero]

/-- The base change map `Hom_R(I, R) ⟶ Hom_A(A ⊗ I, A)`. -/
def conormalDualBaseChange :
    Module.Dual R (kernelModule.{u, v} R A) →ₗ[R] conormalInverse.{u, v} R A :=
  Module.Dual.baseChange A

/-- The base change of `φ` sends `a ⊗ x` to `a * φ x`. -/
@[simp]
theorem conormalDualBaseChange_apply_tmul (φ : Module.Dual R (kernelModule.{u, v} R A)) (a : A)
    (x : kernelModule.{u, v} R A) :
    conormalDualBaseChange.{u, v} φ (a ⊗ₜ[R] x) = a * algebraMap R A (φ x) := by
  simp [conormalDualBaseChange, Algebra.smul_def, mul_comm]

/-- The base change map `Hom_R(I, R) ⟶ Hom_A(A ⊗ I, A)` is surjective. -/
theorem conormalDualBaseChange_surjective (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    Function.Surjective (conormalDualBaseChange.{u, v} (R := R) (A := A)) := by
  let := kernelModule_invertible.{u, v} hI
  intro ψ
  have hf' : Function.Surjective (Algebra.linearMap R A) := hf
  obtain ⟨q, hq⟩ := Module.projective_lifting_property (Algebra.linearMap R A)
    ((ψ.restrictScalars R).comp (TensorProduct.mk R A (kernelModule.{u, v} R A) 1)) hf'
  refine ⟨q, TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_⟩
  have hqx : algebraMap R A (q x) = ψ (1 ⊗ₜ[R] x) := LinearMap.congr_fun hq x
  rw [conormalDualBaseChange_apply_tmul, hqx]
  calc a * ψ (1 ⊗ₜ[R] x) = ψ (a • (1 ⊗ₜ[R] x)) := by rw [← smul_eq_mul, map_smul]
    _ = ψ (a ⊗ₜ[R] x) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The kernel of the base change map `Hom_R(I, R) ⟶ Hom_A(A ⊗ I, A)` is the image of `R`. -/
theorem ker_conormalDualBaseChange
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    LinearMap.ker (conormalDualBaseChange.{u, v} (R := R) (A := A)) =
      LinearMap.range (kernelDualRestriction.{u, v} (R := R) (A := A)) := by
  have := kernelModule_invertible.{u, v} hI
  ext φ
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hφI : ∀ x : kernelModule.{u, v} R A, φ x ∈ RingHom.ker (algebraMap R A) := by
      intro x
      refine RingHom.mem_ker.2 ?_
      have hx := congrArg (fun k : conormalInverse.{u, v} R A ↦ k (1 ⊗ₜ[R] x))
        (LinearMap.mem_ker.mp hφ)
      rwa [conormalDualBaseChange_apply_tmul, one_mul] at hx
    let θ : kernelModule.{u, v} R A →ₗ[R] kernelModule.{u, v} R A :=
      { toFun := fun x ↦ ULift.up ⟨φ x, hφI x⟩
        map_add' := fun x y ↦ ULift.ext (Subtype.ext (map_add φ x y))
        map_smul' := fun r x ↦ ULift.ext (Subtype.ext (map_smul φ r x)) }
    obtain ⟨r, hr⟩ := (Module.Invertible.toModuleEnd_bijective R
      (kernelModule.{u, v} R A)).2 θ
    refine ⟨r, LinearMap.ext fun x ↦ ?_⟩
    simpa [θ, Module.toModuleEnd_apply] using congrArg
      (fun k : kernelModule.{u, v} R A →ₗ[R] kernelModule.{u, v} R A ↦ ((k x).down : R)) hr
  · rintro ⟨r, rfl⟩
    change conormalDualBaseChange.{u, v} _ = 0
    refine TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_
    have hx : algebraMap R A (x.down : R) = 0 := RingHom.mem_ker.mp x.down.property
    rw [conormalDualBaseChange_apply_tmul, kernelDualRestriction_apply,
      map_mul, hx]
    simp

/-- The cokernel of `R ⟶ Hom(I, R)` is `N`. -/
def kernelDualCokernelEquiv (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    (Module.Dual R (kernelModule.{u, v} R A) ⧸
      LinearMap.range (kernelDualRestriction.{u, v} (R := R) (A := A))) ≃ₗ[R]
      conormalInverse.{u, v} R A :=
  (Submodule.quotEquivOfEq _ _ (ker_conormalDualBaseChange.{u, v} hI).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      (conormalDualBaseChange_surjective.{u, v} hf hI))

/-! ### The sequence `0 ⟶ I ⟶ R ⟶ A ⟶ 0` -/

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be exact with `X₂` projective. Then `Ext¹(X₃, Y)` is the cokernel of
`Hom(X₂, Y) ⟶ Hom(X₁, Y)`. -/
def extOneQuotientEquiv {S : ShortComplex (ModuleCat.{max v u} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{max v u} R) :
    ((S.X₁ ⟶ Y) ⧸ LinearMap.range (Linear.leftComp R Y S.f)) ≃ₗ[R]
      Abelian.Ext S.X₃ Y 1 := by
  let δ : (S.X₁ ⟶ Y) →ₗ[R] Abelian.Ext S.X₃ Y 1 :=
    (Abelian.Ext.bilinearCompOfLinear R _ _ _ 1 0 1 (by lia) hS.extClass).comp
      (Abelian.Ext.linearEquiv₀ (R := R)).symm.toLinearMap
  have hsurj : Function.Surjective δ := by
    intro x
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x
      (Abelian.Ext.eq_zero_of_projective _) (show 1 + 0 = 1 by lia)
    exact ⟨(Abelian.Ext.linearEquiv₀ (R := R)) y, by simpa [δ] using hy⟩
  have hker : LinearMap.ker δ = LinearMap.range (Linear.leftComp R Y S.f) := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y
        (Abelian.Ext.mk₀ x) (show 1 + 0 = 1 by lia) hx
      refine ⟨(Abelian.Ext.linearEquiv₀ (R := R)) y, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := R)).symm.injective
      change Abelian.Ext.mk₀ (S.f ≫ (Abelian.Ext.linearEquiv₀ (R := R)) y) = _
      rwa [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]
    · rintro ⟨y, rfl⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ y)) (by lia) = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀]
      exact hS.extClass_comp_assoc _
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective δ hsurj)

/-- The map `R ⟶ A` in the universe of the modules. It is reducible so that the lemmas on composites
of linear maps apply. -/
abbrev liftedAlgebraMap : ULift.{v} R →ₗ[R] ULift.{v} A :=
  (ULift.moduleEquiv (R := R) (M := A)).symm.toLinearMap ∘ₗ Algebra.linearMap R A ∘ₗ
    (ULift.moduleEquiv (R := R) (M := R)).toLinearMap

/-- The map `I ⟶ R` in the universe of the modules. It is reducible so that the lemmas on composites
of linear maps apply. -/
abbrev liftedKernelInclusion : kernelModule.{u, v} R A →ₗ[R] ULift.{v} R :=
  (ULift.moduleEquiv (R := R) (M := R)).symm.toLinearMap ∘ₗ kernelInclusion.{u, v} (A := A)

/-- Multiplication by `r` in the universe of the modules. It is reducible so that the lemmas on
composites of linear maps apply. -/
abbrev multiplicationLift (r : R) : ULift.{v} R →ₗ[R] ULift.{max v u} R :=
  (ULift.moduleEquiv (R := R) (M := R)).symm.toLinearMap ∘ₗ
    (r • (LinearMap.id : R →ₗ[R] R)) ∘ₗ (ULift.moduleEquiv (R := R) (M := R)).toLinearMap

/-- The sequence `0 ⟶ I ⟶ R ⟶ A ⟶ 0` in the universe of the modules. It is reducible so that its
terms reduce to the modules. -/
abbrev kernelShortComplex : ShortComplex (ModuleCat.{max v u} R) :=
  ShortComplex.mk (ModuleCat.ofHom (liftedKernelInclusion.{u, v} (R := R) (A := A)))
    (ModuleCat.ofHom (liftedAlgebraMap.{u, v} (R := R) (A := A)))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ULift.ext
      change algebraMap R A (x.down : R) = (0 : ULift.{v} A).down
      simpa using RingHom.mem_ker.mp x.down.property)

/-- The sequence `0 ⟶ I ⟶ R ⟶ A ⟶ 0` is exact. -/
theorem kernelShortComplex_shortExact (hf : Function.Surjective (algebraMap R A)) :
    (kernelShortComplex.{u, v} (R := R) (A := A)).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact ⟨ULift.up ⟨x.down, RingHom.mem_ker.2 (congrArg ULift.down hx)⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr (fun _ _ hxy ↦
    ULift.ext (Subtype.ext (congrArg ULift.down hxy)))
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro y
    obtain ⟨r, hr⟩ := hf y.down
    exact ⟨ULift.up r, ULift.ext hr⟩)

/-- The middle term `R` of the sequence is projective. -/
instance : Projective (kernelShortComplex.{u, v} (R := R) (A := A)).X₂ :=
  inferInstanceAs (Projective (ModuleCat.of R (ULift.{v} R)))

/-- If `I` is invertible, then it is projective. -/
theorem projective_kernelShortComplex_X₁
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    Projective (kernelShortComplex.{u, v} (R := R) (A := A)).X₁ :=
  let := kernelModule_invertible.{u, v} hI
  inferInstanceAs (Projective (ModuleCat.of R (kernelModule.{u, v} R A)))

/-- The module `Hom(I, R)` in the universe of the modules is the dual of `I`. It is reducible so
that the lemmas on composites of linear equivalences apply. -/
abbrev kernelHomEquivDual :
    ((kernelShortComplex.{u, v} (R := R) (A := A)).X₁ ⟶
      ModuleCat.of R (ULift.{max v u} R)) ≃ₗ[R]
      Module.Dual R (kernelModule.{u, v} R A) :=
  ModuleCat.homLinearEquiv.trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl R (kernelModule.{u, v} R A))
      (ULift.moduleEquiv (R := R) (M := R)))

/-- The image of `Hom(R, R) ⟶ Hom(I, R)` is the image of `R` in the dual of `I`. -/
theorem kernelHomEquivDual_map_range :
    Submodule.map (kernelHomEquivDual.{u, v} (R := R) (A := A)).toLinearMap
        (LinearMap.range (Linear.leftComp R (ModuleCat.of R (ULift.{max v u} R))
          (kernelShortComplex.{u, v} (R := R) (A := A)).f)) =
      LinearMap.range (kernelDualRestriction.{u, v} (R := R) (A := A)) := by
  ext φ
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨ψ, ⟨g, rfl⟩, rfl⟩
    refine ⟨(ConcreteCategory.hom g (ULift.up (1 : R))).down, LinearMap.ext fun x ↦ ?_⟩
    have hsm : (x.down : R) • (ULift.up (1 : R) : ULift.{v} R) = ULift.up (x.down : R) :=
      ULift.ext (mul_one _)
    have h2 := congrArg ULift.down
      ((ConcreteCategory.hom g).map_smul (x.down : R) (ULift.up (1 : R)))
    rw [hsm] at h2
    simp only [ULift.smul_down, smul_eq_mul] at h2
    change (ConcreteCategory.hom g (ULift.up (1 : R))).down * (x.down : R) =
      (ConcreteCategory.hom g (ULift.up (x.down : R))).down
    rw [h2, mul_comm]
  · rintro ⟨r, rfl⟩
    exact ⟨Linear.leftComp R _ (kernelShortComplex.{u, v} (R := R) (A := A)).f
      (ModuleCat.ofHom (multiplicationLift.{u, v} (R := R) r)), ⟨_, rfl⟩,
      LinearMap.ext fun _ ↦ rfl⟩

/-! ### The modules `Ext^q_R(A, R)` -/

/-- The module `Ext¹_R(A, R)` is `N`. -/
def extOneEquivConormalInverse (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    Abelian.Ext (ModuleCat.of R (ULift.{v} A)) (ModuleCat.of R (ULift.{max v u} R)) 1 ≃ₗ[R]
      conormalInverse.{u, v} R A :=
  ((extOneQuotientEquiv.{u, v} (R := R) (kernelShortComplex_shortExact.{u, v} (R := R) (A := A) hf)
    (ModuleCat.of R (ULift.{max v u} R))).symm.trans
      (Submodule.Quotient.equiv _ _ (kernelHomEquivDual.{u, v} (R := R) (A := A))
        (kernelHomEquivDual_map_range.{u, v} (R := R) (A := A)))).trans
    (kernelDualCokernelEquiv.{u, v} hf hI)

/-- Every `R`-linear map from `A` to `R` is zero. -/
theorem linearMap_lift_eq_zero (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A)))
    (g : ULift.{v} A →ₗ[R] ULift.{max v u} R) : g = 0 := by
  have hone : g (ULift.up 1) = 0 := by
    refine ULift.ext ?_
    change (g (ULift.up 1)).down = (0 : R)
    apply eq_zero_of_mul_kernel_eq_zero hI
    intro x
    have hx : (x : R) • (ULift.up (1 : A) : ULift.{v} A) = 0 := by
      refine ULift.ext ?_
      change (x : R) • (1 : A) = (0 : A)
      rw [Algebra.smul_def, mul_one]
      exact RingHom.mem_ker.mp x.property
    have h := congrArg ULift.down (congrArg g hx)
    rw [map_smul] at h
    simp only [ULift.smul_down, smul_eq_mul, map_zero] at h
    simpa [mul_comm] using h
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨r, hr⟩ := hf y.down
  have hy : y = r • (ULift.up (1 : A) : ULift.{v} A) := by
    refine ULift.ext ?_
    change y.down = (r : R) • (1 : A)
    rw [Algebra.smul_def, mul_one, hr]
  rw [hy, map_smul, hone, smul_zero, LinearMap.zero_apply]

/-- The module `Ext⁰_R(A, R)` is zero. -/
theorem extZero_eq_zero (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A)))
    (x : Abelian.Ext (ModuleCat.of R (ULift.{v} A)) (ModuleCat.of R (ULift.{max v u} R)) 0) :
    x = 0 := by
  apply (Abelian.Ext.linearEquiv₀ (R := R)).injective
  rw [map_zero]
  exact ModuleCat.hom_ext (linearMap_lift_eq_zero.{u, v} (R := R) (A := A) hf hI _)

/-- The module `Ext^q_R(A, R)` is zero for `q ≥ 2`. -/
theorem extSuccSucc_eq_zero (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) (n : ℕ)
    (x : Abelian.Ext (ModuleCat.of R (ULift.{v} A))
      (ModuleCat.of R (ULift.{max v u} R)) (n + 2)) :
    x = 0 := by
  have := projective_kernelShortComplex_X₁.{u, v} hI
  obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₃
    (kernelShortComplex_shortExact.{u, v} (R := R) (A := A) hf)
    (ModuleCat.of R (ULift.{max v u} R)) x (Abelian.Ext.eq_zero_of_projective _)
    (show 1 + (n + 1) = n + 2 by lia)
  rw [Abelian.Ext.eq_zero_of_projective y, Abelian.Ext.comp_zero] at hy
  exact hy.symm

end Algebraic

/-! ### The object `RHom_R(A, R)` -/

noncomputable section Derived

attribute [local instance] HasDerivedCategory.standard

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- An `R`-linear equivalence of `A`-modules is `A`-linear if `R ⟶ A` is surjective. -/
def linearEquivOfSurjectiveRestriction (f : R →+* A) (hf : Function.Surjective f)
    (M N : ModuleCat.{max v u} A)
    (e : ((ModuleCat.restrictScalars f).obj M : Type (max v u)) ≃ₗ[R]
      ((ModuleCat.restrictScalars f).obj N : Type (max v u))) : M ≃ₗ[A] N where
  __ := e.toAddEquiv
  map_smul' a x := by
    obtain ⟨r, rfl⟩ := hf a
    exact e.map_smul r x

/-- Restriction of scalars of an `A`-module to `R` is the module with a given compatible `R`-module
structure, as a linear equivalence. -/
def restrictScalarsIdEquiv (M : Type (max v u)) [AddCommGroup M] [Module A M] [Module R M]
    (h : ∀ (r : R) (x : M), r • x = algebraMap R A r • x) :
    (((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M) :
      ModuleCat.{max v u} R) : Type (max v u)) ≃ₗ[R] M :=
  { toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r x ↦ (h r x).symm }

/-- Restriction of scalars of an `A`-module to `R` is the module with a given compatible `R`-module
structure. -/
def restrictScalarsIdIso (M : Type (max v u)) [AddCommGroup M] [Module A M] [Module R M]
    (h : ∀ (r : R) (x : M), r • x = algebraMap R A r • x) :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M) ≅
      ModuleCat.of R M where
  hom := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M))
    (Y := ModuleCat.of R M)
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ (h r x).symm }
  inv := ModuleCat.ofHom
    (X := ModuleCat.of R M)
    (Y := (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A M))
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun r x ↦ h r x }
  hom_inv_id := ModuleCat.hom_ext rfl
  inv_hom_id := ModuleCat.hom_ext rfl

/-- Restriction of scalars of the `A`-module `A` to `R` is the `R`-module `A`. -/
def restrictedLiftIso :
    (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A (ULift.{v} A)) ≅
      ModuleCat.of R (ULift.{v} A) :=
  restrictScalarsIdIso.{u, v} (ULift.{v} A)
    (fun r x ↦ ULift.ext (Algebra.smul_def r x.down))

/-- The unit of the derived functor `RHom_R(A, -)`. It is reducible so that the instance for
`Functor.totalRightDerivedUnit` applies. -/
abbrev derivedHomUnit (f : R →+* A) :
    Dualizing.coextendScalarsToDerivedCategory.{u, v} f ⟶
      DerivedCategory.Qh ⋙ Dualizing.derivedHom.{u, v} f :=
  (Dualizing.coextendScalarsToDerivedCategory.{u, v} f).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{max v u} R) (.up ℤ))

/-- The cohomology of `RHom_R(A, R)` in degree `q` is `Ext^q_R(A, R)`. -/
def derivedHomHomologyEquivExt (q : ℕ) :
    ((ModuleCat.restrictScalars (algebraMap R A)).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) (q : ℤ)).obj
        ((Dualizing.derivedHom.{u, v} (algebraMap R A)).obj
          (DCAG.TrivialDuality.unitObject.{u, v} R))) : Type (max v u)) ≃ₗ[R]
      Abelian.Ext (ModuleCat.of R (ULift.{v} A))
        (ModuleCat.of R (ULift.{max v u} R)) q :=
  let e := Dualizing.derivedCoextendScalarsHomologyLinearEquivExt (algebraMap R A)
    (Dualizing.derivedHom.{u, v} (algebraMap R A)) (derivedHomUnit.{u, v} (algebraMap R A))
  (e.linearEquiv (DCAG.TrivialDuality.unitObject.{u, v} R) q).trans
    ((Linear.homCongr R
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).mapIso
        restrictedLiftIso.{u, v}) (Iso.refl _)).trans
      (Abelian.Ext.homLinearEquiv (R := R)).symm)

/-- The cohomology of `RHom_R(A, R)` in degrees `q ≠ 1` is zero. -/
theorem derivedHomHomology_isZero_of_ne_one (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) (q : ℤ) (hq : q ≠ 1) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) q).obj
      ((Dualizing.derivedHom.{u, v} (algebraMap R A)).obj
        (DCAG.TrivialDuality.unitObject.{u, v} R))) := by
  by_cases hneg : q < 0
  · let e := (Dualizing.derivedCoextendScalarsHomologyLinearEquivExt (algebraMap R A)
      (Dualizing.derivedHom.{u, v} (algebraMap R A))
      (derivedHomUnit.{u, v} (algebraMap R A))).linearEquiv
        (DCAG.TrivialDuality.unitObject.{u, v} R) q
    have : DerivedCategory.TStructure.t.IsGE (DCAG.TrivialDuality.unitObject.{u, v} R) 0 :=
      inferInstanceAs (DerivedCategory.TStructure.t.IsGE
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} R) 0).obj
          (ModuleCat.of R (ULift.{max v u} R))) 0)
    have := DerivedCategory.TStructure.t.isGE_shift
      (DCAG.TrivialDuality.unitObject.{u, v} R) 0 q (-q) (by lia)
    have h : ∀ x, e x = 0 := fun x ↦ DerivedCategory.TStructure.t.zero (e x) 0 (-q) (by lia)
    exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦ e.injective ((h x).trans (h y).symm)⟩
  · lift q to ℕ using (by lia : 0 ≤ q) with n
    let e := derivedHomHomologyEquivExt.{u, v} (R := R) (A := A) n
    have h : ∀ y : Abelian.Ext (ModuleCat.of R (ULift.{v} A))
        (ModuleCat.of R (ULift.{max v u} R)) n, y = 0 := by
      intro y
      match n with
      | 0 => exact extZero_eq_zero.{u, v} hf hI y
      | 1 => exact absurd rfl hq
      | (m + 2) => exact extSuccSucc_eq_zero.{u, v} hf hI m y
    exact ModuleCat.isZero_iff_subsingleton.mpr
      ⟨fun x y ↦ e.injective ((h (e x)).trans (h (e y)).symm)⟩

/-- The cohomology of `RHom_R(A, R)` in degree one is `N`. -/
def derivedHomHomologyOneIso (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 1).obj
        ((Dualizing.derivedHom.{u, v} (algebraMap R A)).obj
          (DCAG.TrivialDuality.unitObject.{u, v} R)) ≅
      ModuleCat.of A (conormalInverse.{u, v} R A) :=
  (linearEquivOfSurjectiveRestriction (algebraMap R A) hf _
    (ModuleCat.of A (conormalInverse.{u, v} R A))
    (((derivedHomHomologyEquivExt.{u, v} (R := R) (A := A) 1).trans
      (extOneEquivConormalInverse.{u, v} hf hI)).trans
        (restrictScalarsIdEquiv.{u, v} (conormalInverse.{u, v} R A)
          (fun r φ ↦ LinearMap.ext fun z ↦ Algebra.smul_def r (φ z))).symm)).toModuleIso

/-- The object `RHom_R(A, R)` is `N` in degree one. -/
def derivedHomUnitObjectIsoSingle (hf : Function.Surjective (algebraMap R A))
    (hI : Module.Invertible R (RingHom.ker (algebraMap R A))) :
    (Dualizing.derivedHom.{u, v} (algebraMap R A)).obj (DCAG.TrivialDuality.unitObject.{u, v} R) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 1).obj
        (ModuleCat.of A (conormalInverse.{u, v} R A)) := by
  apply Classical.choice
  set D := (Dualizing.derivedHom.{u, v} (algebraMap R A)).obj
    (DCAG.TrivialDuality.unitObject.{u, v} R) with hD
  have hLE : D.IsLE 1 := (DerivedCategory.isLE_iff D 1).2 fun q hq ↦
    derivedHomHomology_isZero_of_ne_one.{u, v} hf hI q (by lia)
  have hGE : D.IsGE 1 := (DerivedCategory.isGE_iff D 1).2 fun q hq ↦
    derivedHomHomology_isZero_of_ne_one.{u, v} hf hI q (by lia)
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE D 1
  let eY : Y ≅ ModuleCat.of A (conormalInverse.{u, v} R A) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{max v u} A) 1).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 1).mapIso e.symm ≪≫
        derivedHomHomologyOneIso.{u, v} hf hI
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 1).mapIso eY⟩

end Derived

/-! ### The functor `K ↦ K ⊗ L` -/

noncomputable section Tensor

attribute [local instance] HasDerivedCategory.standard

open CochainComplex CochainComplex.DerivedTensor

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- A quasi-isomorphism `L ⟶ N` induces an isomorphism of the functors `K ↦ K ⊗ L` and `K ↦ K ⊗ N`.
-/
def derivedTensorIsoOfQuasiIso (f : R →+* A)
    {L N : CochainComplex (ModuleCat.{max v u} A) ℤ} (r : L ⟶ N) [QuasiIso r]
    (S : DerivedTensorChangeOfRings f L) (T : DerivedTensorChangeOfRings f N) :
    S.F ≅ T.F := by
  apply Classical.choice
  obtain ⟨t, -, ht⟩ := exists_derivedTensorNatTrans_isIso_of_quasiIso f r S.F T.F
    S.directCounit T.directCounit
  have := ht (by assumption)
  exact ⟨asIso t⟩

/-- An isomorphism `L ≅ N` in the derived category induces an isomorphism of the functors
`K ↦ K ⊗ L` and `K ↦ K ⊗ N`. -/
def derivedTensorIsoOfDerivedIso (f : R →+* A)
    {L N : CochainComplex (ModuleCat.{max v u} A) ℤ}
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj N)
    (S : DerivedTensorChangeOfRings f L) (T : DerivedTensorChangeOfRings f N) :
    S.F ≅ T.F := by
  apply Classical.choice
  obtain ⟨P, s, hs, r, he⟩ := DerivedCategory.right_fac e.hom
  have hqs : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).1 hs
  have hr : IsIso (DerivedCategory.Q.map r) := by
    have h : DerivedCategory.Q.map r = DerivedCategory.Q.map s ≫ e.hom := by
      rw [he, IsIso.hom_inv_id_assoc]
    rw [h]
    infer_instance
  have hqr : QuasiIso r := (DerivedCategory.isIso_Q_map_iff_quasiIso _ r).1 hr
  let U := canonicalDerivedTensorChangeOfRings f P
  exact ⟨(derivedTensorIsoOfQuasiIso f s U S).symm ≪≫ derivedTensorIsoOfQuasiIso f r U T⟩

end Tensor

/-! ### Quotients by nonzerodivisors -/

noncomputable section Examples

variable {R : Type u} [CommRing R]

/-- An ideal generated by a nonzerodivisor is free of rank one. -/
def spanSingletonEquiv (x : R) (hx : ∀ r : R, r * x = 0 → r = 0) :
    R ≃ₗ[R] (Ideal.span {x} : Submodule R R) :=
  LinearEquiv.ofBijective
    ({ toFun := fun r ↦ ⟨r * x, Ideal.mem_span_singleton.2 (dvd_mul_left x r)⟩
       map_add' := fun r s ↦ Subtype.ext (add_mul r s x)
       map_smul' := fun r s ↦ Subtype.ext (mul_assoc r s x) } : R →ₗ[R] _)
    ⟨fun r s h ↦ by
      have h' : r * x = s * x := congrArg Subtype.val h
      exact sub_eq_zero.mp (hx (r - s) (by rw [sub_mul, h', sub_self])),
     fun y ↦ by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 y.2
      exact ⟨c, Subtype.ext ((mul_comm c x).trans hc.symm)⟩⟩

/-- The map from `R` to its quotient by a nonzerodivisor is surjective with invertible kernel. -/
theorem surjective_and_invertible_ker_quotient (x : R) (hx : ∀ r : R, r * x = 0 → r = 0) :
    Function.Surjective (algebraMap R (R ⧸ Ideal.span {x})) ∧
      Module.Invertible R (RingHom.ker (algebraMap R (R ⧸ Ideal.span {x}))) := by
  have hker : RingHom.ker (algebraMap R (R ⧸ Ideal.span {x})) = Ideal.span {x} :=
    Ideal.mk_ker
  exact ⟨Ideal.Quotient.mk_surjective, Module.Invertible.congr
    ((spanSingletonEquiv x hx).trans (LinearEquiv.ofEq _ _ hker.symm))⟩

end Examples

end Dualizing.InvertibleKernel

end
