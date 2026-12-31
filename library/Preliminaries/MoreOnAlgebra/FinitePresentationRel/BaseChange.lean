/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/FinitePresentationRel/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.MoreOnAlgebra.FinitePresentationRel.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of relatively finitely presented modules

Let `R → A` be a ring map and `M` an `A`-module that is finitely presented relative to `R`.

## Main results

* `finitelyPresentedRelative_baseChange`: for a ring map `A → A'` of finite presentation the
  `A'`-module `A' ⊗[A] M` is finitely presented relative to `R`.

## References

* [Stacks Project, Tag 0670](https://stacks.math.columbia.edu/tag/0670)
-/

public section

open TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Let `P → T` be a surjection. If the `T`-module `X` is finitely presented over `P`, then so is
its quotient by a finitely generated submodule. -/
private lemma finitePresentation_quotient_of_surjective {P T X : Type*} [CommRing P] [CommRing T]
    [Algebra P T] [AddCommGroup X] [Module T X] [Module P X] [IsScalarTower P T X]
    [Module.FinitePresentation P X] (hP : Function.Surjective (algebraMap P T))
    {N : Submodule T X} (hN : N.FG) : Module.FinitePresentation P (X ⧸ N) := by
  refine Module.finitePresentation_of_surjective (N.mkQ.restrictScalars P) N.mkQ_surjective ?_
  rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
  exact hN.restrictScalars_of_surjective hP

/-- Let `P → T` be a surjection and `T → B` a surjection with finitely generated kernel.  If the
`T`-module `X` is finitely presented over `P`, then so is `B ⊗[T] X`. -/
private lemma finitePresentation_tensorProduct_of_surjective (P T B X : Type*) [CommRing P]
    [CommRing T] [CommRing B] [Algebra P T] [Algebra T B] [Algebra P B] [IsScalarTower P T B]
    [AddCommGroup X] [Module T X] [Module P X] [IsScalarTower P T X]
    [Module.FinitePresentation P X] (hP : Function.Surjective (algebraMap P T))
    (hT : Function.Surjective (algebraMap T B)) (hker : (RingHom.ker (algebraMap T B)).FG) :
    Module.FinitePresentation P (B ⊗[T] X) := by
  have : Module.Finite T X := .of_restrictScalars_finite P T X
  have := finitePresentation_quotient_of_surjective hP
    (Submodule.FG.smul hker (Module.Finite.fg_top (R := T) (M := X)))
  let e : B ⊗[T] X ≃ₗ[T] X ⧸ (RingHom.ker (algebraMap T B) • ⊤ : Submodule T X) :=
    ((Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId T B) hT).toLinearEquiv.rTensor
      X).symm ≪≫ₗ quotTensorEquivQuotSMul X _
  exact .of_equiv (e.restrictScalars P).symm

/-- Let `M` be an `A`-module that is finitely presented relative to `R` and `A → A'` a ring map of
finite presentation.  Then `A' ⊗[A] M` is finitely presented relative to `R`.

The Stacks Project also assumes that `R → A` is of finite type. -/
@[stacks 0670, ega "IV 1.4.1" "more general"]
theorem finitelyPresentedRelative_baseChange
    (R A A' : Type*) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    (M : Type*) [AddCommGroup M] [Module A M]
    (hM : Module.FinitePresentationRel R A M)
    [Algebra.FinitePresentation A A'] :
    Module.FinitePresentationRel R A' (TensorProduct A A' M) := by
  obtain ⟨n, α, hα, hM⟩ := hM
  obtain ⟨m, β, hβ, hker⟩ := Algebra.FinitePresentation.out (R := A) (A := A')
  let P := MvPolynomial (Fin n) R
  let Q := MvPolynomial (Fin m) P
  let T := MvPolynomial (Fin m) A
  let : Algebra P A := α.toRingHom.toAlgebra
  let : Module P M := Module.compHom M α.toRingHom
  have : IsScalarTower R P A := .of_algebraMap_eq' α.comp_algebraMap.symm
  have : IsScalarTower P A M := ⟨fun p a m ↦ mul_smul (α p) a m⟩
  let : Algebra T A' := β.toRingHom.toAlgebra
  have : IsScalarTower A T A' := .of_algebraMap_eq' β.comp_algebraMap.symm
  let : Algebra Q A' := ((algebraMap T A').comp (algebraMap Q T)).toAlgebra
  have : IsScalarTower Q T A' := .of_algebraMap_eq' rfl
  have : IsScalarTower R Q T := .of_algebraMap_eq fun r ↦ by
    change MvPolynomial.C (algebraMap R A r) =
      MvPolynomial.map (algebraMap P A) (MvPolynomial.C (algebraMap R P r))
    rw [MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply]
  have : IsScalarTower R T A' := .to₁₃₄ R A T A'
  have : IsScalarTower R Q A' := .to₁₂₄ R Q T A'
  have hQ : Function.Surjective (algebraMap Q T) := MvPolynomial.map_surjective _ hα
  have : Module.FinitePresentation Q (T ⊗[A] M) :=
    .of_equiv (Algebra.IsPushout.cancelBaseChange P Q A T M).symm
  have := finitePresentation_tensorProduct_of_surjective Q T A' (T ⊗[A] M) hQ hβ hker
  exact .of_linearEquiv (AlgebraTensorModule.cancelBaseChange A T A' A' M)
    (.of_surjective Q (hβ.comp hQ))
