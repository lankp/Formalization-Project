/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageTail.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.DevissageElementaryNeighborhood
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation

/-!
# Modules with a complete dévissage as direct sums

Let `N/S/R` have a complete dévissage with injective maps `αᵢ : Bᵢ^(⊕ rᵢ) → Mᵢ`.

## Main results

* `Module.CompleteDevissage.nonempty_linearEquiv_directSum`: if the `Bᵢ` are projective over `R`,
  then `N` is isomorphic over `R` to the direct sum of the `Bᵢ^(⊕ rᵢ)`.
* `Module.CompleteDevissage.finitePresentation_of_injective_alpha`: if `S` is of finite presentation
  over `R`, then `N` is of finite presentation over `S`.
* `Module.nonempty_linearEquiv_directSum_of_exact_chain`: exact sequences `0 → Gᵢ → Pᵢ → Pᵢ₊₁ → 0`
  with `Gₙ ≅ Pₙ` and `Gᵢ` projective give `P₀ ≅ ⨁ᵢ Gᵢ`.

## References

* [Stacks Project, Tag 05I4](https://stacks.math.columbia.edu/tag/05I4)
-/

@[expose] public section

open scoped DirectSum

universe u v w

namespace Module

/-- Restricting scalars along an `R`-algebra map `φ : A →ₐ[R] B` and along `algebraMap R B`
turns a `B`-module into a scalar tower over `R`. -/
theorem isScalarTower_compHom (R A B M : Type*) [CommSemiring R] [CommSemiring A]
    [Semiring B] [Algebra R A] [Algebra R B] [AddCommMonoid M] [Module B M] (φ : A →ₐ[R] B) :
    letI : Module A M := Module.compHom M φ.toRingHom
    letI : Module R M := Module.compHom M (algebraMap R B)
    IsScalarTower R A M := by
  let : Module A M := Module.compHom M φ.toRingHom
  let : Module R M := Module.compHom M (algebraMap R B)
  refine ⟨fun x a m ↦ ?_⟩
  change φ (x • a) • m = algebraMap R B x • (φ a • m)
  rw [Algebra.smul_def, map_mul, φ.commutes, mul_smul]

/-- Let `0 → Gᵢ → Pᵢ → Pᵢ₊₁ → 0` be a chain of short exact sequences of `R`-modules for `i < k`, let
`Gₖ → Pₖ` be an isomorphism, and let every `Gᵢ` be projective. Then `P₀` is the direct sum of the
`Gᵢ`. -/
theorem nonempty_linearEquiv_directSum_of_exact_chain {R : Type u} [CommRing R] (k : ℕ)
    (G : Fin (k + 1) → Type v) (P : Fin (k + 1) → Type w)
    [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (G i)]
    (f : ∀ i, G i →ₗ[R] P i) (g : ∀ i : Fin k, P i.castSucc →ₗ[R] P i.succ)
    (hinj : ∀ i, Function.Injective (f i))
    (hlast : Function.Surjective (f (Fin.last k)))
    (hexact : ∀ i : Fin k, Function.Exact (f i.castSucc) (g i))
    (hsurj : ∀ i : Fin k, Function.Surjective (g i)) :
    Nonempty (P 0 ≃ₗ[R] ⨁ i, G i) := by
  induction k with
  | zero =>
    let : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt)⟩
    have e : ((t : Fin (0 + 1)) → G t) ≃ₗ[R] G 0 := LinearEquiv.piUnique R G
    exact ⟨(LinearEquiv.ofBijective (f 0) ⟨hinj 0, hlast⟩).symm ≪≫ₗ e.symm ≪≫ₗ
      (DirectSum.linearEquivFunOnFintype R _ G).symm⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih (fun i ↦ G i.succ) (fun i ↦ P i.succ) (fun i ↦ f i.succ)
      (fun i ↦ g i.succ) (fun i ↦ hinj i.succ) hlast (fun i ↦ hexact i.succ)
      (fun i ↦ hsurj i.succ)
    have : Module.Projective R (P (0 : Fin (k + 1)).succ) := Module.Projective.of_equiv' e.symm
    obtain ⟨l, hl⟩ := (g 0).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (hsurj 0))
    exact ⟨((hexact 0).splitSurjectiveEquiv (hinj 0) ⟨l, hl⟩).1 ≪≫ₗ
      (LinearEquiv.refl R (G 0)).prodCongr (e ≪≫ₗ DirectSum.linearEquivFunOnFintype R _ _) ≪≫ₗ
      Fin.consLinearEquiv R G ≪≫ₗ (DirectSum.linearEquivFunOnFintype R _ G).symm⟩

namespace CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {r : Ideal R} [r.IsPrime]

/-- Let `N/S/R` have a complete dévissage with `α i` injective and `B i` projective over `R` for all
`i`. Then `N` is isomorphic over `R` to the direct sum of the modules `B i ^ (⊕ r i)`. -/
theorem nonempty_linearEquiv_directSum [Module R N] [IsScalarTower R S N]
    (D : CompleteDevissage R S N r)
    (hinj : ∀ i, letI : Module (D.B i) (D.M i) :=
        Module.compHom (D.M i) (D.toLeft i).toRingHom
      Function.Injective (D.alpha i))
    (hproj : ∀ i, Module.Projective R (D.B i)) :
    Nonempty (N ≃ₗ[R] ⨁ i : Fin (D.stepCount + 1), (Fin (D.multiplicity i) →₀ D.B i)) := by
  let : ∀ i, Module (D.B i) (D.M i) := fun i ↦
    Module.compHom (D.M i) (D.toLeft i).toRingHom
  let : ∀ i, Module R (D.M i) := fun i ↦
    Module.compHom (D.M i) (algebraMap R (D.A i))
  let : ∀ i, IsScalarTower R (D.B i) (D.M i) := fun i ↦
    Module.isScalarTower_compHom R (D.B i) (D.A i) (D.M i) (D.toLeft i)
  have : ∀ i, Module.Projective R (Fin (D.multiplicity i) →₀ D.B i) := fun i ↦
    have := hproj i
    .of_equiv' (DirectSum.linearEquivFunOnFintype R (Fin (D.multiplicity i)) (fun _ ↦ D.B i) ≪≫ₗ
      (Finsupp.linearEquivFunOnFinite R (D.B i) (Fin (D.multiplicity i))).symm)
  let : ∀ i : Fin D.stepCount, Module (D.B i.castSucc) (D.M i.succ) := fun i ↦
    Module.compHom (D.M i.succ) (D.toRight i).toRingHom
  have hg : ∀ i : Fin D.stepCount, IsScalarTower R (D.B i.castSucc) (D.M i.succ) := fun i ↦
    Module.isScalarTower_compHom R (D.B i.castSucc) (D.A i.succ) (D.M i.succ) (D.toRight i)
  refine (nonempty_linearEquiv_directSum_of_exact_chain D.stepCount
    (fun i ↦ Fin (D.multiplicity i) →₀ D.B i) D.M
    (fun i ↦ (D.alpha i).restrictScalars R)
    (fun i ↦
      let := hg i
      (((D.cokerEquiv i).toLinearMap ∘ₗ
        (LinearMap.range (D.alpha i.castSucc)).mkQ).restrictScalars R))
    hinj D.final_surjective
    (fun i ↦
      (D.cokerEquiv i).injective.comp_exact_iff_exact.mpr
        (LinearMap.exact_map_mkQ_range _))
    (fun i ↦ (D.cokerEquiv i).surjective.comp (Submodule.mkQ_surjective _))).map fun e ↦ ?_
  let : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
  let : IsScalarTower R S (D.M 0) :=
    Module.isScalarTower_compHom R S (D.A 0) (D.M 0) D.toA₀
  exact (D.initialEquiv.restrictScalars R) ≪≫ₗ e

/-- If the maps `α i` of a complete dévissage are injective, then `M i` is of finite presentation
over `B i` for all `i`. -/
private theorem finitePresentation_lower [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r)
    (hinj : ∀ i, letI : Module (D.B i) (D.M i) :=
        Module.compHom (D.M i) (D.toLeft i).toRingHom
      Function.Injective (D.alpha i))
    (i : Fin (D.stepCount + 1)) :
    (letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
     Module.FinitePresentation (D.B i) (D.M i)) := by
  let : ∀ i, Module (D.B i) (D.M i) := fun i ↦ Module.compHom (D.M i) (D.toLeft i).toRingHom
  let : ∀ i, Algebra (D.B i) (D.A i) := fun i ↦ (D.toLeft i).toRingHom.toAlgebra
  have : ∀ i, IsScalarTower (D.B i) (D.A i) (D.M i) := fun i ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ i, Module.Finite (D.B i) (D.A i) := fun i ↦
    RingHom.finite_algebraMap.mp (D.left_finite i)
  have : ∀ i, Algebra.FinitePresentation (D.B i) (D.A i) := fun i ↦
    RingHom.finitePresentation_algebraMap.mp (left_finitePresentation D i)
  induction i using Fin.reverseInduction with
  | last =>
    exact (LinearEquiv.finitePresentation_iff
      (LinearEquiv.ofBijective (D.alpha (Fin.last D.stepCount))
        ⟨hinj _, D.final_surjective⟩)).mp inferInstance
  | cast i ih =>
    let : Module (D.B i.castSucc) (D.M i.succ) :=
      Module.compHom (D.M i.succ) (D.toRight i).toRingHom
    let : Algebra (D.B i.castSucc) (D.A i.succ) := (D.toRight i).toRingHom.toAlgebra
    have : IsScalarTower (D.B i.castSucc) (D.A i.succ) (D.M i.succ) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Finite (D.B i.castSucc) (D.A i.succ) := RingHom.finite_algebraMap.mp
      (.of_surjective (D.toRight i).toRingHom (D.transition_surjective i))
    have : Algebra.FinitePresentation (D.B i.castSucc) (D.A i.succ) :=
      RingHom.finitePresentation_algebraMap.mp (D.transition_finitePresentation i)
    have hupper := (Module.FinitePresentation.restrictScalars_iff
      (D.B i.succ) (D.A i.succ) (D.M i.succ)).mp ih
    have := (LinearEquiv.finitePresentation_iff (D.cokerEquiv i)).mpr
        ((Module.FinitePresentation.restrictScalars_iff
          (D.B i.castSucc) (D.A i.succ) (D.M i.succ)).mpr hupper)
    exact Module.FinitePresentation.of_exact_fst (D.alpha i.castSucc)
      (LinearMap.range (D.alpha i.castSucc)).mkQ (LinearMap.exact_map_mkQ_range _)
      (hinj i.castSucc) (Submodule.mkQ_surjective _)

/-- Let `S` be of finite presentation over `R` and let `N/S/R` have a complete dévissage with
injective maps `α i`. Then `N` is of finite presentation over `S`. -/
theorem finitePresentation_of_injective_alpha [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r)
    (hinj : ∀ i, letI : Module (D.B i) (D.M i) :=
        Module.compHom (D.M i) (D.toLeft i).toRingHom
      Function.Injective (D.alpha i)) :
    Module.FinitePresentation S N := by
  let : Module (D.B 0) (D.M 0) := Module.compHom (D.M 0) (D.toLeft 0).toRingHom
  exact ((finitePresentation_iff_initial_over_upper D).trans
    (finitePresentation_iff_initial_over_lower D)).mpr (finitePresentation_lower D hinj 0)

end CompleteDevissage

end Module
