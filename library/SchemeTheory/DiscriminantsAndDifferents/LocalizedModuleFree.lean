/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleInvertibilityFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Submodule
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.Tags.StacksAttribute

/-!
# Freeness of a localized module and its fibre

## Main results

* `DCAG.Discriminant.free_localizedModule_of_free_quotient`: a finite module over the target which
  is flat over the base becomes free after localizing at a prime `q` as soon as its fibre `T ⊗ M_q`
  over `T = B_q / 𝔭 B_q`, `𝔭 = q ∩ A`, is free.
-/

@[expose] public section

universe u v w z

namespace DCAG.Discriminant

open scoped TensorProduct

/-- A finite module over the target which is flat over the base becomes free after localizing at a
prime `q` as soon as its fibre `T ⊗ M_q` over `T = B_q / 𝔭 B_q`, `𝔭 = q ∩ A`, is free. -/
theorem free_localizedModule_of_free_quotient
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Module.Flat A M] (q : Ideal B) [q.IsPrime]
    (hfree : Module.Free (Localization.AtPrime q ⧸ (q.under A).map
        (algebraMap A (Localization.AtPrime q)))
      ((Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
        ⊗[Localization.AtPrime q] LocalizedModule.AtPrime q M)) :
    Module.Free (Localization.AtPrime q) (LocalizedModule.AtPrime q M) := by
  let p := q.under A
  let S := Localization.AtPrime q
  let N := LocalizedModule.AtPrime q M
  let J := p.map (algebraMap A S)
  let T := S ⧸ J
  let : Algebra (Localization.AtPrime p) S := Ideal.algebraLocalizationAtPrimeUnder q
  let : IsScalarTower A (Localization.AtPrime p) S :=
    Ideal.isScalarTower_localizationAtPrimeUnder q
  let : IsLocalHom (algebraMap (Localization.AtPrime p) S) :=
    Ideal.isLocalHom_algebraMap_localizationAtPrimeUnder q
  let : Module (Localization.AtPrime p) N :=
    Module.compHom N (algebraMap (Localization.AtPrime p) S)
  let : IsScalarTower (Localization.AtPrime p) S N :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A (Localization.AtPrime p) N :=
    IsScalarTower.of_algebraMap_smul fun a n ↦ by
      change algebraMap (Localization.AtPrime p) S
        (algebraMap A (Localization.AtPrime p) a) • n = a • n
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]
  have : Module.Flat A N := Module.Flat.of_isLocalizedModule_of_tower q.primeCompl
    (LocalizedModule.mkLinearMap q.primeCompl M)
  have := (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl N).mpr this
  have : Module.Free T (T ⊗[S] N) := hfree
  rcases subsingleton_or_nontrivial N with _ | _
  · exact Module.Free.of_subsingleton _ _
  refine (Module.Flat.free_and_flat_of_free_maximalIdeal
    (R := Localization.AtPrime p) ?_).1
  rw [Ideal.map_maximalIdeal_eq_map_under q]
  exact Module.Free.of_equiv (LinearEquiv.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective (TensorProduct.quotTensorEquivQuotSMul N J))

end DCAG.Discriminant
