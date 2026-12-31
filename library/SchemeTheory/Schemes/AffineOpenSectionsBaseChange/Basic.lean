/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineOpenSectionsBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.IsTensorProduct
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic

/-!
# Base change of modules and isomorphisms

## Main results

* `AlgebraicGeometry.IsBaseChange.of_linearEquiv`: a base change transports along linear
  equivalences on both sides.
* `AlgebraicGeometry.ModuleCat.isBaseChange_of_extendScalarsIso`: an isomorphism `S ⊗_R M ≅ N` that
  sends `1 ⊗ m` to `g m` makes `g` a base change.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite TensorProduct
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

namespace ModuleCat

/-- If the
algebra structure of `S` over `R` is `f.toAlgebra` and `e : S ⊗[R, f] M ≅ N` sends `1 ⊗ m` to
`g m`, then `g` exhibits `N` as the base change of `M` to `S`. -/
theorem isBaseChange_of_extendScalarsIso {R S M N : Type u} [CommRing R] [CommRing S]
    [inst : Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] (f : R →+* S) (hf : inst = f.toAlgebra)
    (e : (ModuleCat.extendScalars f).obj (ModuleCat.of R M) ≅ ModuleCat.of S N)
    (g : M →ₗ[R] N) (he : ∀ m : M, e.hom ((1 : S) ⊗ₜ[R, f] m) = g m) :
    IsBaseChange S g := by
  subst hf
  let _ : Algebra R S := f.toAlgebra
  exact IsBaseChange.of_equiv e.toLinearEquiv he

end ModuleCat

/-- If `ρ : M ⟶ N`
exhibits `N` as `S ⊗[R] M` and `g : M' ⟶ N'` agrees with `ρ` under linear equivalences
`M' ≃ M` and `N' ≃ N`, then `g` exhibits `N'` as `S ⊗[R] M'`. -/
theorem IsBaseChange.of_linearEquiv {R S M M' N N' : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
    {ρ : M →ₗ[R] N} (h : IsBaseChange S ρ) (eA : M' ≃ₗ[R] M) (eB : N' ≃ₗ[S] N)
    (g : M' →ₗ[R] N') (hg : ∀ m : M', eB (g m) = ρ (eA m)) :
    IsBaseChange S g := by
  refine IsBaseChange.of_equiv
    (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eA).trans h.equiv).trans
      eB.symm) (fun m ↦ ?_)
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, IsBaseChange.equiv_tmul, one_smul]
  rw [← hg m, eB.symm_apply_apply]

end AlgebraicGeometry
