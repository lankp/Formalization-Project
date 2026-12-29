/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineOpenSectionsBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.IsTensorProduct
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic

/-!
# Base change of the sections of a quasi-coherent module along an inclusion of affine opens

Let `F` be a quasi-coherent `𝒪_X`-module on a scheme `X` and let `V ≤ U` be affine opens.
Restriction

  `Γ(F, U) ⟶ Γ(F, V)`

exhibits the sections over `V` as the base change of the sections over `U`:

  `Γ(F, V) = Γ(X, V) ⊗_{Γ(X, U)} Γ(F, U)`.

This is the module content of [Stacks, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9) for an
inclusion of affine opens. For sheaves of algebras it gives a pushout square of commutative rings,
and through `Spec` a cartesian square of affine schemes.

## Main results

* `AlgebraicGeometry.IsBaseChange.of_linearEquiv`: a base change transports along linear
  equivalences on both sides.
* `AlgebraicGeometry.ModuleCat.isBaseChange_of_extendScalarsIso`: an isomorphism out of
  `ModuleCat.extendScalars f`, normalized on `1 ⊗ m`, is a base change.

## Implementation notes

Two transparency hazards shape the statements.

First, the `R`-module structure that `ModuleCat.extendScalars f` puts on `S ⊗[R] M` is
`Module.compHom _ f`, which is only *definitionally* the structure coming from an `Algebra R S`
instance whose `algebraMap` is `f`. Comparing the two is cheap at abstract types and ruinous at a
concrete sheaf-section type — it exhausts the recursion limit, or the kernel's reduction budget,
on its own. So the comparison is isolated in
`AlgebraicGeometry.ModuleCat.isBaseChange_of_extendScalarsIso`, proved once at abstract types and
*applied*; for the same reason the transport along `eA` and `eB` is isolated in
`AlgebraicGeometry.IsBaseChange.of_linearEquiv` rather than done by `rw` at the sheaf types.

Second, the `Γ(X, U)`-algebra structure on `Γ(X, V)` and the `Γ(X, U)`-module structure on
`Γ(F, V)` are restrictions of scalars along the restriction maps of the structure sheaf, and are
not instances. They are taken as instance-implicit hypotheses together with the equations pinning
them down, in the shape a caller that has just built them by `RingHom.toAlgebra` or
`Module.compHom` supplies; the restriction map itself is a parameter pinned by its values, for the
same reason. The two rings of the algebra statement are likewise taken abstractly and related to
the section groups by linear equivalences: the section groups carry no ring structure as an
instance, and a caller has one only in whatever shape its own construction produced.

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

/-- **An isomorphism out of an extension of scalars exhibits its target as a base change.** If the
algebra structure of `S` over `R` is `f.toAlgebra` and `e : S ⊗[R, f] M ≅ N` sends `1 ⊗ m` to
`g m`, then `g` exhibits `N` as the base change of `M` to `S`. -/
public theorem isBaseChange_of_extendScalarsIso {R S M N : Type u} [CommRing R] [CommRing S]
    [inst : Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] (f : R →+* S) (hf : inst = f.toAlgebra)
    (e : (ModuleCat.extendScalars f).obj (ModuleCat.of R M) ≅ ModuleCat.of S N)
    (g : M →ₗ[R] N) (he : ∀ m : M, e.hom ((1 : S) ⊗ₜ[R, f] m) = g m) :
    IsBaseChange S g := by
  subst hf
  let _ : Algebra R S := f.toAlgebra
  exact IsBaseChange.of_equiv e.toLinearEquiv he

end ModuleCat

/-- **A base change transports along linear equivalences on both sides.** If `ρ : M ⟶ N`
exhibits `N` as `S ⊗[R] M` and `g : M' ⟶ N'` agrees with `ρ` under linear equivalences
`M' ≃ M` and `N' ≃ N`, then `g` exhibits `N'` as `S ⊗[R] M'`. -/
public theorem IsBaseChange.of_linearEquiv {R S M M' N N' : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
    {ρ : M →ₗ[R] N} (h : IsBaseChange S ρ) (eA : M' ≃ₗ[R] M) (eB : N' ≃ₗ[S] N)
    (g : M' →ₗ[R] N') (hg : ∀ m : M', eB (g m) = ρ (eA m)) :
    IsBaseChange S g := by
  refine IsBaseChange.of_equiv
    (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) eA).trans h.equiv).trans
      eB.symm) (fun m => ?_)
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, IsBaseChange.equiv_tmul, one_smul]
  rw [← hg m, eB.symm_apply_apply]

end AlgebraicGeometry

end
