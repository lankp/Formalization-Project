/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TensorStalkGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk

/-!
# Generators of the stalk of a tensor product of modules on a scheme

Let `X` be a scheme and let `L`, `N` be sheaves of `𝒪_X`-modules. Tag 01CB identifies the stalk
of `L ⊗_{𝒪_X} N` at a point `x` with `L_x ⊗_{𝒪_{X,x}} N_x`, so a pair of elements of `L_x` and
`N_x` has a product in `(L ⊗ N)_x`. This file records the three properties of that product which
the order of vanishing of a meromorphic section is computed from: it is the germ of the pure
tensor of two sections, it commutes with specialization, and the product of two generators of
`L_x` and `N_x` generates `(L ⊗ N)_x` — as a generating set, and as a basis when both factors
are bases.

The two underlying statements of linear algebra are proved first, for a module over a
commutative ring: the span of a pure tensor of two generators is everything, and multiplication
by a pure tensor of two bases of rank-one free modules is bijective.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorObj`: the tensor product `L ⊗_{𝒪_X} N`, read as an
  `𝒪_X`-module in the sense of `AlgebraicGeometry.Scheme.Modules`.
* `AlgebraicGeometry.tensorStalkEquiv`: Tag 01CB for that spelling of the tensor product,
  `(L ⊗_{𝒪_X} N)_x ≅ L_x ⊗_{𝒪_{X,x}} N_x`.
* `AlgebraicGeometry.tensorStalkTmul`: the product in `(L ⊗_{𝒪_X} N)_x` of an element of `L_x`
  and an element of `N_x`.

## Main results

* `TensorProduct.bijective_smul_tmul` and `Submodule.span_singleton_tmul_eq_top`: the two
  statements of linear algebra.
* `AlgebraicGeometry.tensorStalkTmul_germ`: the product of the germs of two sections over `U` is
  the germ of the image of their pure tensor.
* `AlgebraicGeometry.span_singleton_tensorStalkTmul_eq_top` and
  `AlgebraicGeometry.isStalkBasis_tensorStalkTmul`: generators multiply to a generator, and
  stalk bases multiply to a stalk basis.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules.tensorObj` is a reducible abbreviation for
`DCAG.SheafOfModules.TensorSheafification.tensorSheaf X.sheaf.obj X.ringCatSheaf.property`,
which is the tensor product the development's invertibility (Tag 01CS) and Picard group (Tag
01CX) are stated for. No second tensor product is introduced: the abbreviation exists because
`AlgebraicGeometry.Scheme.Modules` is a `def` over `SheafOfModules X.ringCatSheaf`, so the field
notation `(… : X.Modules).presheaf` does not resolve on a term whose inferred type is written at
the `SheafOfModules` spelling.

Likewise `AlgebraicGeometry.tensorStalkEquiv` is `PresheafOfModules.tensorSheafStalkEquiv`
restated, and carries no `@[stacks 01CB]` attribute: Tag 01CB is already carried by
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`, of which that is itself a
transport. The restatement is needed because the stalks and the local ring in the original are
spelled `TopCat.Presheaf.stalk X.sheaf.obj x`, and mixing that with `X.presheaf.stalk x` — the
spelling the order-of-vanishing API uses — leaves instance search unable to find the module
structure on the tensor product of the stalks.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TensorProduct

/-- If multiplication by `m` is a bijection `R → M` and multiplication by `n` is a bijection
`R → N`, then multiplication by `m ⊗ n` is a bijection `R → M ⊗[R] N`: both factors are free of
rank one on the given element, hence so is their tensor product on the pure tensor. -/
theorem bijective_smul_tmul {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m : M} {n : N}
    (hm : Function.Bijective fun r : R => r • m)
    (hn : Function.Bijective fun r : R => r • n) :
    Function.Bijective fun r : R => r • (m ⊗ₜ[R] n) := by
  let eM : R ≃ₗ[R] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M m) hm
  let eN : R ≃ₗ[R] N := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N n) hn
  let e : R ≃ₗ[R] M ⊗[R] N :=
    (TensorProduct.lid R R).symm.trans (TensorProduct.congr eM eN)
  have h1 : eM (1 : R) = m := one_smul R m
  have he : ∀ r : R, e r = r • (m ⊗ₜ[R] n) := by
    intro r
    change TensorProduct.congr eM eN ((TensorProduct.lid R R).symm r) = _
    rw [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, h1]
    exact tmul_smul r m n
  convert e.bijective using 1
  exact funext fun r => (he r).symm

end TensorProduct

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (L N : X.Modules)

/-- The tensor product `L ⊗_{𝒪_X} N` of two `𝒪_X`-modules on a scheme, read as an object of
`AlgebraicGeometry.Scheme.Modules`. This is the tensor product of Tag 01CA that the
invertibility of Tag 01CS is stated for; see the implementation notes. -/
abbrev Scheme.Modules.tensorObj : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj)
          (forget₂ CommRingCat RingCat) (X.ringCatSheaf.property)⟩).obj (L)).obj (N))

/-- **Tag 01CB** for `𝒪_X`-modules on a scheme: the stalk at `x` of `L ⊗_{𝒪_X} N` is
`L_x ⊗_{𝒪_{X,x}} N_x`. This is `PresheafOfModules.tensorSheafStalkEquiv` with its stalks
spelled at `X.presheaf`; the attribute stays on the original, see the implementation notes. -/
def tensorStalkEquiv (x : X) :
    (Scheme.Modules.tensorObj L N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      L.presheaf.stalk x ⊗[X.presheaf.stalk x] N.presheaf.stalk x :=
  PresheafOfModules.tensorSheafStalkEquiv X.sheaf L N x

/-- The comparison of Tag 01CB carries the germ at `x` of the image of a pure tensor of
sections over `U` to the pure tensor of their germs. -/
theorem tensorStalkEquiv_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (m : L.val.obj (op U)) (n : N.val.obj (op U)) :
    tensorStalkEquiv L N x (PresheafOfModules.tensorSheafGerm X.sheaf L N x U hx m n) =
      L.presheaf.germ U x hx m ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx n :=
  PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm X.sheaf L N x U hx m n

/-- The product in the stalk of `L ⊗_{𝒪_X} N` at `x` of an element of `L_x` and an element of
`N_x`: their pure tensor, read through the comparison of Tag 01CB. -/
def tensorStalkTmul (x : X) (m : L.presheaf.stalk x) (n : N.presheaf.stalk x) :
    (Scheme.Modules.tensorObj L N).presheaf.stalk x :=
  (tensorStalkEquiv L N x).symm (m ⊗ₜ n)

/-- The comparison of Tag 01CB carries the product of two stalk elements to their pure
tensor. -/
theorem tensorStalkEquiv_tensorStalkTmul (x : X) (m : L.presheaf.stalk x)
    (n : N.presheaf.stalk x) :
    tensorStalkEquiv L N x (tensorStalkTmul L N x m n) = m ⊗ₜ[X.presheaf.stalk x] n :=
  (tensorStalkEquiv L N x).apply_symm_apply _

/-- The product of the germs at `x` of two sections over `U` is the germ at `x` of the image of
their pure tensor in `L ⊗_{𝒪_X} N`. -/
theorem tensorStalkTmul_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (m : L.val.obj (op U)) (n : N.val.obj (op U)) :
    tensorStalkTmul L N x (L.presheaf.germ U x hx m) (N.presheaf.germ U x hx n) =
      PresheafOfModules.tensorSheafGerm X.sheaf L N x U hx m n :=
  (tensorStalkEquiv L N x).injective
    ((tensorStalkEquiv_tensorStalkTmul L N x _ _).trans
      (tensorStalkEquiv_germ L N x U hx m n).symm)

/-- The product of two stalk elements is bilinear, in the form the order of vanishing of Tag
02SF needs: scaling the two factors by `a` and `b` scales the product by `a * b`. -/
theorem tensorStalkTmul_smul_smul (x : X) (a b : X.presheaf.stalk x)
    (m : L.presheaf.stalk x) (n : N.presheaf.stalk x) :
    tensorStalkTmul L N x (a • m) (b • n) = (a * b) • tensorStalkTmul L N x m n := by
  change (tensorStalkEquiv L N x).symm ((a • m) ⊗ₜ (b • n)) = _
  rw [TensorProduct.smul_tmul_smul]
  exact map_smul (tensorStalkEquiv L N x).symm (a * b) _

/-- **Basis times basis is a basis.** The product of a stalk basis of `L` at `x` and a stalk
basis of `N` at `x` is a stalk basis of `L ⊗_{𝒪_X} N` at `x`. -/
theorem isStalkBasis_tensorStalkTmul (x : X) {m : L.presheaf.stalk x}
    {n : N.presheaf.stalk x} (hm : DCAG.Divisors.IsStalkBasis L x m)
    (hn : DCAG.Divisors.IsStalkBasis N x n) :
    DCAG.Divisors.IsStalkBasis (Scheme.Modules.tensorObj L N) x
      (tensorStalkTmul L N x m n) := by
  have hfun : (fun r : X.presheaf.stalk x => r • tensorStalkTmul L N x m n) =
      (tensorStalkEquiv L N x).symm ∘
        fun r : X.presheaf.stalk x => r • (m ⊗ₜ[X.presheaf.stalk x] n) :=
    funext fun r => (map_smul (tensorStalkEquiv L N x).symm r _).symm
  change Function.Bijective fun r : X.presheaf.stalk x => r • tensorStalkTmul L N x m n
  rw [hfun]
  exact (tensorStalkEquiv L N x).symm.bijective.comp
    (TensorProduct.bijective_smul_tmul hm hn)

end AlgebraicGeometry

end
