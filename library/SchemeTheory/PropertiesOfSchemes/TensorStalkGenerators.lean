/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/TensorStalkGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Divisors.Meromorphic.SectionTransport
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.NoEmbeddedPoints
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# Generators of the stalks of a tensor product

For modules `L` and `N` on a scheme, the stalk of `L ⊗ N` at `x` is `L_x ⊗ N_x` ([Stacks, Tag
01CB]).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorObj`: the tensor product in `X.Modules`
* `AlgebraicGeometry.tensorStalkEquiv`: its stalk
* `AlgebraicGeometry.tensorStalkTmul`: the product in `(L ⊗ N)_x` of elements of `L_x` and `N_x`

## Main results

* `AlgebraicGeometry.tensorStalkTmul_germ`: the product of germs is the germ of the product.
* `AlgebraicGeometry.isStalkBasis_tensorStalkTmul`: the product of bases of `L_x` and `N_x` is a
  basis.

## Implementation notes

The stalks are written with `X.presheaf`, not `X.sheaf.obj`, so that instance search finds the
module structures.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02SF](https://stacks.math.columbia.edu/tag/02SF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

namespace TensorProduct

/-- If `r ↦ r • m` and `r ↦ r • n` are bijections `R → M` and `R → N`, then `r ↦ r • (m ⊗ n)` is a
bijection `R → M ⊗[R] N`. -/
theorem bijective_smul_tmul {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {m : M} {n : N}
    (hm : Function.Bijective fun r : R ↦ r • m)
    (hn : Function.Bijective fun r : R ↦ r • n) :
    Function.Bijective fun r : R ↦ r • (m ⊗ₜ[R] n) := by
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
  exact funext fun r ↦ (he r).symm

end TensorProduct

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (L N : X.Modules)

/-- The tensor product of two modules on a scheme, in `X.Modules`. It is an abbreviation that only
fixes the type. -/
abbrev Scheme.Modules.tensorObj : X.Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj)
          (forget₂ CommRingCat RingCat) (X.ringCatSheaf.property)⟩).obj (L)).obj (N))

/-- The stalk of `L ⊗ N` at `x` is the tensor product of the stalks of `L` and `N` ([Stacks, Tag
01CB]). -/
def tensorStalkEquiv (x : X) :
    (Scheme.Modules.tensorObj L N).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      L.presheaf.stalk x ⊗[X.presheaf.stalk x] N.presheaf.stalk x :=
  PresheafOfModules.tensorSheafStalkEquiv X.sheaf L N x

/-- The isomorphism `tensorStalkEquiv` maps the germ of a product of sections to the tensor product
of their germs. -/
theorem tensorStalkEquiv_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (m : L.val.obj (op U)) (n : N.val.obj (op U)) :
    tensorStalkEquiv L N x (PresheafOfModules.tensorSheafGerm X.sheaf L N x U hx m n) =
      L.presheaf.germ U x hx m ⊗ₜ[X.presheaf.stalk x] N.presheaf.germ U x hx n :=
  PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm X.sheaf L N x U hx m n

/-- The product in the stalk of `L ⊗ N` at `x` of elements of the stalks of `L` and `N`. -/
def tensorStalkTmul (x : X) (m : L.presheaf.stalk x) (n : N.presheaf.stalk x) :
    (Scheme.Modules.tensorObj L N).presheaf.stalk x :=
  (tensorStalkEquiv L N x).symm (m ⊗ₜ n)

/-- The isomorphism `tensorStalkEquiv` maps the product of `m` and `n` to `m ⊗ n`. -/
theorem tensorStalkEquiv_tensorStalkTmul (x : X) (m : L.presheaf.stalk x)
    (n : N.presheaf.stalk x) :
    tensorStalkEquiv L N x (tensorStalkTmul L N x m n) = m ⊗ₜ[X.presheaf.stalk x] n :=
  (tensorStalkEquiv L N x).apply_symm_apply _

/-- The product of the germs of two sections is the germ of their product. -/
theorem tensorStalkTmul_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (m : L.val.obj (op U)) (n : N.val.obj (op U)) :
    tensorStalkTmul L N x (L.presheaf.germ U x hx m) (N.presheaf.germ U x hx n) =
      PresheafOfModules.tensorSheafGerm X.sheaf L N x U hx m n :=
  (tensorStalkEquiv L N x).injective
    ((tensorStalkEquiv_tensorStalkTmul L N x _ _).trans
      (tensorStalkEquiv_germ L N x U hx m n).symm)

/-- The product of `a • m` and `b • n` is `a * b` times that of `m` and `n`. -/
theorem tensorStalkTmul_smul_smul (x : X) (a b : X.presheaf.stalk x)
    (m : L.presheaf.stalk x) (n : N.presheaf.stalk x) :
    tensorStalkTmul L N x (a • m) (b • n) = (a * b) • tensorStalkTmul L N x m n := by
  change (tensorStalkEquiv L N x).symm ((a • m) ⊗ₜ (b • n)) = _
  rw [TensorProduct.smul_tmul_smul]
  exact map_smul (tensorStalkEquiv L N x).symm (a * b) _

/-- The product of bases of the stalks of `L` and `N` at `x` is a basis of the stalk of `L ⊗ N`. -/
theorem isStalkBasis_tensorStalkTmul (x : X) {m : L.presheaf.stalk x}
    {n : N.presheaf.stalk x} (hm : DCAG.Divisors.IsStalkBasis L x m)
    (hn : DCAG.Divisors.IsStalkBasis N x n) :
    DCAG.Divisors.IsStalkBasis (Scheme.Modules.tensorObj L N) x
      (tensorStalkTmul L N x m n) := by
  have hfun : (fun r : X.presheaf.stalk x ↦ r • tensorStalkTmul L N x m n) =
      (tensorStalkEquiv L N x).symm ∘
        fun r : X.presheaf.stalk x ↦ r • (m ⊗ₜ[X.presheaf.stalk x] n) :=
    funext fun r ↦ (map_smul (tensorStalkEquiv L N x).symm r _).symm
  change Function.Bijective fun r : X.presheaf.stalk x ↦ r • tensorStalkTmul L N x m n
  rw [hfun]
  exact (tensorStalkEquiv L N x).symm.bijective.comp
    (TensorProduct.bijective_smul_tmul hm hn)

end AlgebraicGeometry
