/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.KFlatResolutionSingleTensor

/-!
# The derived tensor product of a module flat over the base with a base-changed module

Let `A → P` be a flat homomorphism of commutative rings, let `M` be a `P`-module which is flat
as an `A`-module, and let `W` be an `A`-module. Then

`M ⊗^𝐋_P (P ⊗_A W) ≅ (M ⊗_P (P ⊗_A W))[0]`  in `D(P)`,

that is, all higher Tor modules of `M` against a module base-changed from `A` vanish. A free
resolution of `W` over `A` base-changes to a resolution of `P ⊗_A W` by free `P`-modules, and
tensoring that resolution with `M` over `P` is, after restriction of scalars, tensoring it with
`M` over `A`, which is exact.

## Implementation notes

The isomorphism is a definition, not an existence statement: both K-flat resolutions are
arguments, and the body is the canonical comparison `DerivedTensorProduct.comparison` of the
derived tensor product on those two representatives, composed with the two resolution maps and
with the single-complex comparisons. Nothing is chosen inside, so a consumer may rewrite with
it. Independence of the choice of resolutions is not proved and is not needed: a consumer
testing vanishing of a morphism into the obstruction target uses only invertibility.

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

universe u

namespace CochainComplex.DerivedTensor

attribute [local instance 10000] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]
variable {A P : Type u} [CommRing A] [CommRing P]

/-- A complex of `A`-modules which is zero outside degree `0`, where it is a flat module, is
K-flat. -/
private theorem kFlat_of_isZero_of_flat_zero (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (M : ModuleCat.{u} A) [Module.Flat A M] (e : K.X 0 ≅ M) (hz : ∀ i, i ≠ 0 → IsZero (K.X i)) :
    CochainComplex.KFlat.{u, u} K := by
  have : K.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi => hz i (by omega)
  have (i : ℤ) : Module.Flat A (K.X i) := by
    by_cases hi : i = 0
    · subst hi
      exact Module.Flat.of_linearEquiv e.toLinearEquiv
    · exact Module.Flat.of_linearEquiv (hz i hi).isoZero.toLinearEquiv
  exact CochainComplex.KFlat.kFlat_of_flat.{u, u} K 0

/-- A module placed in degree zero gives a K-flat complex as soon as the module is flat: the
complex is bounded above and its only nonzero term is the module. -/
theorem kFlat_single_of_flat (M : ModuleCat.{u} A) [Module.Flat A M] :
    CochainComplex.KFlat.{u, u}
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M) :=
  kFlat_of_isZero_of_flat_zero _ M
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M 0 rfl)
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M)

end CochainComplex.DerivedTensor

end
