/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Pieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.Affine
public import SchemeTheory.Divisors.ReesAlgebraSheaf

/-!
# Pieces of the conormal algebra on affine opens

## Main definitions

* `DCAG.Conormal.surjectiveTensorEquivQuotSMul`: `S ⊗[R] M ≃ M / I M` for a surjective ring map `R
  ⟶ S` with kernel `I`.
* `DCAG.Conormal.reesModule`: the degree `n` piece of the Rees algebra of a quasi-coherent ideal
  sheaf.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped TensorProduct ChangeOfRings

universe u

namespace DCAG.Conormal

/-! ### Base change of a module along a surjection -/

section Surjective

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- For a surjective algebra map `R ⟶ S` with kernel `I`, the base change `S ⊗[R] M` of an
`R`-module `M` is `M ⧸ I • M`. -/
noncomputable def surjectiveTensorEquivQuotSMul
    (hS : Function.Surjective (algebraMap R S)) (M : Type*) [AddCommGroup M] [Module R M] :
    S ⊗[R] M ≃ₗ[R]
      M ⧸ (RingHom.ker (algebraMap R S) • (⊤ : Submodule R M)) :=
  (TensorProduct.congr (quotKerLinearEquiv hS).symm (LinearEquiv.refl R M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (algebraMap R S)))

end Surjective

/-! ### The conormal pieces of a closed immersion -/

section Rees

/-- The degree-`n` piece of the Rees algebra of an ideal sheaf, as a module on the scheme. -/
noncomputable abbrev reesModule {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℤ) : X.Modules :=
  DCAG.Blowup.reesPiece I n

end Rees

end DCAG.Conormal

end
