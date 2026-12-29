/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Pieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.Affine
public import SchemeTheory.Divisors.ReesAlgebraSheaf
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The sections of a pullback along a surjection on functions

Let `f : Y ⟶ X` be a morphism of schemes, `F` a quasi-coherent `𝒪_X`-module, and `U ⊆ X`,
`V ⊆ Y` affine opens with `V ⊆ f⁻¹U` on which the map on functions
`f.appLE U V : Γ(X, U) ⟶ Γ(Y, V)` is **surjective** — the situation of an affine chart of a
closed immersion. Then the pullback-of-sections map

  `Γ(F, U) ⟶ Γ(f^*F, V)`

is surjective, and its kernel is exactly `I · Γ(F, U)` for `I = ker (f.appLE U V)`. In other
words `Γ(f^*F, V) = Γ(F, U)/I·Γ(F, U)`.

This is the statement the conormal algebra of a closed immersion needs: applied to the
degree-`n` piece `ℐⁿ` of the Rees algebra of `ℐ` it says that the degree-`n` sections of the
conormal algebra over an affine chart are `I(U)ⁿ/I(U)ⁿ⁺¹`, which is the local
associated-graded description of [Stacks, Tag 0630].

## Main definitions

* `DCAG.Conormal.surjectiveTensorEquivQuotSMul`: for a surjective algebra map `R ⟶ S` with
  kernel `I` and an `R`-module `M`, the identification `S ⊗[R] M ≃ M ⧸ I • M`.
* `DCAG.Conormal.reesModule`: the degree-`n` piece of the Rees algebra of a quasi-coherent
  ideal sheaf, with its type declared as a module on the scheme.

## Implementation notes

Both geometric statements are read off
`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso` together with its normalisation
`affinePullbackSectionsBaseChangeIso_one_tmul`: the pullback-of-sections map is, under the
base-change identification, the map `m ↦ 1 ⊗ₜ m`, so the two module-theoretic facts transfer
verbatim. Nothing here uses a description of the sections of a pullback beyond that
isomorphism.

The algebraic half goes through `DCAG.Conormal.quotKerLinearEquiv`, which identifies `S` with
`R ⧸ ker (algebraMap R S)` for a surjective algebra map, and Mathlib's
`TensorProduct.quotTensorEquivQuotSMul`.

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

/-- **Base change along a surjection is a quotient.** For a surjective algebra map `R ⟶ S` with
kernel `I`, the base change `S ⊗[R] M` of an `R`-module `M` is `M ⧸ I • M`. -/
noncomputable def surjectiveTensorEquivQuotSMul
    (hS : Function.Surjective (algebraMap R S)) (M : Type*) [AddCommGroup M] [Module R M] :
    S ⊗[R] M ≃ₗ[R]
      M ⧸ (RingHom.ker (algebraMap R S) • (⊤ : Submodule R M)) :=
  (TensorProduct.congr (quotKerLinearEquiv hS).symm (LinearEquiv.refl R M)).trans
    (TensorProduct.quotTensorEquivQuotSMul M (RingHom.ker (algebraMap R S)))

end Surjective

/-! ### The conormal pieces of a closed immersion -/

section Rees

/-- The degree-`n` piece of the Rees algebra of an ideal sheaf, with its type *declared* as a
module on the scheme. `AlgebraicGeometry.Scheme.Modules` is a `def` rather than an `abbrev`, so
the category and module instances on `X.Modules` are syntactically different terms from those on
`SheafOfModules X.ringCatSheaf`, which is the type `DCAG.Blowup.reesPiece` is stated at; naming
the piece at `X.Modules` records the right instances once. -/
noncomputable abbrev reesModule {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℤ) : X.Modules :=
  DCAG.Blowup.reesPiece I n

end Rees

end DCAG.Conormal

end
