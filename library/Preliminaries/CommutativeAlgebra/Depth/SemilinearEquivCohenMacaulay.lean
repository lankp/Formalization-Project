/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/SemilinearEquivCohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.SemilinearEquiv

/-!
# Maximal Cohen–Macaulay modules along a semilinear isomorphism

Let `e : A ≃+* B` be an isomorphism of rings and `f : M ≃+ N` an additive isomorphism of an
`A`-module with a `B`-module such that `f (a • m) = e a • f m`. Then `M` and `N` have the same
depth, and `M` is maximal Cohen–Macaulay if and only if `N` is. The case `M = A`, `N = B` is
`Module.depth_eq_of_ringEquiv`.

The stalk of a quasi-coherent module `ℱ` on an affine open `U` has this form: the local ring
`𝒪_{X, x}` is isomorphic to `Γ(X, U)_𝔭` by `AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`,
and `ℱ_x` to `Γ(U, ℱ)_𝔭` by `DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ`.

## Main results

* `Module.depth_maximalIdeal_eq_of_semilinearEquiv`: the depths at the maximal ideals of two local
  rings are equal.
* `Module.isMaximalCohenMacaulay_of_semilinearEquiv`: if one of the modules is maximal
  Cohen–Macaulay, that is, of depth equal to the dimension of the ring, so is the other.

## Implementation notes

The isomorphism is an `AddEquiv` with the hypothesis `∀ a m, f (a • m) = e a • f m` and not a `≃ₛₗ`,
whose type needs `RingHomInvPair` instances. Mathlib's `AddEquiv.isRegular_congr` has the same
hypothesis.

## References

* [Stacks Project, Tag 00LI](https://stacks.math.columbia.edu/tag/00LI)
* [Stacks Project, Tag 00NF](https://stacks.math.columbia.edu/tag/00NF)
-/

@[expose] public section

namespace Module

variable {A B : Type*} [CommRing A] [CommRing B] {M N : Type*}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]

/-- **Depth at the closed point is a semilinear invariant.** This is the form taken by a
transport between two presentations of one local ring: a ring isomorphism carries the maximal
ideal to the maximal ideal, by `IsLocalRing.map_ringEquiv_maximalIdeal`. -/
public theorem depth_maximalIdeal_eq_of_semilinearEquiv [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) (f : M ≃+ N) (hf : ∀ (a : A) (m : M), f (a • m) = e a • f m) :
    Module.depth A (IsLocalRing.maximalIdeal A) M =
      Module.depth B (IsLocalRing.maximalIdeal B) N :=
  (depth_eq_of_semilinearEquiv e _ f hf).trans
    (congrArg (Module.depth B · N) (IsLocalRing.map_ringEquiv_maximalIdeal e))

/-- **Maximal Cohen–Macaulayness is a semilinear invariant.** Both sides of
`depth_𝔪(M) = dim(A)` transport: the depth by
`Module.depth_maximalIdeal_eq_of_semilinearEquiv` and the Krull dimension by
`ringKrullDim_eq_of_ringEquiv`. -/
public theorem isMaximalCohenMacaulay_of_semilinearEquiv [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) (f : M ≃+ N) (hf : ∀ (a : A) (m : M), f (a • m) = e a • f m)
    (h : Module.IsMaximalCohenMacaulay A M) : Module.IsMaximalCohenMacaulay B N := by
  rwa [Module.IsMaximalCohenMacaulay, ← depth_maximalIdeal_eq_of_semilinearEquiv e f hf,
    ← ringKrullDim_eq_of_ringEquiv e]

end Module

end
