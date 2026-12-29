/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/QuasiIsoOfAcyclicKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

/-!
# An epimorphism of complexes with acyclic kernel is a quasi-isomorphism

Let `𝒜` be an abelian category and `φ : K ⟶ L` an epimorphism of cochain complexes of `𝒜`.
Then `φ` is a quasi-isomorphism exactly when its kernel complex is acyclic.  Mathlib has the
direction that reads the acyclicity off the quasi-isomorphism,
`CategoryTheory.ShortComplex.ShortExact.acyclic_X₁`; this file supplies the other one, which is
how a quasi-isomorphism is *proved* when the map is surjective by construction and the content
sits in the kernel.

## Main results

* `DCAG.Homology.kernelSequence_shortExact`: the kernel sequence of an epimorphism is short
  exact.

## Implementation notes

The two implications are the two halves of the long exact homology sequence of the kernel
sequence `0 ⟶ ker φ ⟶ K ⟶ L ⟶ 0`: monomorphy of `Hⁿ(φ)` comes from exactness at `Hⁿ(K)` with
`Hⁿ(ker φ) = 0`, and epimorphy from exactness at `Hⁿ(L)` with `Hⁿ⁺¹(ker φ) = 0`.  The
connecting map is only needed to be *zero*, so no computation of it is involved.

For the base change the kernel of `pullback.fst φ ψ` is carried isomorphically onto the kernel
of `ψ` by `CategoryTheory.Limits.isIso_kernel_map_of_isPullback`, so its acyclicity is that of
`ker ψ` transported along an isomorphism.
-/

@[expose] public section

namespace DCAG.Homology

open CategoryTheory CategoryTheory.Limits

/-- The kernel sequence `0 ⟶ ker φ ⟶ K ⟶ L ⟶ 0` of an epimorphism is short exact. -/
public theorem kernelSequence_shortExact {A : Type*} [Category* A] [Abelian A]
    {K L : A} (φ : K ⟶ L) [Epi φ] :
    (ShortComplex.kernelSequence φ).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact φ)
    inferInstance (inferInstanceAs (Epi φ))

end DCAG.Homology

end
