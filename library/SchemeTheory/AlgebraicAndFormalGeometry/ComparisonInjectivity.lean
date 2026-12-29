/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/ComparisonInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.LocalCohomology.LowDegree
public import Mathlib.Order.KrullDimension
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Mathlib.RingTheory.Filtration
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule

/-!
# The kernel of the comparison map of Stacks 0EG2

Let `I ⊆ 𝔞` be ideals of a Noetherian ring `A`, let `U = Spec(A) ∖ V(𝔞)` and let `F` be a
coherent module on `U`. `DCAG.Algebraization.comparisonMap` compares the sections of `F`
defined on arbitrarily small neighbourhoods of the formal locus `U ∩ V(I)` with the compatible
families of sections of `F / Iⁿ F` on all of `U`. This file identifies its kernel and proves
the part of Stacks 0EG2's injectivity argument that is Krull's intersection theorem.

The reduction is in two steps. First, the comparison kills a section exactly when every
reduction `F ⟶ F / Iⁿ F` kills it — equivalently, when the section is a section of `Iⁿ F` for
every `n`. Second, on an affine open the sections of `Iⁿ F` are `I(W)ⁿ Γ(F, W)`, so such a
section lies in `⋂ₙ I(W)ⁿ Γ(F, W)`; Krull's intersection theorem in the form
`Ideal.mem_iInf_smul_pow_eq_bot_iff` then makes it fixed by an element of `I(W)`, hence killed
by a function invertible at any point of the support of `I`, hence of vanishing germ there.

What remains of 0EG2's injectivity half is therefore exactly the geometric statement that a
section of `F` whose germs vanish along the formal locus vanishes — in the source, the step
"a section in the kernel would have to have empty support, hence would have to be zero", which
uses the associated points of `F`. That is isolated as the hypothesis of
`DCAG.Algebraization.mono_comparisonMap_of_forall_germ_eq_zero`.

## Main results

* `DCAG.Algebraization.kernelSubmodule_cokernel_π_ι` — a submodule of a sheaf of modules on a
  scheme is the sectionwise kernel of the projection onto its quotient.

## Implementation notes

`Mono` of a submodule inclusion is not synthesized at the concrete site `X.Modules`:
`SheafOfModules.instCategory` hides its universe levels inside a `max`, so the unification
`max ?a ?b ≟ u` fails, and `inferInstanceAs` does not cross from the `SheafOfModules` spelling
either. `AlgebraicGeometry.Scheme.Modules.mono_submodule_ι` of
`library/SchemeTheory/PropertiesOfSchemes/SubobjectSubmodule.lean` goes through the faithful
forgetful functor instead, and is the library's one declaration of the fact.

`Concrete.colimit_exists_rep` needs the forgetful functor of `Ab` to preserve colimits of the
shape at hand. The index category of neighbourhoods has objects in `Type u` and morphisms in
`Type 0`, which is not the `PreservesFilteredColimits` size that Mathlib declares for `Ab`, so
`preservesFilteredColimitsOfSize_of_univLE` is applied with its universes written out.

The germ-vanishing statements are phrased with membership in
`Scheme.IdealSheafData.support` of `I · 𝒪_U` rather than with `I ≤ 𝔭` directly, because that is
the hypothesis `DCAG.Algebraization.support_idealSheafNearVanishing_le` consumes to place the
point inside the neighbourhood, and because Krull's intersection theorem is applied through the
affine-open ideal `I.ideal W`, which is what the support is defined by.

The remaining architecture of Stacks 0EG2, for the record, is: the reduction to depth `≥ 1` off
the locus `{x | closure {x} ∩ V(I) ⊆ V(𝔞)}` is `AlgebraicGeometry.IsDepthOneQuotient`
and `AlgebraicGeometry.depthOneQuotient_spec` (Tag 0DX3); the finish of the injectivity half
needs `Supp(F) = closure (Ass F)`, which is not in the tree (the two halves
`AlgebraicGeometry.associatedPoints_subset_support` and
`AlgebraicGeometry.mem_associatedPoints_of_mem_supp_of_specialization` are), together with the
transport of germ vanishing along a specialization, for which Mathlib supplies only the bare
map `TopCat.Presheaf.stalkSpecializes`; and surjectivity is a separate induction on the
associated primes of a finite module presenting `F`, resting on Tags 0EIF and 0H48, neither of
which is formalized here.

## References

* [Stacks Project, Tag 0EG2](https://stacks.math.columbia.edu/tag/0EG2)
* [Stacks Project, Tag 00IP](https://stacks.math.columbia.edu/tag/00IP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.Algebraization

open DCAG.LocalCohomology

/-! ### A submodule is the kernel of its own quotient projection -/

/-- A submodule of a sheaf of modules on a scheme is the sectionwise kernel of the projection
onto its quotient: a submodule is the kernel of its own cokernel. -/
theorem kernelSubmodule_cokernel_π_ι {X : Scheme.{u}} {F : X.Modules} (N : F.Submodule) :
    kernelSubmodule (cokernel.π (C := X.Modules) N.ι) = N := by
  have hmono : Mono (C := X.Modules) N.ι := AlgebraicGeometry.Scheme.Modules.mono_submodule_ι N
  have hker : IsLimit (KernelFork.ofι (f := cokernel.π (C := X.Modules) N.ι) N.ι
      (cokernel.condition (C := X.Modules) N.ι)) :=
    Abelian.monoIsKernelOfCokernel
      (CokernelCofork.ofπ (cokernel.π (C := X.Modules) N.ι)
        (cokernel.condition (C := X.Modules) N.ι))
      (cokernelIsCokernel (C := X.Modules) N.ι)
  let e : (N.toSheafOfModules : X.Modules) ≅
      kernel (C := X.Modules) (cokernel.π (C := X.Modules) N.ι) :=
    IsLimit.conePointUniqueUpToIso hker (limit.isLimit _)
  exact (submodule_eq_of_iso N _
    (e.trans (kernelSubmoduleIso (cokernel.π (C := X.Modules) N.ι)).symm)
    ((Category.assoc _ _ _).trans ((congrArg (fun g => e.hom ≫ g)
      (kernelSubmoduleCorestrict_comp_ι (cokernel.π (C := X.Modules) N.ι))).trans
        (IsLimit.conePointUniqueUpToIso_hom_comp hker (limit.isLimit _)
          WalkingParallelPair.zero)))).symm

/-! ### Krull's intersection theorem for the adic filtration -/

/-- On an affine open, a function outside whose basic open a point lies belongs to the prime of
that point. -/
theorem mem_primeIdealOf_of_notMem_basicOpen {X : Scheme.{u}} (W : X.affineOpens) {y : X}
    (hy : y ∈ W.1) (f : Γ(X, W.1)) (h : y ∉ X.basicOpen f) :
    f ∈ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  by_contra hf
  refine h ?_
  have h1 : W.2.primeIdealOf ⟨y, hy⟩ ∈ PrimeSpectrum.basicOpen f :=
    (PrimeSpectrum.mem_basicOpen f _).2 hf
  rw [← W.2.fromSpec_preimage_basicOpen] at h1
  have h2 : W.2.fromSpec (W.2.primeIdealOf ⟨y, hy⟩) ∈ X.basicOpen f := h1
  rwa [W.2.fromSpec_primeIdealOf ⟨y, hy⟩] at h2

/-- An ideal sheaf is contained in the prime of any point of its support, on any affine open
containing that point. -/
theorem ideal_le_primeIdealOf_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (W : X.affineOpens) {y : X} (hy : y ∈ W.1) (hyI : y ∈ I.support) :
    I.ideal W ≤ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := W) hy, Scheme.mem_zeroLocus_iff] at hyI
  exact fun f hf => mem_primeIdealOf_of_notMem_basicOpen W hy f (hyI f hf)

end DCAG.Algebraization

end
