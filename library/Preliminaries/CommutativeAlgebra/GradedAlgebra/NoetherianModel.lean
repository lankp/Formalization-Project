/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/NoetherianModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Noetherian models of finitely presented graded algebras

Let `A` be a finitely presented graded `R`-algebra. Then there are a subring `R₀ ⊆ R` of finite type
over `ℤ` and a graded `R₀`-algebra `A₀` of finite type with `R ⊗_{R₀} A₀ ≃ A` as graded algebras.

## Main results

* `DCAG.GradedModel.isHomogeneous_ker`: the kernel of a homomorphism of graded rings is homogeneous.

## References

* [Stacks Project, Algebra, Lemma 10.127.8, Tag 05N9](https://stacks.math.columbia.edu/tag/05N9)
* [Stacks Project, Algebra, Lemma 10.127.9, Tag 00QT](https://stacks.math.columbia.edu/tag/00QT)
-/

@[expose] public section

namespace DCAG.GradedModel

universe u v

/-! ### Kernels of graded ring homomorphisms -/

section Ker

variable {ι σ τ A B : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ι → σ) (ℬ : ι → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- The kernel of a homomorphism of graded rings is a homogeneous ideal. -/
theorem isHomogeneous_ker (f : 𝒜 →+*ᵍ ℬ) :
    (RingHom.ker (f : A →+* B)).IsHomogeneous 𝒜 := by
  intro i r hr
  have hr' : f r = 0 := by simpa [RingHom.mem_ker] using hr
  have h0 : f ((DirectSum.decompose 𝒜 r i : A)) = 0 := by
    rw [GradedRingHom.map_directSumDecompose, hr']
    simp
  simpa [RingHom.mem_ker] using h0

end Ker

end DCAG.GradedModel
