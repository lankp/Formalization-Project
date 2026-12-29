/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjStandardOpenScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections

/-!
# The scalar action in the standard-open description of an associated module sheaf

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring, `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `A`-module and `f ∈ 𝒜 d`
homogeneous of positive degree. The sections of the associated sheaf `M̃` over the standard open
`D₊(f)` are the degree-zero localization `M₍f₎`, by
`AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv`, and that
identification is linear over the degree-zero localization `A₍f₎` of the ring. On the underlying
elements of `M_f`, the action of `A₍f₎` is multiplication by the fraction `r.val ∈ A_f`:

  `(φ (awayToSection f r • s)).val = r.val • (φ s).val`.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.coe_associatedModuleSheafStandardOpenEquiv_smul`:
  the standard-open identification `Γ(D₊(f), M̃) = M₍f₎` carries the action of
  `Γ(P, D₊(f))` through `Proj.awayToSection` to multiplication by the fraction.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv_degree_indep`:
  the standard-open identification depends only on the standard open, not on the degree in
  which the element cutting it out is homogeneous.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u v w t

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The grading action used for a naturally graded ring acting on an integer-graded module. -/
local instance : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [DirectSum.Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- The standard-open identification is a two-sided inverse of the comparison
`M₍f₎ → Γ(D₊(f), M̃)`: applying the comparison to it returns the section. -/
theorem degreeZeroToSection_associatedModuleSheafStandardOpenEquiv {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (s : (associatedModuleSheaf 𝒜 𝒨).val.obj (op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    degreeZeroToSection 𝒜 𝒨 f (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd s) = s :=
  (LinearEquiv.ofBijective (degreeZeroToSection 𝒜 𝒨 f)
    ⟨degreeZeroToSection_injective 𝒜 𝒨 hf hd,
      degreeZeroToSection_surjective 𝒜 𝒨 hf hd⟩).apply_symm_apply s

end AlgebraicGeometry.ProjectiveSpectrum.Proj

end
