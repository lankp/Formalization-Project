/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections

/-!
# The graded ring of twisted global sections on `Proj`

Let `S = ⨁_{n ≥ 0} 𝒮 n` be a nonnegatively graded ring and `X = Proj 𝒮`. A homogeneous element of
degree `n` gives a global section of `𝒪_X(n)`, and these form a homomorphism of graded rings

`S ⟶ ⨁_{n ≥ 0} Γ(X, 𝒪_X(n))`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGlobalSections`: The degree-`n` component of the
  graded ring of twisted global sections: the global sections of `𝒪_{Proj 𝒮}(n)`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection`: The global section of `𝒪_{Proj 𝒮}(n)`
  determined by a homogeneous element of degree `n`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSectionHom`: The degree-`n` section map `𝒮 n →
  Γ(Proj 𝒮, 𝒪(n))`, as an additive group homomorphism.

## References

* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DirectSum
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open scoped DCAG.GradedLocalization

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- The degree-`n` component of the graded ring of twisted global sections: the global sections
of `𝒪_{Proj 𝒮}(n)`. -/
abbrev twistGlobalSections (n : ℕ) : Type u :=
  (twistingSheaf 𝒮 (n : ℤ)).val.obj (op ⊤)

/-- The global section of `𝒪_{Proj 𝒮}(n)` determined by a homogeneous element of degree `n`. -/
noncomputable def degreeSection (n : ℕ) (a : 𝒮 n) : twistGlobalSections 𝒮 n :=
  degreeZeroToGlobalSections 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ))
    ⟨a.1, by simp [twistGrading, integerGrading, homogeneousSubmodule]⟩

/-! ### The graded-monoid laws -/

/-- The degree-`n` section map `𝒮 n → Γ(Proj 𝒮, 𝒪(n))`, as an additive group homomorphism. -/
noncomputable def degreeSectionHom (n : ℕ) : 𝒮 n →+ twistGlobalSections 𝒮 n where
  toFun := degreeSection 𝒮 n
  map_zero' := map_zero (degreeZeroToGlobalSections 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)))
  map_add' a b := map_add (degreeZeroToGlobalSections 𝒮 (twistGrading (S := S) 𝒮 (n : ℤ)))
    ⟨a.1, by simp [twistGrading, integerGrading, homogeneousSubmodule]⟩
    ⟨b.1, by simp [twistGrading, integerGrading, homogeneousSubmodule]⟩

/-- `degreeSectionHom 𝒮 n` sends `a : 𝒮 n` to the degree-`n` section `degreeSection 𝒮 n a`. -/
@[simp] theorem degreeSectionHom_apply (n : ℕ) (a : 𝒮 n) :
    degreeSectionHom 𝒮 n a = degreeSection 𝒮 n a := rfl

end AlgebraicGeometry.ProjectiveSpectrum.Proj
