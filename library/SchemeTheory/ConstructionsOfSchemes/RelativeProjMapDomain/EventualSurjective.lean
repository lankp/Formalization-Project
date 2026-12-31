/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/EventualSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom

/-!
# Homomorphisms of graded algebras surjective in all large degrees

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras such that `A_d → B_d` is
surjective for all sufficiently large `d`. Then `ψ` induces a closed immersion `Proj_S(B) ⟶
Proj_S(A)` [Stacks, Tag 07ZI]. The hypothesis is expressed here on sections over affine opens.

## Main definitions

* `EventuallySurjectiveOnAffineSections`: over every affine open of the base, `A_d → B_d` is
  surjective on sections for all sufficiently large `d`.

## References

* [Stacks Project, Tag 07ZI](https://stacks.math.columbia.edu/tag/07ZI)
* [Stacks Project, Tag 07ZK](https://stacks.math.columbia.edu/tag/07ZK)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-! ### The hypothesis on sections -/

/-- Over every affine open of the base, `A_d → B_d` is surjective on sections for all sufficiently
large `d`. -/
def EventuallySurjectiveOnAffineSections (ψ : SheafGradedAlgebraHom A B) : Prop :=
  ∀ U : S.Opens, IsAffineOpen U →
    ∀ᶠ d : ℕ in atTop, Function.Surjective (ψ.sectionPieceHom U d)

variable (ψ : SheafGradedAlgebraHom A B)

/-- If `ψ` is surjective on homogeneous sections of degree `d`, so is the degree-`d` component of
the homomorphism of the rings of sections. -/
theorem surjective_gradedAddHom_of_surjective_sectionPieceHom {U : S.Opens} {d : ℕ}
    (h : Function.Surjective (ψ.sectionPieceHom U d)) :
    Function.Surjective (GradedRingHom.gradedAddHom (ψ.sectionHom U) d) := by
  rintro ⟨_, b, rfl⟩
  obtain ⟨a, rfl⟩ := h b
  exact ⟨⟨_, A.of_mem_grading U a⟩, Subtype.ext (ψ.sectionHom_of U a)⟩

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
