/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/AffineTwistSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The grading of a symmetric algebra

Let `A` be a commutative ring and `M` an `A`-module. The projective bundle of `M̃` over `Spec A` is
the `Proj` of `Sym_A(M)`, graded by the symmetric powers.

## Main definitions

* `SymmetricAlgebra.grading`: the grading of `Sym_A(M)` by symmetric powers.
* `SymmetricAlgebra.toGradingOne`: the map from `M` to the part of degree one.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace SymmetricAlgebra

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The grading of `Sym_A(M)` by its symmetric powers. -/
@[ega "II 1.7.1"]
abbrev grading (n : ℕ) : Submodule A (SymmetricAlgebra A M) :=
  SymPow.symmetricPower n A M

/-- The map from `M` to the part `Sym¹_A(M)` of degree one of the symmetric algebra. -/
def toGradingOne : M →ₗ[A] grading A M 1 :=
  (ι A M).codRestrict _ fun m ↦
    show ι A M m ∈ SymPow.symmetricPower 1 A M by
      rw [SymPow.symmetricPower, pow_one]
      exact LinearMap.mem_range_self _ m

/-- The map `toGradingOne` followed by the inclusion of the part of degree one is `ι`. -/
@[simp] theorem coe_toGradingOne (m : M) :
    (toGradingOne A M m : SymmetricAlgebra A M) = ι A M m := rfl

end SymmetricAlgebra

end
