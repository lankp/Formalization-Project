/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/VeroneseGrading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# The action of the natural numbers on the integers

`DCAG.Veronese.instVAddNatInt`: `ℕ` acts on `ℤ` by addition. The grading of a `ℤ`-graded module over
an `ℕ`-graded ring uses this action.

## References

* [Stacks Project, Tag 00JL](https://stacks.math.columbia.edu/tag/00JL)
* [Stacks Project, Tag 0B5J](https://stacks.math.columbia.edu/tag/0B5J)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public section

open DirectSum

namespace DCAG.Veronese

variable {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

section Module

/-- A non-negative ring degree acts on an integer module degree by addition. -/
instance instVAddNatInt : VAdd ℕ ℤ where
  vadd n i := (n : ℤ) + i

/-- The action of `n : ℕ` on `i : ℤ` is `n + i`. -/
@[simp]
theorem natVAddInt_def (n : ℕ) (i : ℤ) : n +ᵥ i = (n : ℤ) + i := rfl

end Module

/-! ## Localizations of degree zero -/

/-- The degree-zero localization `S₍f₎` acts on the localization `T_f` of an `S`-module `T`,
through the embedding `S₍f₎ ↪ S_f`. -/
local instance awayModule {M : Type*} [AddCommGroup M] [Module A M] (f : A) :
    Module (HomogeneousLocalization.Away 𝒜 f) (LocalizedModule.Away (R := A) f M) :=
  Module.compHom _ (algebraMap (HomogeneousLocalization.Away 𝒜 f) (Localization.Away f))

end DCAG.Veronese
