/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SquareZeroLiftStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedBasis
public import Preliminaries.DividedPowerAlgebra.TateResolution.BaseRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.DividedPowerTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableLift

/-! # The comparison map of the square-zero lift, stage by stage and degree by degree

`StacksFrontier/RingTheory/DividedPowers/TateResolution/SquareZeroLiftData.lean` builds the algebra
`B` lifting a graded divided power polynomial algebra `A` along a surjection `q : R' → R`, as the
colimit of an `ω`-tower, and the comparison map `π : B → A`, and proves `π` surjective. This file
refines that surjectivity in two directions at once, which is what the construction of the lifted
differential needs.

The lifted differential is built by induction along the tower: extending it across the step from
the `n`-th stage to the next requires a prescribed value for each variable of degree `n + 1`,
namely an element of the `n`-th stage, homogeneous of degree `n`, lifting the differential of that
variable. Such an element exists because `π` restricted to the `n`-th stage is already onto the
degree-`n` part `𝒜 n` of `A` — variables of degree greater than `n` cannot occur in a monomial of
degree `n`, so nothing beyond the `n`-th stage is needed.

## Implementation notes

That `π` restricted to the `n`-th stage is onto `𝒜 n` is proved from the monomial basis of
`library/Preliminaries/DividedPowerAlgebra/TateResolution/GradedBasis.lean`. An element of `𝒜 n`
expands as a combination of divided power monomials of weight `n`, and every variable in the
support of such a monomial has degree at most `n`; the divided powers of a variable of degree at
most `n` lie in the range of the `n`-th stage, because the variable itself is adjoined at the
stage of its degree and the transition morphisms of the tower preserve divided powers. The range
being a subring, the whole combination lies in it. The degree is then arranged afterwards, by
taking the degree-`n` component of any preimage: the comparison map preserves degrees, so it
carries that component to the degree-`n` component of the original, which is the original.

The divided powers of a variable of *odd* degree need no transport: the `k`-th divided power of
such a variable is its `k`-th power, which is in the range because the range is a subring.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

section Homogeneous

variable {R₁ : Type*} {R₂ : Type*} {A₁ : Type*} {A₂ : Type*}
  [CommRing R₁] [CommRing R₂] [Ring A₁] [Ring A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
  (𝒜₁ : ℕ → Submodule R₁ A₁) [GradedAlgebra 𝒜₁] (𝒜₂ : ℕ → Submodule R₂ A₂) [GradedAlgebra 𝒜₂]

/-- A degree-preserving ring homomorphism commutes with taking a homogeneous component. The two
gradings may be over different ground rings: only additivity of the map is used. -/
public theorem gradedPart_ringHom (φ : A₁ →+* A₂)
    (hφ : ∀ (m : ℕ) (b : A₁), b ∈ 𝒜₁ m → φ b ∈ 𝒜₂ m) (b : A₁) (m : ℕ) :
    gradedPart 𝒜₂ (φ b) m = φ (gradedPart 𝒜₁ b m) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜₁ with
  | zero => rw [map_zero, gradedPart_zero, gradedPart_zero, map_zero]
  | @homogeneous i b =>
      rcases eq_or_ne i m with rfl | him
      · rw [gradedPart_of_mem_same 𝒜₁ b.2, gradedPart_of_mem_same 𝒜₂ (hφ i b b.2)]
      · rw [gradedPart_of_mem_ne 𝒜₁ b.2 him, gradedPart_of_mem_ne 𝒜₂ (hφ i b b.2) him, map_zero]
  | add b c hb hc => rw [map_add, gradedPart_add, gradedPart_add, hb, hc, map_add]

end Homogeneous

end DividedPowers.TateResolution

end
