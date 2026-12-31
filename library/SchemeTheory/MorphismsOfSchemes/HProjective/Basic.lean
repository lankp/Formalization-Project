/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# H-quasi-projective morphisms

A morphism is H-quasi-projective if it factors through a quasi-compact immersion into a projective
space over the base.

## Main definitions

* `AlgebraicGeometry.IsHQuasiProjective`: H-quasi-projective morphisms.

## Main results

* `DCAG.HProjective.isSeparated_over`: projective space is separated over its base.
* `AlgebraicGeometry.IsProjectiveMorphism.isHQuasiProjective_comp`: a quasi-compact composite of an
  immersion and an H-projective morphism is H-quasi-projective.

## References

* [Stacks Project, Tag 01MC](https://stacks.math.columbia.edu/tag/01MC)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.HProjective

/-- Projective space over the integers is separated. -/
instance isSeparated_projectiveSpaceAtUniverse (n : ℕ) :
    Scheme.IsSeparated (projectiveSpaceAtUniverse.{u} n) := by
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact inferInstanceAs (Scheme.IsSeparated
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))

/-- The structure morphism of `ℙⁿ_S` is the first projection of the fibre product. -/
theorem over_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    (projectiveSpaceOver n S ↘ S) =
      pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  rfl

/-- Projective space is separated over its base. -/
@[stacks 01NH "separated"]
instance isSeparated_over (n : ℕ) (S : Scheme.{u}) :
    IsSeparated (projectiveSpaceOver n S ↘ S) :=
  inferInstanceAs (IsSeparated (pullback.fst (terminal.from S)
    (terminal.from (projectiveSpaceAtUniverse.{u} n))))

end DCAG.HProjective

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A morphism `f : X ⟶ S` is H-quasi-projective if there is a quasi-compact immersion of `X` into
some projective space `ℙⁿ_S` over `S`. -/
@[stacks 01VW "H-quasi-projective"]
def IsHQuasiProjective (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpaceOver n S),
    IsImmersion i ∧ QuasiCompact i ∧ i ≫ (projectiveSpaceOver n S ↘ S) = f

/-- The structure morphism of `ℙⁿ_S` is H-projective. -/
theorem isProjectiveMorphism_projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) :
    IsProjectiveMorphism (projectiveSpaceOver n S ↘ S) :=
  ⟨n, 𝟙 _, inferInstance, Category.id_comp _⟩

namespace IsProjectiveMorphism

/-- The composite of a closed immersion and an H-projective morphism is H-projective. -/
theorem comp_isClosedImmersion {P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] {p : P ⟶ S}
    (hp : IsProjectiveMorphism p) : IsProjectiveMorphism (i ≫ p) := by
  obtain ⟨n, j, hj, hjp⟩ := hp
  exact ⟨n, i ≫ j, inferInstance, by rw [Category.assoc, hjp]⟩

/-- The composite of an immersion and an H-projective morphism is H-quasi-projective if it is
quasi-compact. -/
theorem isHQuasiProjective_comp {X' : Scheme.{u}} (j : X ⟶ X') [IsImmersion j] {p : X' ⟶ S}
    (hp : IsProjectiveMorphism p) (hqc : QuasiCompact (j ≫ p)) : IsHQuasiProjective (j ≫ p) := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  rw [← Category.assoc] at hqc ⊢
  exact ⟨n, j ≫ i, inferInstance, QuasiCompact.of_comp _ (projectiveSpaceOver n S ↘ S), rfl⟩

end IsProjectiveMorphism

end AlgebraicGeometry
