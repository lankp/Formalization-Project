/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesComap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesAlgebraicSpace

/-!
# Base change of the functor of quadruples along a comparison of restriction data

Let `g : X' ⟶ X` be a morphism of presheaves on the big fppf site, `ρ` a restriction datum of
Stacks 084A over `X` (the restrictions `f^*𝒜` of a graded algebra to the scheme points of `X`
together with the comparisons along morphisms of test objects) and `ρ'` one over `X'`.  A
*comparison along `g`* identifies the algebra of `ρ'` at a scheme point `f` of `X'` with the
algebra of `ρ` at `g ∘ f`, compatibly with the comparisons of the two data.  This is what Stacks
085C produces for `ρ'` the datum of `g^*𝒜`: the identification `(g ∘ f')^*𝒜 = (f')^*(g^*𝒜)`.

Given such a comparison, this file constructs the morphism `F' ⟶ F` of the functors of quadruples
sending the class of `(d, f', ℒ, ψ)` to the class of `(d, g ∘ f', ℒ, ψ)`, and proves that the
square it forms with `g` and the two projections is cartesian: `F' = X' ×_X F`.  This is the proof
of Stacks 085C: a bijection `F'(T) ≅ X'(T) ×_{X(T)} F(T)` on quasi-compact test objects, natural in
`T`, and extended through the limit over the quasi-compact opens.

## References

* [Stacks Project, Tag 085C](https://stacks.math.columbia.edu/tag/085C)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S S' T : Scheme.{u}} (g : S' ⟶ S)
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}

/-- Transport along equal unital homomorphisms agrees. -/
theorem F.algebraTransport_congr {Φ Ψ : SheafOfModules.GradedAlgebra.UnitalHom A B} (e : Φ = Ψ)
    (hΦ : ∀ n : ℤ, IsIso (Φ.app n)) (hΨ : ∀ n : ℤ, IsIso (Ψ.app n)) (ξ : F B T) :
    F.algebraTransport Φ hΦ ξ = F.algebraTransport Ψ hΨ ξ := by
  subst e
  rfl

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
