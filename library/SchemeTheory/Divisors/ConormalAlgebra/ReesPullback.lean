/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/ReesPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.ConormalAlgebra.Pieces

/-!
# The pullback of the Rees algebra, chart by chart

Let `ℐ` be a quasi-coherent ideal sheaf on a scheme `X` and let `g : Z ⟶ X` be a morphism of
schemes. The pullback `g^*(⨁ₙ ℐⁿ)` of the Rees algebra of `ℐ` is a sheaf of graded algebras on
`Z` by `DCAG.Conormal.gradedPullback`. This file describes it over an affine chart `U` of `X`:
an element of `ℐ(U)ⁿ` gives a degree-`n` section over `g⁻¹U`, and that assignment is additive,
linear over `Γ(X, U)` acting through `g`, compatible with restriction between charts, and turns
multiplication of ideal elements into the graded multiplication and `1` into the graded unit.

On a chart with affine preimage on which the functions surject, the assignment is surjective,
and if moreover the kernel of the map on functions is `ℐ(U)` its kernel is exactly `ℐ(U)ⁿ⁺¹`.

## Main results

* `DCAG.Conormal.pullbackSection_restrict` and `DCAG.Conormal.pullbackSection_smul`: pulling
  a section back commutes with restriction and carries the `Γ(X, U)`-action to the
  `Γ(Z, g⁻¹U)`-action along `g`.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Conormal

/-! ### Pulling a section back commutes with restriction and with scalars -/

section Sections

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (M : X.Modules)

/-- **Pulling a section back is linear over the map on functions.** -/
lemma pullbackSection_smul (U : X.Opens) (r : Γ(X, U)) (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection g M U (g ⁻¹ᵁ U) le_rfl
        ((show X.ringCatSheaf.obj.obj (op U) from r) • a) =
      (show Z.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) from (g.app U).hom r) •
        Scheme.Modules.pullbackSection g M U (g ⁻¹ᵁ U) le_rfl a := by
  rw [pullbackSection_self g M U _, pullbackSection_self g M U a]
  exact DCAG.RingedSpace.pullbackUnit_smul g.toLRSHom.toShHom M (op U) r a

end Sections

end DCAG.Conormal

end
