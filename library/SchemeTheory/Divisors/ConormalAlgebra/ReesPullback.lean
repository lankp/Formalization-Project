/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/ReesPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback

/-!
# Pullback of sections

## Main results

* `DCAG.Conormal.pullbackSection_smul`: the pullback of sections is semilinear along `g : Z ⟶ X`.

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

/-- Pulling a section back is linear over the map on functions. -/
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
