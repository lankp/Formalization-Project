/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompTwistMap/Generic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompFunctoriality.Basic

/-!
# Pulled-back sections read over an open that is only propositionally the inverse image

Every lemma in this file is stated with the scheme, the morphism, the module, the opens and the
section all **variables**, and every identification of two opens is a hypothesis between two
variables, so that each proof is a `subst` followed by the corresponding statement of
`DCAG.AlgebraicGeometry.PullbackUnit` at the reflexive case.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.PullbackUnit

namespace DCAG.AlgebraicGeometry.ProjTwistCompTwistMap

universe u

variable {X Y Z : Scheme.{u}}

/-- **A pulled-back section along an open immersion, written through the identification of
restriction with the inverse image.** The inner factor is the unit of the restriction adjunction,
which on sections is an ordinary restriction map. -/
public theorem pullbackSectionOn_eq_restrictIso (g : X ⟶ Y) [IsOpenImmersion g] (M : Y.Modules)
    (T : Y.Opens) (t : M.val.obj (op T)) :
    pullbackSectionOn g M T t =
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M).val.app (op (g ⁻¹ᵁ T))
        (((Scheme.Modules.restrictAdjunction g).unit.app M).val.app (op T) t) :=
  (congrArg (fun ρ : M ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj M) => ρ.val.app (op T) t)
    (DCAG.AlgebraicGeometry.ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback
      g M)).symm

end DCAG.AlgebraicGeometry.ProjTwistCompTwistMap

end
