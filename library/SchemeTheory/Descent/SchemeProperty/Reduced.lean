/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SchemeProperty/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

/-!
# Reducedness descends along flat surjective morphisms

## Main results

* `AlgebraicGeometry.isReduced_of_flat_of_surjective`: the target of a flat surjective morphism with
  reduced source is reduced.

## References

* [Stacks Project, Tag 06QM](https://stacks.math.columbia.edu/tag/06QM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The target of a flat surjective morphism of schemes with reduced source is reduced. See also
[SGA, 3 VIB 2.1.2]. -/
@[stacks 06QM]
lemma isReduced_of_flat_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [Surjective f] [IsReduced X] : IsReduced Y := by
  refine @isReduced_of_isReduced_stalk Y (fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := f.surjective y
  have hff : (f.stalkMap x).hom.FaithfullyFlat := by
    let : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    have : Module.Flat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) :=
      Flat.stalkMap f x
    have : IsLocalHom
        (algebraMap (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact hff.isReduced

end AlgebraicGeometry
