/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/
AssociatedModuleOnTheSmallEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleEtaleSheafPullback

/-!
# The small étale site and the fpqc topology

## Main results

* `CategoryTheory.Functor.isContinuous_of_le`: continuity for a finer topology on the target.
* `AlgebraicGeometry.Scheme.Etale.forget_isContinuous_fpqcOver`: the functor from the small étale
  site of `S` to all `S`-schemes with the fpqc topology is continuous.

## References

* [Stacks Project, Tag 03O4](https://stacks.math.columbia.edu/tag/03O4)
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

/-- A functor that is continuous for a topology on the target is continuous for every finer one. -/
theorem isContinuous_of_le {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (J : GrothendieckTopology C)
    {K K' : GrothendieckTopology D} [F.IsContinuous J K'] (hK : K' ≤ K) :
    F.IsContinuous J K :=
  ⟨fun G ↦ Functor.IsContinuous.op_comp_isSheaf_of_types (F := F) (J := J) (K := K')
    ⟨G.obj, Presheaf.IsSheaf.of_le hK G.2⟩⟩

end CategoryTheory.Functor

namespace AlgebraicGeometry

/-- The functor from the small étale site of `S` to all `S`-schemes with the fpqc topology is
continuous. -/
instance Scheme.Etale.forget_isContinuous_fpqcOver (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous (Scheme.smallEtaleTopology S)
      (Scheme.fpqcTopology.{u}.over S) :=
  have := Scheme.Etale.forget_isContinuous S
  CategoryTheory.Functor.isContinuous_of_le _ _
    (GrothendieckTopology.over_mono DCAG.Sites.etaleTopology_le_fpqcTopology S)

end AlgebraicGeometry
