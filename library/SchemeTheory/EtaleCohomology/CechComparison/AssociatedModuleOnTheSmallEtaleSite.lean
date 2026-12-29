/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/AssociatedModuleOnTheSmallEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleEtaleSheafPullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The associated module of a quasi-coherent sheaf on the small étale site

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module. On the small étale site
`AlgebraicGeometry.Scheme.Etale` of `S`, the presheaf `Fᵃ : T ↦ Γ(T, f⁺ F)` of
[Stacks, Tag 03OG] is a sheaf of modules over the structure sheaf `𝒪`, the sheaf of global
functions. Its cohomology is the right-hand side of [Stacks, Tag 03P2] in the case
`𝒞 = S_étale`.

## Main results

* `CategoryTheory.Functor.isContinuous_of_le`: continuity of a functor of sites is preserved
  when the topology on the target is replaced by a coarser one.
* `AlgebraicGeometry.Scheme.Etale.forget_isContinuous_fpqcOver`: the forgetful functor from the
  small étale site of `S` to the schemes over `S` is continuous for the localized fpqc
  topology.

## References

* [Stacks Project, Tag 03OG](https://stacks.math.columbia.edu/tag/03OG)
* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

universe v₁ v₂ u₁ u₂ u

namespace CategoryTheory.Functor

/-- Continuity of a functor of sites is preserved when the topology on the target is replaced
by a coarser one. -/
public theorem isContinuous_of_le {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (F : C ⥤ D) (J : GrothendieckTopology C)
    {K K' : GrothendieckTopology D} [F.IsContinuous J K'] (hK : K' ≤ K) :
    F.IsContinuous J K :=
  ⟨fun G ↦ Functor.IsContinuous.op_comp_isSheaf_of_types (F := F) (J := J) (K := K')
    ⟨G.obj, Presheaf.IsSheaf.of_le hK G.2⟩⟩

end CategoryTheory.Functor

namespace AlgebraicGeometry

/-- The forgetful functor from the small étale site of `S` to the schemes over `S` is
continuous for the localized fpqc topology. -/
public instance Scheme.Etale.forget_isContinuous_fpqcOver (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous (Scheme.smallEtaleTopology S)
      (Scheme.fpqcTopology.{u}.over S) :=
  letI := Scheme.Etale.forget_isContinuous S
  CategoryTheory.Functor.isContinuous_of_le _ _
    (DCAG.Sites.over_mono DCAG.Sites.etaleTopology_le_fpqcTopology S)

end AlgebraicGeometry
