/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/AssociatedModuleOnCoarserTopologies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.FpqcTopology.QuasicoherentFpqcSheaf
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The associated module of a quasi-coherent sheaf on a site coarser than the fpqc site

Let `S` be a scheme and `F` a quasi-coherent `𝒪_S`-module.  [Stacks, Tag 03OG] builds the sheaf
of modules `Fᵃ` on the big fpqc site of `S`, whose sections over `f : T ⟶ S` are `Γ(T, f⁺ F)`.
The presheaf underlying `Fᵃ`, and its module structure over the presheaf `𝒪` of global
functions, mention no topology at all: they are
`DCAG.Sites.associatedModulePresheaf S F (𝟭 (Over S))`.  So `Fᵃ` is a sheaf on any site of
schemes over `S` whose coverings are fpqc coverings, with the same sections and the same
restriction maps and no sheafification.

This file records that transport in the two forms it is needed in.  The first is restriction
along a functor `toOver : C ⥤ Over S` presenting a site of schemes over `S`, continuous for the
fpqc topology; this is the form that applies to the *chosen* big `τ`-sites of `S` and to the
small étale site, none of which is the full slice `Over S`, and which are the sites carrying
the cohomology of [Stacks, Tag 03P2].  The second is the special case of the full slice itself
equipped with a topology coarser than the fpqc one.

## Main results

* `DCAG.EtaleCohomology.isSheaf_associatedPresheaf_of_le`: the same for the localisation at
  `S` of a topology coarser than the fpqc topology.

## Implementation notes

The continuous form is `CategoryTheory.Functor.op_comp_isSheaf_of_isSheaf`, which holds for an
arbitrary coefficient category, applied to the fpqc sheaf conditions of [Stacks, Tag 03OG].  The
coarsening form is `CategoryTheory.Presheaf.IsSheaf.of_le` together with
`DCAG.Sites.over_mono`, the monotonicity of localisation; its hypothesis is
`J ≤ Scheme.fpqcTopology` for a topology `J` on all of `Scheme.{u}`, which is the shape in which
the library's other "one statement, five topologies" results take it, so that each of the five
is recovered by supplying the corresponding comparison
(`AlgebraicGeometry.Scheme.zariskiTopology_le_fpqcTopology` and its four companions).

No `@[stacks]` attribute is attached.  The content being transported is the sheaf condition of
[Stacks, Tag 03OG], and neither that tag nor [Stacks, Tag 03DT] is a statement about restricting
to a coarser site.

## References

* [Stacks Project, Tag 03OG](https://stacks.math.columbia.edu/tag/03OG)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]

/-! ### The full slice at a topology coarser than the fpqc topology -/

section Coarser

variable {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.fpqcTopology.{u})

include hJ

/-- The presheaf `Fᵃ : (f : T ⟶ S) ↦ Γ(T, f⁺ F)` of [Stacks, Tag 03OG] satisfies the sheaf
condition for the localisation at `S` of any topology coarser than the fpqc topology. -/
public theorem isSheaf_associatedPresheaf_of_le :
    Presheaf.IsSheaf (J.over S) (DCAG.Sites.associatedPresheaf S F (𝟭 (Over S))) :=
  (isSheaf_fpqcAssociatedPresheafOfModules S F).of_le (DCAG.Sites.over_mono hJ S)

end Coarser

end DCAG.EtaleCohomology

end
