/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/PreservesInterior.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications

/-!
# Interior-preserving morphisms of compactifications

Let `X` be a scheme over `S`, with compactifications `X ⟶ j.space` and `X ⟶ k.space`.  A morphism
`g : j ⟶ k` preserves the interior when the inverse image of the image of `X` in `k.space` is the
image of `X` in `j.space`.

## Main definitions

* `AlgebraicGeometry.CompactificationOf.PreservesInterior`: the condition above.

## Main results

* `AlgebraicGeometry.CompactificationOf.preservesInterior_of_denseRange`: over a Noetherian base, a
  morphism out of a compactification with dense interior preserves the interior.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.CompactificationOf

variable {S : Scheme.{u}} {X : Over S}

/-- The ambient scheme of a compactification over a quasi-compact base is quasi-compact. -/
instance compactSpace [CompactSpace S] (j : CompactificationOf X) : CompactSpace j.space :=
  QuasiCompact.compactSpace_of_compactSpace j.toBase

/-- The ambient scheme of a compactification over a quasi-separated base is quasi-separated. -/
instance quasiSeparatedSpace [QuasiSeparatedSpace S] (j : CompactificationOf X) :
    QuasiSeparatedSpace j.space :=
  quasiSeparatedSpace_of_quasiSeparated j.toBase

/-- A morphism of compactifications **preserves the interior** when the inverse image of the
interior of the target is the interior of the source. -/
def PreservesInterior {j k : CompactificationOf X} (g : j ⟶ k) : Prop :=
  (CompactificationOf.Hom.map g).base ⁻¹' Set.range k.immersion.base =
    Set.range j.immersion.base

/-- **A morphism out of a compactification with dense interior preserves the interior**, over a
Noetherian base: [Stacks, Tag 0ATU], part (c). -/
theorem preservesInterior_of_denseRange [IsNoetherian S] {j k : CompactificationOf X}
    (g : j ⟶ k) (hj : DenseRange j.immersion.base) : PreservesInterior g := by
  have : IsNoetherian j.space :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian j.toBase }
  have : NoetherianSpace X.left :=
    j.immersion.isOpenEmbedding.isInducing.noetherianSpace
  exact preimage_range_immersion_eq
    { S := S, X := X, isQuasiCompact := inferInstance, isQuasiSeparated := inferInstance,
      exists_quasiCompact_compactification := ⟨j, inferInstance⟩ } j k g hj

end AlgebraicGeometry.CompactificationOf

end
