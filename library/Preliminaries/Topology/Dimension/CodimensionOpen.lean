/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/CodimensionOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sets.Closeds
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The trace of an irreducible closed subset on an open subset

## Main definitions

* `TopologicalSpace.IrreducibleCloseds.comapOpenEmbedding`: the preimage of an irreducible closed
  subset under an open embedding whose image meets it.
* `TopologicalSpace.IrreducibleCloseds.restrictOpen`: the irreducible closed subset `Y ∩ U` of an
  open subspace `U` that meets `Y`.

## References

* [Stacks Project, Tag 02I4](https://stacks.math.columbia.edu/tag/02I4)
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologicalSpace.IrreducibleCloseds

variable {X : Type*} [TopologicalSpace X] {U : Set X}

section OpenEmbedding

variable {W : Type*} [TopologicalSpace W] {f : W → X}

/-- The preimage `f ⁻¹' Y` of an irreducible closed subset `Y` under an open embedding `f` whose
image meets `Y`. -/
def comapOpenEmbedding (Y : IrreducibleCloseds X) (hf : IsOpenEmbedding f)
    (h : (f ⁻¹' (Y : Set X)).Nonempty) : IrreducibleCloseds W where
  carrier := f ⁻¹' (Y : Set X)
  isIrreducible' := ⟨h, Y.isIrreducible.isPreirreducible.preimage hf⟩
  isClosed' := Y.isClosed.preimage hf.continuous

/-- The underlying set of `Y.comapOpenEmbedding hf h` is the preimage `f ⁻¹' Y`. -/
@[simp]
lemma coe_comapOpenEmbedding (Y : IrreducibleCloseds X) (hf : IsOpenEmbedding f)
    (h : (f ⁻¹' (Y : Set X)).Nonempty) :
    (Y.comapOpenEmbedding hf h : Set W) = f ⁻¹' (Y : Set X) :=
  rfl

end OpenEmbedding

omit [TopologicalSpace X] in
/-- If `Y ∩ U` is nonempty, so is the trace of `Y` on the subspace `U`. -/
lemma nonempty_preimage_val_of_inter_nonempty {Y : Set X}
    (h : (Y ∩ U).Nonempty) : (Subtype.val ⁻¹' Y : Set U).Nonempty :=
  let ⟨_, hxY, hxU⟩ := h; ⟨⟨_, hxU⟩, hxY⟩

/-- For `Y` irreducible closed and `U` open with `Y ∩ U` nonempty, the intersection `Y ∩ U` as an
irreducible closed subset of `U`. -/
@[ega "0 2.1.6"]
def restrictOpen (Y : IrreducibleCloseds X) (hU : IsOpen U)
    (h : ((Y : Set X) ∩ U).Nonempty) : IrreducibleCloseds U :=
  Y.comapOpenEmbedding hU.isOpenEmbedding_subtypeVal
    (nonempty_preimage_val_of_inter_nonempty h)

/-- The underlying set of `Y.restrictOpen hU h` is the preimage `Subtype.val ⁻¹' Y` in `U`. -/
@[simp]
lemma coe_restrictOpen (Y : IrreducibleCloseds X) (hU : IsOpen U)
    (h : ((Y : Set X) ∩ U).Nonempty) :
    (Y.restrictOpen hU h : Set U) = Subtype.val ⁻¹' (Y : Set X) :=
  rfl

end TopologicalSpace.IrreducibleCloseds
