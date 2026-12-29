/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Dimension/DimensionFunctionObstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference

/-!
# The obstruction to a global dimension function as a Čech class

Let `X` be a locally Noetherian sober topological space. Tag 02IC produces, around every point, an
open neighbourhood carrying a dimension function; tag 02IB says two dimension functions on such a
space differ by a locally constant function. So for a cover `U : I → Opens X` together with
dimension functions `δ i` on the members, the differences `δ i - δ j` are locally constant on
`U i ∩ U j`, i.e. they form a Čech `1`-cocycle valued in the constant sheaf `ℤ`. This file proves
that a *global* dimension function on `X` exists precisely when the class of that cocycle vanishes
in `Ȟ¹`, and that on a catenary space such a cover always exists. These are the Čech half of the
remark 02ID; `StacksFrontier.Topology.Dimension.DimensionFunctionObstructionCohomology` carries the
class into sheaf cohomology `H¹(X, ℤ)` and states the remark itself.

The Čech complex is the one of tag 01FJ (`CechCochains.Cochain`, `CechCochains.cechD`), which is
defined for an arbitrary abelian presheaf on a space. Its first cohomology group
`CechCochains.CechH1` is defined here as `ker d¹ / im d⁰`, using 01FJ's `cechD_cechD`; tag 01EU
only provides the proposition `CechH1IsZero` asserting `ker d¹ ⊆ im d⁰`.

## Implementation notes

The group here is *Čech* cohomology of a chosen cover, with coefficients
`locallyConstantIntPresheaf`, the presheaf of locally constant `ℤ`-valued functions. The passage to
sheaf cohomology `H¹(X, ℤ)` of the constant sheaf is in
`StacksFrontier.Topology.Dimension.DimensionFunctionObstructionCohomology`: the comparison
`Ȟ¹(𝒰, ℱ) → H¹(X, ℱ)` is injective, and `TopCat.constantSheafIsoLocallyConstantInt` identifies the
coefficients with the constant sheaf `ℤ`.
-/

@[expose] public section

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-! ## Immediate specializations and dimension functions on open subspaces -/

/-- An immediate specialization is carried to an immediate specialization by an open embedding: an
intermediate point of the images lies in the (open) range, hence is the image of an intermediate
point. -/
theorem IsImmediateSpecialization.map_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsOpenEmbedding f) {y₁ y₂ : Y}
    (h : IsImmediateSpecialization y₁ y₂) : IsImmediateSpecialization (f y₁) (f y₂) := by
  obtain ⟨hspec, hne, hmid⟩ := h
  refine ⟨hf.isInducing.specializes_iff.mpr hspec, fun he => hne (hf.injective he), ?_⟩
  intro z hz₁ hz₂
  obtain ⟨y₃, rfl⟩ : z ∈ Set.range f :=
    hz₂.mem_open hf.isOpen_range (Set.mem_range_self _)
  rcases hmid y₃ (hf.isInducing.specializes_iff.mp hz₁)
    (hf.isInducing.specializes_iff.mp hz₂) with h | h
  · exact Or.inl (congrArg f h)
  · exact Or.inr (congrArg f h)

/-- An immediate specialization of `X` whose closed point lies in an open `V` is an immediate
specialization of the subspace `V`. Its generic point lies in `V` automatically, an open set being
stable under generization. -/
theorem IsImmediateSpecialization.subtype_of_isOpen {V : Set X} (hV : IsOpen V) {x y : X}
    (h : IsImmediateSpecialization x y) (hy : y ∈ V) :
    IsImmediateSpecialization (⟨x, h.1.mem_open hV hy⟩ : V) ⟨y, hy⟩ := by
  obtain ⟨hspec, hne, hmid⟩ := h
  refine ⟨Topology.IsInducing.subtypeVal.specializes_iff.mp hspec,
    fun he => hne (congrArg Subtype.val he), ?_⟩
  intro z hz₁ hz₂
  rcases hmid z.1 (Topology.IsInducing.subtypeVal.specializes_iff.mpr hz₁)
    (Topology.IsInducing.subtypeVal.specializes_iff.mpr hz₂) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- A dimension function pulls back along an open embedding. Both defining properties transfer
because an open embedding reflects specializations and preserves immediateness. -/
def DimensionFunction.comp {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsOpenEmbedding f) (d : DimensionFunction X) : DimensionFunction Y where
  toFun := d ∘ f
  strictAnti_specializes := by
    intro _ _ h hne
    exact d.strictAnti_specializes (hf.isInducing.specializes_iff.mpr h) fun he =>
      hne (hf.injective he)
  step_immediate := by
    intro _ _ h
    exact d.step_immediate (h.map_of_isOpenEmbedding hf)

/-- The pulled-back dimension function `d.comp hf` is `d ∘ f`. -/
@[simp]
theorem DimensionFunction.comp_apply {Y : Type*} [TopologicalSpace Y] {f : Y → X}
    (hf : Topology.IsOpenEmbedding f) (d : DimensionFunction X) (y : Y) :
    d.comp hf y = d (f y) := rfl

end TopologicalSpace

