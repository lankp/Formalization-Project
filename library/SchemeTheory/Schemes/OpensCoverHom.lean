/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/OpensCoverHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Topology.Sets.OpenCover
public import Preliminaries.Tags.StacksAttribute

/-!
# Gluing morphisms along an open cover

Mathlib's `AlgebraicGeometry.Scheme.Cover.glueMorphisms` asks for agreement on the fibre products of
the members of the cover. Here the members are opens and the agreement is on their intersections.

## Main results

* `AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- Let opens `W a` cover `T`.  Morphisms `g a : W a ⟶ Z` that agree on the intersections
`W a ⊓ W b` are the restrictions of a unique morphism `T ⟶ Z`. -/
theorem existsUnique_hom_of_opens_cover {T Z : Scheme.{u}} {s : Type*} (W : s → T.Opens)
    (hW : ∀ x : T, ∃ a, x ∈ W a) (g : ∀ a, (W a).toScheme ⟶ Z)
    (hg : ∀ a b, T.homOfLE (inf_le_left : W a ⊓ W b ≤ W a) ≫ g a =
      T.homOfLE (inf_le_right : W a ⊓ W b ≤ W b) ≫ g b) :
    ∃! f : T ⟶ Z, ∀ a, (W a).ι ≫ f = g a := by
  have hcov : IsOpenCover W :=
    top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr (hW x)
  let 𝒰 : T.OpenCover := T.openCoverOfIsOpenCover W hcov
  refine ⟨𝒰.glueMorphisms g ?_, fun a ↦ 𝒰.ι_glueMorphisms g _ a,
    fun f' hf' ↦ 𝒰.hom_ext _ _ fun a ↦ (hf' a).trans (𝒰.ι_glueMorphisms g _ a).symm⟩
  intro a b
  change pullback.fst (W a).ι (W b).ι ≫ g a = pullback.snd (W a).ι (W b).ι ≫ g b
  rw [← cancel_epi (isPullback_opens_inf (W a) (W b)).isoPullback.hom, ← Category.assoc,
    ← Category.assoc, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  exact hg a b

end AlgebraicGeometry.Scheme
