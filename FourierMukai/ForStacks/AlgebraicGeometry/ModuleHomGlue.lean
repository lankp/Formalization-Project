/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.TensorSheaf
public import StacksFrontier.AlgebraicGeometry.RelativeProjLeftGradedTensorGlueHom
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleBaseChangeIso

/-!
# The morphism of modules glued over an open cover

Let `f i : Y i ⟶ X` be a cover of a scheme by open immersions and let `M` and `N` be modules on
`X`.  Morphisms `M|_{Y i} ⟶ N|_{Y i}` that agree on the overlaps glue to exactly one morphism
`M ⟶ N`, by AxiomMath's `Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`
([Stacks, Tag 00AN]).  This file names that morphism.

## Main definitions

* `Stacks.AlgebraicGeometry.ModuleHomGlue.glueHom`: the glued morphism.

## Main results

* `Stacks.AlgebraicGeometry.ModuleHomGlue.restrictFunctor_map_glueHom`: its restrictions.
* `Stacks.AlgebraicGeometry.ModuleHomGlue.isIso_glueHom`: it is an isomorphism if its restrictions
  are.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Stacks.AlgebraicGeometry.ModuleHomGlue

variable {X : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
  [∀ i, IsOpenImmersion (f i)] (hf : ⨆ i, (f i).opensRange = ⊤) {M N : X.Modules}
  (ψ : ∀ i, M.restrict (f i) ⟶ N.restrict (f i))
  (hψ : ∀ (i j : ι) (W₁ : (Y i).Opens) (W₂ : (Y j).Opens) (V : X.Opens)
    (h₁ : f i ''ᵁ W₁ = V) (h₂ : f j ''ᵁ W₂ = V),
    localApp (f i) (ψ i) h₁ = localApp (f j) (ψ j) h₂)

include hf hψ in
/-- Morphisms `M|_{Y i} ⟶ N|_{Y i}` that agree on the overlaps of an open cover are the
restrictions of exactly one morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_iSup_opensRange_eq_top :
    ∃! φ : M ⟶ N, ∀ i, (Scheme.Modules.restrictFunctor (f i)).map φ = ψ i :=
  existsUnique_hom_of_restrict_cover f
    (by simpa only [Scheme.Hom.image_top_eq_opensRange] using hf) ψ hψ

/-- The morphism `M ⟶ N` glued from morphisms `M|_{Y i} ⟶ N|_{Y i}` that agree on the overlaps of
an open cover. -/
def glueHom : M ⟶ N :=
  (existsUnique_hom_of_iSup_opensRange_eq_top f hf ψ hψ).exists.choose

/-- The restriction of the glued morphism to `Y i` is the given one. -/
theorem restrictFunctor_map_glueHom (i : ι) :
    (Scheme.Modules.restrictFunctor (f i)).map (glueHom f hf ψ hψ) = ψ i :=
  (existsUnique_hom_of_iSup_opensRange_eq_top f hf ψ hψ).exists.choose_spec i

/-- The glued morphism is an isomorphism if the given ones are. -/
theorem isIso_glueHom (h : ∀ i, IsIso (ψ i)) : IsIso (glueHom f hf ψ hψ) := by
  refine Scheme.Modules.isIso_of_isIso_restrictFunctor_map _ f
    (fun x ↦ (Opens.mem_iSup.mp (hf.ge (Opens.mem_top x))).imp fun _ h ↦ h) fun i ↦ ?_
  rw [restrictFunctor_map_glueHom]
  exact h i

end Stacks.AlgebraicGeometry.ModuleHomGlue
