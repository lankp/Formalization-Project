/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GabberResult/Colimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Colimits of cocones over a connected category

## Main results

* `DCAG.AlgebraicGeometry.CardinalGeneration.colimMap_comp_constPointIso`: for a cocone over a
  connected category, the map from the colimit to the point is the colimit of the maps of the
  cocone.

## References

* [Stacks Project, Tag 077N](https://stacks.math.columbia.edu/tag/077N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.CardinalGeneration

/-- Let `c` be a cocone over a connected category. The colimit of the maps `D ⟶ const c.pt`,
followed by the isomorphism of the colimit of a constant diagram with its value, is the map `colimit
D ⟶ c.pt`. -/
theorem colimMap_comp_constPointIso {J : Type u} [Category.{u} J] [IsConnected J]
    {C : Type*} [Category C] {D : J ⥤ C} [HasColimitsOfShape J C] (c : Cocone D) :
    colimMap c.ι ≫ ((colimit.isColimit _).coconePointUniqueUpToIso
        (isColimitConstCocone J c.pt)).hom = colimit.desc D c := by
  refine colimit.hom_ext fun j ↦ ?_
  have key : colimit.ι ((Functor.const J).obj c.pt) j ≫
      ((colimit.isColimit ((Functor.const J).obj c.pt)).coconePointUniqueUpToIso
        (isColimitConstCocone J c.pt)).hom = 𝟙 c.pt :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _
  simp only [ι_colimMap_assoc, key]
  exact (Category.comp_id _).trans (colimit.ι_desc c j).symm

/-- The composite of a monomorphism with an isomorphism is a monomorphism. -/
theorem mono_of_comp_iso_eq {C : Type*} [Category C] {A B D : C} {f : A ⟶ B} (ε : B ≅ D)
    {g : A ⟶ D} (h : f ≫ ε.hom = g) (hf : Mono f) : Mono g := by
  rw [← h]
  exact @mono_comp _ _ _ _ _ f hf ε.hom inferInstance

/-- A morphism whose composite with an isomorphism is an isomorphism is an isomorphism. -/
theorem isIso_of_comp_iso_eq {C : Type*} [Category C] {A B D : C} {f : A ⟶ B} (ε : B ≅ D)
    {g : A ⟶ D} (h : f ≫ ε.hom = g) (hg : IsIso g) : IsIso f :=
  @IsIso.of_isIso_fac_right _ _ _ _ _ ε.hom f g (Iso.isIso_hom ε) hg h

variable {X : AlgebraicGeometry.Scheme.{u}}

/-- A composite of morphisms of modules acts on sections as the composite. -/
theorem comp_app_apply {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P) (U : X.Opens) (t : Γ(M, U)) :
    (a ≫ b).app U t = b.app U (a.app U t) := by
  simp

end DCAG.AlgebraicGeometry.CardinalGeneration
