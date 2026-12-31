/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/NatIsoMonoEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.NatIso

/-!
# Isomorphic functors preserve the same epimorphisms
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

/-- Isomorphic functors send a morphism to an epimorphism, or not, together. -/
public theorem NatIso.epi_map_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) : Epi (F.map f) ↔ Epi (G.map f) :=
  (MorphismProperty.epimorphisms D).arrow_mk_iso_iff
    (Arrow.isoMk (e.app A) (e.app B) (e.hom.naturality f).symm)

end CategoryTheory

end
