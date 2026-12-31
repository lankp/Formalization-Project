/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EilenbergWatts/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Natural transformations of cocontinuous functors on modules

## Main definitions

* `DCAG.EilenbergWatts.freeCover`: the canonical epimorphism onto a module from a coproduct of
  copies of the ring.

## Main results

* `DCAG.EilenbergWatts.isIso_app_of_isColimit`: a natural transformation of functors preserving a
  colimit that is invertible on the diagram is invertible at the colimit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct

universe u

namespace DCAG.EilenbergWatts

/-- A natural transformation between two functors preserving a colimit is an isomorphism at the
colimit if it is one at every object of the diagram. -/
theorem isIso_app_of_isColimit {C D : Type*} [Category C] [Category D]
    {G F : C ⥤ D} (α : G ⟶ F) {J : Type*} [Category J] {K : J ⥤ C} {c : Cocone K}
    (hc : IsColimit c) [PreservesColimit K G] [PreservesColimit K F]
    (h : ∀ j, IsIso (α.app (K.obj j))) : IsIso (α.app c.pt) := by
  have hG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  have hF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  let β : K ⋙ G ≅ K ⋙ F :=
    NatIso.ofComponents (fun j ↦ @asIso _ _ _ _ (α.app (K.obj j)) (h j))
      (fun f ↦ α.naturality (K.map f))
  have key : α.app c.pt = (IsColimit.coconePointsIsoOfNatIso hG hF β).hom := by
    refine hG.hom_ext fun j ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact α.naturality (c.ι.app j)
  rw [key]
  infer_instance

variable {R : Type u} [CommRing R] (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R)
  [F.Additive] [F.Linear R]

/-- Tensoring on the left with an `R`-module preserves colimits. -/
instance preservesColimits_tensorLeft (A : ModuleCat.{u} R) :
    PreservesColimits (tensorLeft A) :=
  (ihom.adjunction A).leftAdjoint_preservesColimits

/-- The canonical epimorphism onto `M` from a coproduct of copies of `R`, one for each element of
`M`. -/
def freeCover (M : ModuleCat.{u} R) : (∐ fun _ : M ↦ ModuleCat.of R R) ⟶ M :=
  Sigma.desc fun m ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)

/-- `freeCover M` is an epimorphism. -/
instance epi_freeCover (M : ModuleCat.{u} R) : Epi (freeCover M) := by
  rw [ModuleCat.epi_iff_surjective]
  intro m
  refine ⟨(Sigma.ι (fun _ : M ↦ ModuleCat.of R R) m).hom (1 : R), ?_⟩
  have h : (Sigma.ι (fun _ : M ↦ ModuleCat.of R R) m ≫ freeCover M).hom (1 : R) = m := by
    rw [freeCover, Sigma.ι_comp_desc]
    simp
  simpa using h

end DCAG.EilenbergWatts
