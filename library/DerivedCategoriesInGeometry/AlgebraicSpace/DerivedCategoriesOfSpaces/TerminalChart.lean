/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CompactGeneration/AffineGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicRepresentableComparison
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

/-!
# The chart of an isomorphism is terminal
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The étale chart of a presheaf presented by an isomorphism with a representable presheaf. -/
abbrev chartOfIso {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T₀ : BigFppfOver B S hS)
    (i : X ≅ yoneda.obj T₀) : SmallEtale B S hS X :=
  ⟨CostructuredArrow.mk i.inv, isEtaleChart_of_isIso B S hS T₀ i.inv⟩

/-- The étale chart presented by an isomorphism with a representable presheaf is a final object
of the small étale site. -/
def isTerminalChartOfIso {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T₀ : BigFppfOver B S hS)
    (i : X ≅ yoneda.obj T₀) : IsTerminal (chartOfIso B S hS T₀ i) :=
  IsTerminal.ofUniqueHom
    (fun A => ObjectProperty.homMk (CostructuredArrow.homMk
      (yoneda.preimage (A.obj.hom ≫ i.hom)) (by simp)))
    (fun A f => by
      apply ObjectProperty.hom_ext
      apply CostructuredArrow.hom_ext
      apply yoneda.map_injective
      have hw : yoneda.map f.hom.left ≫ i.inv = A.obj.hom := CostructuredArrow.w f.hom
      simp only [ObjectProperty.homMk_hom, CostructuredArrow.homMk_left, Functor.map_preimage]
      rw [← hw, Category.assoc, Iso.inv_hom_id, Category.comp_id])

end AlgebraicGeometry.Space

end
