/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ProperComplementExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct

/-!
# Coproducts of two proper morphisms

* `AlgebraicGeometry.isProper_coprodDesc`: the morphism `X ⨿ Y ⟶ T` given by two proper morphisms is
  proper.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w v u

namespace AlgebraicGeometry

section Coprod

variable {T X Y : Scheme.{u}} (a : X ⟶ T) (b : Y ⟶ T)

/-- The morphisms `a : X ⟶ T` and `b : Y ⟶ T` as a family. It is an abbreviation, so that instances
for `a` and `b` apply to its members. -/
abbrev coprodDescFamily :
    ∀ i : ULift.{u} WalkingPair, (WalkingPair.casesOn i.down X Y : Scheme.{u}) ⟶ T :=
  fun i => i.down.casesOn a b

/-- Under the isomorphism with a coproduct of a family, `coprod.desc a b` is the morphism given by
the family. -/
theorem coprodIsoSigma_inv_comp_coprodDesc :
    (coprodIsoSigma X Y).inv ≫ coprod.desc a b = Sigma.desc (coprodDescFamily a b) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  obtain ⟨i⟩ := i
  rw [← Category.assoc]
  cases i
  · rw [ι_left_coprodIsoSigma_inv, coprod.inl_desc, Sigma.ι_comp_desc]
  · rw [ι_right_coprodIsoSigma_inv, coprod.inr_desc, Sigma.ι_comp_desc]

/-- A property of `a` and `b` holds for every member of `coprodDescFamily a b`. -/
private theorem prop_coprodDescFamily (P : MorphismProperty Scheme.{u}) (ha : P a) (hb : P b)
    (i : ULift.{u} WalkingPair) : P (coprodDescFamily a b i) := by
  obtain ⟨i⟩ := i
  cases i
  exacts [ha, hb]

/-- The morphism `X ⨿ Y ⟶ T` given by two proper morphisms is proper. -/
theorem isProper_coprodDesc [IsProper a] [IsProper b] : IsProper (coprod.desc a b) := by
  have h := prop_coprodDescFamily a b (P := @IsProper) inferInstance inferInstance
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsProper (coprodIsoSigma X Y).inv,
    coprodIsoSigma_inv_comp_coprodDesc]
  exact isProper_sigmaDesc _

end Coprod

end AlgebraicGeometry

end
