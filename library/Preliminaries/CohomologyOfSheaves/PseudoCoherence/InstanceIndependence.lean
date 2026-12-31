/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/InstanceIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs

/-!
# Pseudo-coherence does not depend on the choice of the derived category

A derived category of an abelian category is a choice of a localization of the category of
complexes at the quasi-isomorphisms. The `m`-pseudo-coherence of a complex of modules, as an object
of the derived category, is the same for all choices.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_transfer`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace CategoryTheory.DerivedCategory

/-- An isomorphism between two complexes in one derived category gives one in any other. -/
def transferQObjIso {C : Type u} [Category.{v} C] [Abelian C]
    (inst₁ : HasDerivedCategory.{w} C) (inst₂ : HasDerivedCategory.{w'} C)
    (K L : CochainComplex C ℤ)
    (e : (@DerivedCategory.Q C _ _ inst₁).obj K ≅ (@DerivedCategory.Q C _ _ inst₁).obj L) :
    (@DerivedCategory.Q C _ _ inst₂).obj K ≅ (@DerivedCategory.Q C _ _ inst₂).obj L :=
  let F := (Localization.uniq (@DerivedCategory.Q C _ _ inst₁) (@DerivedCategory.Q C _ _ inst₂)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))).functor
  let ε := Localization.compUniqFunctor (@DerivedCategory.Q C _ _ inst₁)
    (@DerivedCategory.Q C _ _ inst₂) (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  (ε.app K).symm ≪≫ F.mapIso e ≪≫ ε.app L

end CategoryTheory.DerivedCategory

namespace AlgebraicGeometry.RingedSpace

/-- If a complex of modules is `m`-pseudo-coherent as an object of one derived category, it is so in
any other. -/
theorem isPseudoCoherentFrom_Q_transfer {X : RingedSpace.{u, u}}
    (inst₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X))
    (inst₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} X))
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u} X) ℤ) (m : ℤ)
    (h : @IsPseudoCoherentFrom X inst₁ ((@DerivedCategory.Q _ _ _ inst₁).obj K) m) :
    @IsPseudoCoherentFrom X inst₂ ((@DerivedCategory.Q _ _ _ inst₂).obj K) m := by
  obtain ⟨L, hL, ⟨e⟩⟩ := h
  exact ⟨L, hL, ⟨DerivedCategory.transferQObjIso inst₁ inst₂ L K e⟩⟩

end AlgebraicGeometry.RingedSpace

end
