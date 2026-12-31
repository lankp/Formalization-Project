/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/AcyclicityAndBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic

/-!
# Injective sheaves of modules are acyclic for sections of abelian sheaves

Let `R` be a sheaf of rings on a site and `U` an object of the site. The underlying abelian sheaf of
an injective sheaf of `R`-modules is right acyclic for `Γ(U, -)`. The proof applies [Stacks, Tag
05T8] to the abelian sheaves without higher `Ext` from the sheaf representing `Γ(U, -)`.

## Main definitions

* `DCAG.Cohomology.ModuleComparison.freeSectionsSheaf`: the abelian sheaf representing `Γ(U, -)`.

## Main results

* `DCAG.Cohomology.ModuleComparison.rightAcyclic_toSheaf_obj_of_injective`: the acyclicity.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

universe u

namespace DCAG.Cohomology.ModuleComparison

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (U : C)

/-- The abelian sheaf representing `Γ(U, -)`: the sheafification of the free abelian presheaf on
`U`. It is reducible so that the values of Mathlib's `Ext` functors from it unfold. -/
abbrev freeSectionsSheaf : Sheaf J AddCommGrpCat.{u} :=
  (presheafToSheaf J AddCommGrpCat.{u}).obj (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- The abelian sheaves without higher `Ext` from the sheaf representing `Γ(U, -)`. -/
private def ExtVanishing : ObjectProperty (Sheaf J AddCommGrpCat.{u}) :=
  fun F ↦ ∀ (n : ℕ) (e : Ext.{u} (freeSectionsSheaf J U) F (n + 1)), e = 0

/-- `Γ(U, -)` preserves an epimorphism whose kernel has no higher `Ext`. -/
private theorem epi_sections_map_of_extVanishing (S : ShortComplex (Sheaf J AddCommGrpCat.{u}))
    (hS : S.ShortExact) (h₁ : ExtVanishing J U S.X₁) :
    Epi (((sheafSections J AddCommGrpCat.{u}).obj (op U)).map S.g) := by
  refine ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (((Functor.mapArrowFunctor _ _).mapIso
    (ModuleSheafCohomology.evaluationRepresentation J U)).app (Arrow.mk S.g))).2 ?_
  refine (AddCommGrpCat.epi_iff_surjective _).2 fun h ↦ ?_
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀ h)
    (show 0 + 1 = 1 from rfl) (h₁ 0 _)
  obtain ⟨k, rfl⟩ := (Ext.mk₀_bijective (freeSectionsSheaf J U) S.X₂).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx₂
  exact ⟨k, (Ext.mk₀_bijective (freeSectionsSheaf J U) S.X₃).1 hx₂⟩

/-- For a short exact sequence whose first two terms have no higher `Ext`, the third has none, and
`Γ(U, -)` preserves its exactness. -/
private theorem extVanishing_shortExact (S : ShortComplex (Sheaf J AddCommGrpCat.{u}))
    (hS : S.ShortExact) (h₁ : ExtVanishing J U S.X₁) (h₂ : ExtVanishing J U S.X₂) :
    ExtVanishing J U S.X₃ ∧
      (S.map ((sheafSections J AddCommGrpCat.{u}).obj (op U))).ShortExact := by
  refine ⟨fun n e ↦ ?_, ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hS e
      (show n + 1 + 1 = n + 2 from rfl) (h₁ (n + 1) _)
    rw [← hx₂, h₂ n x₂, Ext.zero_comp]
  · obtain ⟨h, h'⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
      ((sheafSections J AddCommGrpCat.{u}).obj (op U))).1 inferInstance S hS
    exact { exact := h, mono_f := h', epi_g := epi_sections_map_of_extVanishing J U S hS h₁ }

/-- The underlying abelian sheaf of an injective sheaf of modules is right acyclic for sections over
an object of the site. -/
theorem rightAcyclic_toSheaf_obj_of_injective (R : Sheaf J RingCat.{u})
    (I : SheafOfModules.{u} R) (hI : Injective I) :
    ((sheafSections J AddCommGrpCat.{u}).obj (op U)).rightAcyclic
      ((SheafOfModules.toSheaf R).obj I) :=
  Functor.le_rightAcyclic _ (ExtVanishing J U)
    (fun F ↦ ⟨Injective.under F, fun _ ↦ Ext.eq_zero_of_injective, Injective.ι F, inferInstance⟩)
    (extVanishing_shortExact J U) _ fun n e ↦
      have := hI
      ModuleSheafCohomology.ext_eq_zero_of_injective_toSheaf J R I U n e

end DCAG.Cohomology.ModuleComparison

end
