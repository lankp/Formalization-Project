/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify

/-!
# Invertible sheaves of modules are of finite presentation

## Main results

* `DCAG.SheafOfModules.isFinitePresentation_of_isInvertible`: this statement.
* `DCAG.SheafOfModules.isFinitePresentation_of_coversTop`: finite presentation is a local condition.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 0AFW](https://stacks.math.columbia.edu/tag/0AFW)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory Limits Opposite SheafOfModules

universe v u w

namespace DCAG.SheafOfModules

/-! ### A retract of a finite free sheaf of modules is of finite presentation -/

section Retract

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The generating sections of `N` of a split epimorphism `free ι ⟶ N`. -/
private noncomputable abbrev generatingSectionsOfIsSplitEpi {ι : Type w} {N : SheafOfModules.{w} R}
    (f : free ι ⟶ N) [IsSplitEpi f] : N.GeneratingSections where
  I := ι
  s := N.freeHomEquiv f
  epi := by rw [Equiv.symm_apply_apply]; infer_instance

/-- A retract of a finite free sheaf of modules has a finite presentation. -/
theorem exists_isFinite_presentation_of_retract {ι : Type w} [Finite ι]
    {M : SheafOfModules.{w} R} (s : M ⟶ free ι) (r : free ι ⟶ M) (h : s ≫ r = 𝟙 M) :
    ∃ p : M.Presentation, p.IsFinite := by
  have hre : IsSplitEpi r := IsSplitEpi.mk' ⟨s, h⟩
  let σ := generatingSectionsOfIsSplitEpi r
  have hπ : σ.π = r := M.freeHomEquiv.symm_apply_apply r
  have hsπ : s ≫ σ.π = 𝟙 M := by rw [hπ]; exact h
  have hker : (𝟙 (free (R := R) ι) - σ.π ≫ s) ≫ σ.π = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsπ, Category.comp_id, sub_self]
  have hk : kernel.ι σ.π ≫ kernel.lift σ.π _ hker = 𝟙 (kernel σ.π) := by
    refine (cancel_mono (kernel.ι σ.π)).mp ?_
    rw [Category.assoc, Category.id_comp, kernel.lift_ι, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, kernel.condition, zero_comp, sub_zero]
  have hke : IsSplitEpi (kernel.lift σ.π _ hker) := IsSplitEpi.mk' ⟨kernel.ι σ.π, hk⟩
  exact ⟨{ generators := σ, relations := generatingSectionsOfIsSplitEpi (kernel.lift σ.π _ hker) },
    { isFiniteType_generators := ⟨inferInstanceAs (Finite ι)⟩
      isFiniteType_relations := ⟨inferInstanceAs (Finite ι)⟩ }⟩

/-- A finite product of copies of the structure sheaf, mapped into the finite free sheaf of
modules on the lifted index type by assembling the coproduct inclusions against the product
projections. -/
noncomputable def piUnitToFree (n : ℕ) :
    (∏ᶜ fun _ : Fin n ↦ unit R) ⟶ free (ULift.{w} (Fin n)) :=
  ∑ j : Fin n, Pi.π (fun _ : Fin n ↦ unit R) j ≫ ιFree (ULift.up j)

/-- The finite free sheaf of modules on the lifted index type, mapped into a finite product of
copies of the structure sheaf by its coordinate projections. -/
noncomputable def freeToPiUnit (n : ℕ) :
    free (R := R) (ULift.{w} (Fin n)) ⟶ ∏ᶜ fun _ : Fin n ↦ unit R :=
  Pi.lift fun j : Fin n ↦ freeProj (ULift.up j)

/-- A finite product of copies of the structure sheaf is a retract of the finite free sheaf of
modules on the lifted index type. -/
lemma piUnitToFree_comp_freeToPiUnit (n : ℕ) :
    piUnitToFree (R := R) n ≫ freeToPiUnit n = 𝟙 (∏ᶜ fun _ : Fin n ↦ unit R) := by
  refine Pi.hom_ext _ _ fun k ↦ ?_
  rw [piUnitToFree, freeToPiUnit, Category.assoc, Pi.lift_comp_π, Category.id_comp,
    Preadditive.sum_comp]
  have hz : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ k →
      (Pi.π (fun _ : Fin n ↦ unit R) j ≫ ιFree (R := R) (ULift.up j)) ≫
        freeProj (ULift.up k) = 0 := fun j _ hj ↦ by
    rw [Category.assoc, ιFree_comp_freeProj_of_ne (fun hu ↦ hj (congrArg ULift.down hu)),
      comp_zero]
  rw [Finset.sum_eq_single k hz fun hk ↦ absurd (Finset.mem_univ k) hk, Category.assoc,
    ιFree_comp_freeProj_self, Category.comp_id]

/-- A split subobject of a finite product of copies of the structure sheaf has a finite
presentation. -/
theorem exists_isFinite_presentation_of_isSplitMono_pi {n : ℕ} {M : SheafOfModules.{w} R}
    (s : M ⟶ ∏ᶜ fun _ : Fin n ↦ unit R) [IsSplitMono s] :
    ∃ p : M.Presentation, p.IsFinite := by
  refine exists_isFinite_presentation_of_retract (s ≫ piUnitToFree n)
    (freeToPiUnit n ≫ retraction s) ?_
  rw [Category.assoc, ← Category.assoc (piUnitToFree n), piUnitToFree_comp_freeToPiUnit,
    Category.id_comp]
  exact IsSplitMono.id s

end Retract

/-! ### Finite presentation is a local condition -/

section Locality

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{w}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Shrinking the indexing type of quasi-coherent data preserves finiteness of the local
presentations, since the shrunk data reuses the original presentations. -/
instance isFinitePresentation_shrink {M : SheafOfModules.{w} R} (q : M.QuasicoherentData)
    [h : q.IsFinitePresentation] : q.shrink.IsFinitePresentation where
  isFinite_presentation i := h.isFinite_presentation i.2.choose

/-- A sheaf of modules is of finite presentation if it has a finite presentation over each member of
a family of objects that covers the site. -/
theorem isFinitePresentation_of_coversTop {M : SheafOfModules.{w} R} {I : Type*} (X : I → C)
    (hX : J.CoversTop X) (h : ∀ i, ∃ p : (M.over (X i)).Presentation, p.IsFinite) :
    M.IsFinitePresentation := by
  let q : M.QuasicoherentData :=
    { I := I
      X := X
      coversTop := hX
      presentation := fun i ↦ (h i).choose }
  have hq : q.IsFinitePresentation := ⟨fun i ↦ (h i).choose_spec⟩
  exact ⟨q.shrink, inferInstance⟩

end Locality

/-! ### An invertible sheaf of modules is of finite presentation -/

section Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{w}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- An invertible sheaf of modules is of finite presentation. -/
@[stacks 0B8N "(a), the finite-presentation half"]
theorem isFinitePresentation_of_isInvertible
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (hL :
      IsInvertible O hO L) :
    L.IsFinitePresentation := by
  have := hL
  choose Idx V f hJ hsplit using fun U : C ↦ exists_cover_isDirectSummand_finiteFree hO L U
  refine isFinitePresentation_of_coversTop (fun p : Σ U : C, Idx U ↦ V p.1 p.2) ?_ ?_
  · intro U
    refine J.superset_covering (le_trans (Sieve.ofArrows_le_ofObjects (V U) (f U))
      (Sieve.ofObjects_mono ?_)) (hJ U)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨U, i⟩, rfl⟩
  · rintro ⟨U, i⟩
    obtain ⟨n, s, hs⟩ := hsplit U i
    have := hs
    exact exists_isFinite_presentation_of_isSplitMono_pi s

end Invertible

end DCAG.SheafOfModules

end
