/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/FpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.Injectivity

/-!
# Conditions on a homomorphism of modules after base change are fpqc local

Let `X` be a scheme over `S`, `u : F ⟶ G` a homomorphism of quasi-coherent `𝒪_X`-modules and
`{T_i ⟶ T}` an fpqc covering of schemes over `S`.  The inverse image of `u` on `X ×_S T` is
injective, surjective or an isomorphism if and only if those on all `X ×_S T_i` are.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isInjectiveAfterBaseChange_iff_fpqcCover`
* `DCAG.Flatness.ModuleMapBaseChangeSituation.isSurjectiveAfterBaseChange_iff_fpqcCover`
* `DCAG.Flatness.ModuleMapBaseChangeSituation.isIsomorphismAfterBaseChange_iff_fpqcCover`

## References

* [Stacks Project, Tag 05MJ](https://stacks.math.columbia.edu/tag/05MJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

variable (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S)
  (𝒰 : Precoverage.ZeroHypercover.{w} Scheme.fpqcPrecoverage T.left)

/-- The member `T_i ⟶ T` of an fpqc covering, as a morphism over `S`. -/
private def coverHom (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T :=
  Over.homMk (𝒰.f i) (by simp)

/-- The morphisms `X ×_S T_i ⟶ X ×_S T` are flat and jointly surjective. -/
private theorem flat_and_exists_baseChangeTransition_eq :
    (∀ i, Flat (𝒰.f i)) ∧
      ∀ z : D.baseChange T, ∃ i y, (D.baseChangeTransition (coverHom D T 𝒰 i)).base y = z := by
  have h := (Scheme.presieve₀_mem_precoverage_iff (P := @Flat) 𝒰.toPreZeroHypercover).mp
    (Scheme.propQCPrecoverage_le_precoverage (P := @Flat) T.left 𝒰.mem₀)
  refine ⟨h.2, fun z ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := h.1 ((pullback.snd D.f T.hom).base z)
  exact ⟨i, DCAG.BaseChange.exists_transition_preimage D.f (coverHom D T 𝒰 i) (h.2 i) z y hy⟩

/-- Injectivity after base change is fpqc local on the base. -/
theorem isInjectiveAfterBaseChange_iff_fpqcCover :
    D.IsInjectiveAfterBaseChange T ↔
      ∀ i, D.IsInjectiveAfterBaseChange (Over.mk (𝒰.f i ≫ T.hom)) := by
  obtain ⟨hflat, hlift⟩ := D.flat_and_exists_baseChangeTransition_eq T 𝒰
  refine ⟨fun h i ↦ D.isInjectiveAfterBaseChange_of_flat_hom (coverHom D T 𝒰 i) (hflat i) h,
    fun h ↦ (SheafOfModules.mono_iff_injective_stalkMap _).2 fun z ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := hlift z
  have := D.baseChangeTransition_flat (coverHom D T 𝒰 i) (hflat i)
  exact (injective_stalkMap_modulePullback_iff _ _ y).1
    ((SheafOfModules.mono_iff_injective_stalkMap _).1
      ((D.baseChangeMap_iff_pullback_map (coverHom D T 𝒰 i) (.monomorphisms _)).1 (h i)) y)

/-- Surjectivity after base change is fpqc local on the base. -/
theorem isSurjectiveAfterBaseChange_iff_fpqcCover :
    D.IsSurjectiveAfterBaseChange T ↔
      ∀ i, D.IsSurjectiveAfterBaseChange (Over.mk (𝒰.f i ≫ T.hom)) := by
  obtain ⟨hflat, hlift⟩ := D.flat_and_exists_baseChangeTransition_eq T 𝒰
  refine ⟨fun h i ↦ D.isSurjectiveAfterBaseChange_of_hom (coverHom D T 𝒰 i) h,
    fun h ↦ (SheafOfModules.epi_iff_surjective_stalkMap _).2 fun z ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := hlift z
  have := D.baseChangeTransition_flat (coverHom D T 𝒰 i) (hflat i)
  exact (surjective_stalkMap_modulePullback_iff _ _ y).1
    ((SheafOfModules.epi_iff_surjective_stalkMap _).1
      ((D.baseChangeMap_iff_pullback_map (coverHom D T 𝒰 i) (.epimorphisms _)).1 (h i)) y)

/-- Being an isomorphism after base change is fpqc local on the base. -/
theorem isIsomorphismAfterBaseChange_iff_fpqcCover :
    D.IsIsomorphismAfterBaseChange T ↔
      ∀ i, D.IsIsomorphismAfterBaseChange (Over.mk (𝒰.f i ≫ T.hom)) := by
  change IsIso (D.baseChangeMap T) ↔ ∀ i, IsIso (D.baseChangeMap (Over.mk (𝒰.f i ≫ T.hom)))
  simp only [isIso_iff_mono_and_epi, forall_and]
  exact and_congr (D.isInjectiveAfterBaseChange_iff_fpqcCover T 𝒰)
    (D.isSurjectiveAfterBaseChange_iff_fpqcCover T 𝒰)

end DCAG.Flatness.ModuleMapBaseChangeSituation
