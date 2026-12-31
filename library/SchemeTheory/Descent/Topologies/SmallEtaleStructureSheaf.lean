/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# The structure sheaf of the small étale site

## Main definitions

* `DCAG.Sites.structurePresheaf`: the presheaf of rings `T ↦ Γ(T, 𝒪_T)` on a site of schemes over
  `S`.
* `AlgebraicGeometry.SmallEtale.structureSheaf`: the structure sheaf of the small étale site.

## Main results

* `AlgebraicGeometry.SmallEtale.structure_isSheaf`: global functions form a sheaf of rings on the
  small étale site.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 04HS](https://stacks.math.columbia.edu/tag/04HS)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe u

namespace DCAG.Sites

/-- The presheaf of rings `T ↦ Γ(T, 𝒪_T)` on a site of schemes over `S`. -/
abbrev structurePresheaf (S : Scheme.{u}) {C : Type (u + 1)} [Category.{u} C]
    (toOver : C ⥤ Over S) : Cᵒᵖ ⥤ RingCat.{u} :=
  (toOver ⋙ Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

end DCAG.Sites

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the small étale site of `S` to schemes with the fpqc topology is compatible
preserving. -/
theorem compatiblePreserving_toScheme :
    CompatiblePreserving.{u} Scheme.fpqcTopology (toScheme B S hS) := by
  refine DCAG.Sites.compatiblePreserving_of_lift _ _ ?_
  intro Y₁ Y₂ Z g₁ g₂ T f₁ f₂ e
  have h : IsPullback ((toScheme B S hS).map (pullback.fst g₁ g₂))
      ((toScheme B S hS).map (pullback.snd g₁ g₂)) ((toScheme B S hS).map g₁)
      ((toScheme B S hS).map g₂) :=
    (IsPullback.of_hasPullback g₁ g₂).map (toScheme B S hS)
  exact ⟨pullback g₁ g₂, pullback.fst g₁ g₂, pullback.snd g₁ g₂, h.lift f₁ f₂ e,
    pullback.condition, h.lift_fst f₁ f₂ e, h.lift_snd f₁ f₂ e⟩

/-- Global functions satisfy the sheaf condition for a covering of the small étale site. -/
theorem isSheafFor_globalSections {X : SmallEtale B S hS} {R : Presieve X}
    (hR : R ∈ precoverage B S hS X) :
    Presieve.IsSheafFor ((toScheme B S hS).op ⋙ DCAG.Sites.globalSectionsSheaf.obj) R := by
  obtain ⟨E, rfl, hE⟩ := hR
  rw [Presieve.isSheafFor_iff_generate]
  refine DCAG.Sites.isSheafFor_op_comp (compatiblePreserving_toScheme B S hS) _ _ ?_
  rw [← Sieve.generate_map_eq_functorPushforward, PreZeroHypercover.presieve₀,
    Presieve.map_ofArrows]
  exact DCAG.Sites.etaleTopology_le_fpqcTopology _
    (Precoverage.generate_mem_toGrothendieck hE.1)

/-- Global functions form a sheaf of sets on the small étale site. -/
theorem isSheaf_globalSections :
    Presieve.IsSheaf (topology B S hS)
      ((toScheme B S hS).op ⋙ DCAG.Sites.globalSectionsSheaf.obj) := by
  have := smallEtale_precoverage_stableUnderBaseChange B S hS
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro X R hR
  exact isSheafFor_globalSections B S hS hR

/-- Global functions form a sheaf of rings on the small étale site. -/
@[stacks 03DU "small étale structure sheaf"]
theorem structure_isSheaf :
    Presheaf.IsSheaf (topology B S hS)
      (DCAG.Sites.structurePresheaf S (inclusion B S hS ⋙ Over.post B.inclusion)) :=
  DCAG.Sites.isSheaf_ringCat_of_isSheaf_forget _ _ (isSheaf_globalSections B S hS)

/-- The structure sheaf of the small étale site of `S`. -/
@[stacks 03DU "small étale structure sheaf construction", stacks 04HS "small étale structure sheaf"]
noncomputable def structureSheaf : Sheaf (topology B S hS) RingCat.{u} :=
  ⟨DCAG.Sites.structurePresheaf S (inclusion B S hS ⋙ Over.post B.inclusion),
    structure_isSheaf B S hS⟩

/-- The presheaf of `structureSheaf` is `structurePresheaf`. -/
@[simp]
theorem structureSheaf_obj :
    (structureSheaf B S hS).obj =
      DCAG.Sites.structurePresheaf S (inclusion B S hS ⋙ Over.post B.inclusion) :=
  rfl

end AlgebraicGeometry.SmallEtale
