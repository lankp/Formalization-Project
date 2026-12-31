/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.GenericAnnihilator

/-!
# The stalk at the generic point of a closed subscheme

Let `i : W ⟶ X` be a closed immersion of an integral scheme with generic point `ξ`.  A module on `X`
which is annihilated by the sections that `i` maps to zero has a stalk at `i ξ` which is annihilated
by the maximal ideal.

## Main results

* `DCAG.AlgebraicGeometry.GenericStalkIdeal.stalkKilledByMaximalIdeal_of_app_killed`: this
  statement.

## References

* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SheafOfModules
open TopologicalSpace
open scoped AlgebraicGeometry
open DCAG.ClosedImmersion

universe u

namespace DCAG.AlgebraicGeometry.GenericStalkIdeal

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {X W : Scheme.{u}}

/-- Let `i : W ⟶ X` be a closed immersion of an integral scheme with generic point `ξ`. Every
element of the maximal ideal at `i ξ` is, in any neighbourhood of `i ξ`, the germ of a section over
an affine open which `i` maps to zero. -/
theorem exists_affineOpen_mem_ker_germ_eq [IsIntegral W] (i : W ⟶ X) [IsClosedImmersion i]
    (ξ : W) (hξ : IsGenericPoint ξ (Set.univ : Set W))
    (U₀ : X.Opens) (hU₀ : i ξ ∈ U₀)
    (a : X.presheaf.stalk (i ξ))
    (ha : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (i ξ))) :
    ∃ (V : X.affineOpens) (hV : i ξ ∈ V.1), V.1 ≤ U₀ ∧
      ∃ b : Γ(X, V.1), i.app V.1 b = 0 ∧ X.presheaf.germ V.1 (i ξ) hV b = a := by
  rw [← ker_stalkMap_eq_maximalIdeal i ξ hξ, RingHom.mem_ker] at ha
  obtain ⟨U, hUU₀, hxU, b, hb⟩ := X.presheaf.exists_le_germ_eq a hU₀
  have h0 : W.presheaf.germ (i ⁻¹ᵁ U) ξ hxU (i.app U b) = 0 := by
    rw [← Scheme.Hom.germ_stalkMap_apply i U ξ hxU b, hb]
    exact ha
  obtain ⟨W', hξW', jU, jV, he⟩ :=
    W.presheaf.germ_eq (U := i ⁻¹ᵁ U) (V := i ⁻¹ᵁ U) ξ hxU hxU (i.app U b) 0
      (by rw [h0, map_zero])
  rw [map_zero] at he
  obtain ⟨T, rfl⟩ : ∃ T : X.Opens, i ⁻¹ᵁ T = W' := by
    obtain ⟨t, ht, htW⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp W'.2
    exact ⟨⟨t, ht⟩, Opens.ext htW⟩
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show i ξ ∈ ((T ⊓ U : X.Opens) : Set X) from ⟨hξW', hxU⟩) (T ⊓ U : X.Opens).2
  have hVU : V ≤ U := fun y hy => (hVle hy).2
  have hVT : V ≤ T := fun y hy => (hVle hy).1
  refine ⟨⟨V, hV⟩, hxV, hVU.trans hUU₀, X.presheaf.map (homOfLE hVU).op b, ?_, ?_⟩
  · have hnat := congrArg (fun f : Γ(X, U) ⟶ Γ(W, i ⁻¹ᵁ V) => f b)
      (i.naturality (homOfLE hVU).op)
    simp only [ConcreteCategory.comp_apply, Quiver.Hom.unop_op] at hnat
    have hfac : (Opens.map i.base).map (homOfLE hVU) = homOfLE (i.preimage_mono hVT) ≫ jU := rfl
    rw [hnat, hfac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, he, map_zero]
  · exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVU) (i ξ) hxV b).trans hb

/-- Let `i : W ⟶ X` be a closed immersion of an integral scheme with generic point `ξ`. If the
sections over affine opens which `i` maps to zero annihilate `F`, then the maximal ideal annihilates
the stalk of `F` at `i ξ`. -/
theorem stalkKilledByMaximalIdeal_of_app_killed [IsIntegral W] (i : W ⟶ X)
    [IsClosedImmersion i] (ξ : W) (hξ : IsGenericPoint ξ (Set.univ : Set W))
    (F : X.Modules)
    (hkill : ∀ (V : X.affineOpens) (b : Γ(X, V.1)), i.app V.1 b = 0 →
      ∀ m : Γ(F, V.1), b • m = 0) :
    StalkKilledByMaximalIdeal F (i ξ) := by
  intro a ha s
  obtain ⟨U₀, hU₀, t, ht⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf s
  obtain ⟨V, hV, hVU₀, b, hb0, hbg⟩ :=
    exists_affineOpen_mem_ker_germ_eq i ξ hξ U₀ hU₀ a ha
  let t' : Γ(F, V.1) := F.val.presheaf.map (homOfLE hVU₀).op t
  have hts : TopCat.Presheaf.germ F.val.presheaf V.1 (i ξ) hV t' = s := by
    rw [TopCat.Presheaf.germ_res_apply]
    exact ht
  have key : TopCat.Presheaf.germ F.val.presheaf V.1 (i ξ) hV
      ((show Γ(X, V.1) from b) • t') = 0 := by
    rw [hkill V b hb0 t']
    exact map_zero _
  rw [germ_smul_stalk F (i ξ) V.1 hV b t'] at key
  rw [← hbg, ← hts]
  exact key

end DCAG.AlgebraicGeometry.GenericStalkIdeal

end
