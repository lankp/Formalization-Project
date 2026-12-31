/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LimitClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Intersections of closed subschemes

## Main results

* `AlgebraicGeometry.exists_closedSubschemeInter`: closed subschemes of a scheme have an
  intersection.
* `AlgebraicGeometry.exists_siteClosedInter`: so have closed subschemes of an object of the big
  fppf site.

## References

* [Stacks Project, Tag 0CUH](https://stacks.math.columbia.edu/tag/0CUH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Closed immersions `v i : V i ⟶ A` have an intersection: a closed immersion `w : W ⟶ A` such
that a morphism to `A` factors through `w` if and only if it factors through every `v i`. -/
@[sga "3 VIII 6.4" "Final reduction step"]
theorem exists_closedSubschemeInter {A : Scheme.{u}} {ι : Type*} {V : ι → Scheme.{u}}
    (v : ∀ i, V i ⟶ A) (hv : ∀ i, IsClosedImmersion (v i)) :
    ∃ (W : Scheme.{u}) (w : W ⟶ A), IsClosedImmersion w ∧
      (∀ i, ∃ q : W ⟶ V i, q ≫ v i = w) ∧
      (∀ (T : Scheme.{u}) (φ : T ⟶ A), (∀ i, ∃ ψ : T ⟶ V i, ψ ≫ v i = φ) →
        ∃ χ : T ⟶ W, χ ≫ w = φ) := by
  refine ⟨(⨆ i, (v i).ker).subscheme, (⨆ i, (v i).ker).subschemeι, inferInstance, ?_, ?_⟩
  · intro i
    refine ⟨IsClosedImmersion.lift (v i) (⨆ i, (v i).ker).subschemeι ?_,
      IsClosedImmersion.lift_fac _ _ _⟩
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact le_iSup (fun i ↦ (v i).ker) i
  · intro T φ h
    refine ⟨IsClosedImmersion.lift (⨆ i, (v i).ker).subschemeι φ ?_,
      IsClosedImmersion.lift_fac _ _ _⟩
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine iSup_le fun i ↦ ?_
    obtain ⟨ψ, hψ⟩ := h i
    exact hψ ▸ Scheme.Hom.le_ker_comp ψ (v i)

/-- Closed immersions to an object of the big fppf site of `S` have an intersection in the site. -/
theorem exists_siteClosedInter (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (a : BigFppfOver B S hS) {ι : Type*} (Z : ι → BigFppfOver B S hS)
    (sn : ∀ i, Z i ⟶ a)
    (hsn : ∀ i, IsClosedImmersion ((BigFppfOver.toScheme B S hS).map (sn i))) :
    ∃ (b : BigFppfOver B S hS) (sb : b ⟶ a),
      IsClosedImmersion ((BigFppfOver.toScheme B S hS).map sb) ∧
      (∀ i, ∃ q : b ⟶ Z i, q ≫ sn i = sb) ∧
      (∀ (T : BigFppfOver B S hS) (φ : T ⟶ a), (∀ i, ∃ ψ : T ⟶ Z i, ψ ≫ sn i = φ) →
        ∃ χ : T ⟶ b, χ ≫ sb = φ) := by
  obtain ⟨W, w, hw, hq, hl⟩ :=
    exists_closedSubschemeInter (fun i ↦ (BigFppfOver.toScheme B S hS).map (sn i)) hsn
  have hWsize : B.Contains W := Scheme.size_lt_of_isClosedImmersion w a.left.property
  refine ⟨Over.mk (ObjectProperty.homMk (X := B.obj hWsize) (Y := a.left) w ≫ a.hom),
    Over.homMk (ObjectProperty.homMk (X := B.obj hWsize) (Y := a.left) w) rfl, hw, ?_, ?_⟩
  · intro i
    obtain ⟨q, hq'⟩ := hq i
    have key : ObjectProperty.homMk (X := B.obj hWsize) (Y := (Z i).left) q ≫ (sn i).left
        = ObjectProperty.homMk (X := B.obj hWsize) (Y := a.left) w := by
      apply ObjectProperty.hom_ext
      simpa using hq'
    refine ⟨Over.homMk (ObjectProperty.homMk (X := B.obj hWsize) (Y := (Z i).left) q)
      (by simp only [Over.mk_hom]; rw [← Over.w (sn i), ← Category.assoc, key]), ?_⟩
    ext1
    simpa using key
  · intro T φ h
    obtain ⟨χ, hχ⟩ := hl ((BigFppfOver.toScheme B S hS).obj T)
      ((BigFppfOver.toScheme B S hS).map φ) fun i ↦ by
        obtain ⟨ψ, hψ⟩ := h i
        exact ⟨(BigFppfOver.toScheme B S hS).map ψ, by rw [← Functor.map_comp, hψ]⟩
    have key : ObjectProperty.homMk (X := T.left) (Y := B.obj hWsize) χ
        ≫ ObjectProperty.homMk (X := B.obj hWsize) (Y := a.left) w = φ.left := by
      apply ObjectProperty.hom_ext
      simpa using hχ
    refine ⟨Over.homMk (ObjectProperty.homMk (X := T.left) (Y := B.obj hWsize) χ)
      (by simp only [Over.mk_hom]; rw [← Category.assoc, key]; exact Over.w φ), ?_⟩
    ext1
    simpa using key

end AlgebraicGeometry
