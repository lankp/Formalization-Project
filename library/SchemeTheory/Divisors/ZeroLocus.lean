/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MorphismDivisorClass
public import SchemeTheory.Schemes.Modules.KernelLiftPullback

/-!
# Zero loci of morphisms of modules

## Main results

* `AlgebraicGeometry.IsZeroLocus.of_comp`, `AlgebraicGeometry.IsZeroLocus.of_isPullback`:
  restriction and base change of a zero locus.
* `AlgebraicGeometry.exists_isZeroLocus`: a morphism of invertible modules has a zero locus.
* `AlgebraicGeometry.IsZeroLocus.kernel_lift`: the zero locus of a morphism to a module of rank two
  which an invertible quotient maps to zero.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite DCAG.Divisors

universe u

namespace AlgebraicGeometry

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

/-- The pullback along a composition is zero if and only if the iterated pullback is. -/
theorem pullback_comp_map_eq_zero_iff {T Y X : Scheme.{u}} (f : T ⟶ Y) (g : Y ⟶ X)
    {M N : X.Modules} (φ : M ⟶ N) : (Scheme.Modules.pullback (f ≫ g)).map φ = 0 ↔
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ) = 0 := by
  have h := (Scheme.Modules.pullbackComp f g).hom.naturality φ
  rw [← Preadditive.IsIso.comp_left_eq_zero ((Scheme.Modules.pullbackComp f g).hom.app M), ← h,
    Preadditive.IsIso.comp_right_eq_zero, Functor.comp_map]

variable {X V W Y : Scheme.{u}} {N L N' L' : X.Modules} {τ : N ⟶ L} {i : V ⟶ X}

/-- The zero locus depends only on the pullbacks to which the morphism is zero. -/
theorem IsZeroLocus.congr (h : IsZeroLocus τ i) {τ' : N' ⟶ L'}
    (H : ∀ {T : Scheme.{u}} (f : T ⟶ X), (Scheme.Modules.pullback f).map τ' = 0 ↔
      (Scheme.Modules.pullback f).map τ = 0) : IsZeroLocus τ' i :=
  fun _ f ↦ (H f).trans (h f)

/-- The zero locus in a subscheme which contains it. -/
theorem IsZeroLocus.of_comp {j : V ⟶ Y} {ι : Y ⟶ X} [Mono ι] (h : IsZeroLocus τ (j ≫ ι)) :
    IsZeroLocus ((Scheme.Modules.pullback ι).map τ) j := fun _ f ↦ by
  rw [← pullback_comp_map_eq_zero_iff, h]
  simp only [← Category.assoc, cancel_mono]

/-- The base change of a zero locus. -/
theorem IsZeroLocus.of_isPullback {p : W ⟶ V} {q : W ⟶ Y} {g : Y ⟶ X} (sq : IsPullback p q i g)
    (h : IsZeroLocus τ i) : IsZeroLocus ((Scheme.Modules.pullback g).map τ) q := fun _ f ↦ by
  rw [← pullback_comp_map_eq_zero_iff, h]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨sq.lift a f ha, sq.lift_snd _ _ _⟩,
    fun ⟨a, ha⟩ ↦ ⟨a ≫ p, by rw [Category.assoc, sq.w, ← Category.assoc, ha]⟩⟩

/-- A morphism of invertible modules has a zero locus, a closed subscheme. -/
theorem exists_isZeroLocus (τ : N ⟶ L)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    ∃ (V : Scheme.{u}) (i : V ⟶ X), IsClosedImmersion i ∧ IsZeroLocus τ i := by
  obtain ⟨h⟩ := (isInvertible_iff_nonempty_hasInverse N).mp inferInstance
  have := isInvertible_hasInverse_inv h
  have := isInvertible_tensor h.inv L
  exact ⟨_, (zeroScheme X (h.inv ⊗ L) ((homSection h τ).eval (op ⊤))).subschemeι, inferInstance,
    fun _ f ↦ (pullbackGlobalSections_homSection_eq_zero_iff h τ f).symm.trans
      (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ _)⟩

/-- Let $v \colon E \to L$ be an invertible quotient of a module of rank two.  A morphism to $E$
which $v$ maps to zero has the same zero locus as the morphism to the kernel of $v$. -/
theorem IsZeroLocus.kernel_lift {E : X.Modules} {s : N ⟶ E} (h : IsZeroLocus s i) (v : E ⟶ L)
    [Epi v] [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 2]
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (hs : s ≫ v = 0) :
    IsZeroLocus (kernel.lift v s hs) i :=
  h.congr fun f ↦ Scheme.Modules.pullback_map_kernel_lift_eq_zero_iff v s hs f

end AlgebraicGeometry
