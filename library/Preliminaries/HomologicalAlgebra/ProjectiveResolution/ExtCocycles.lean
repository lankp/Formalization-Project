/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Length

/-!
# Ext as cocycles modulo coboundaries of Hom from a projective resolution

For a projective resolution $P \to X$ in a linear abelian category and an object $Y$,
$\operatorname{Ext}^n(X, Y)$ is the cohomology of the complex $\operatorname{Hom}(P, Y)$; this
file states it for lengths, with the cocycles and coboundaries as submodules.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homD`: the differential of $\operatorname{Hom}(P, Y)$.
* `CategoryTheory.ProjectiveResolution.homCoboundaries`: its coboundaries.

## Main results

* `CategoryTheory.ProjectiveResolution.length_ext_eq`: the length of $\operatorname{Ext}^n(X, Y)$
  is the length of cocycles modulo coboundaries.

## Tags

Ext, projective resolution
-/

@[expose] public section

universe w

open CategoryTheory Abelian Limits

namespace CategoryTheory.ProjectiveResolution

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] (R₀ : Type*) [CommRing R₀]
  [Linear R₀ C] {X : C} (P : ProjectiveResolution X) (Y : C)

/-- The differential $\operatorname{Hom}(P_n, Y) \to \operatorname{Hom}(P_{n+1}, Y)$ of the complex
$\operatorname{Hom}(P, Y)$. -/
def homD (n : ℕ) : (P.complex.X n ⟶ Y) →ₗ[R₀] (P.complex.X (n + 1) ⟶ Y) :=
  Linear.leftComp R₀ Y (P.complex.d (n + 1) n)

omit [HasExt.{w} C] in
/-- The differential of $\operatorname{Hom}(P,Y)$ sends $g\colon P_n\to Y$ to its composite with the
differential $P_{n+1}\to P_n$. -/
@[simp]
theorem homD_apply (n : ℕ) (g : P.complex.X n ⟶ Y) :
    P.homD R₀ Y n g = P.complex.d (n + 1) n ≫ g := rfl

/-- The coboundaries of degree `n` of the complex $\operatorname{Hom}(P, Y)$. -/
def homCoboundaries : ∀ n : ℕ, Submodule R₀ (P.complex.X n ⟶ Y)
  | 0 => ⊥
  | n + 1 => LinearMap.range (P.homD R₀ Y n)

omit [HasExt.{w} C] in
/-- The complex $\operatorname{Hom}(P,Y)$ has no nonzero coboundaries in degree `0`. -/
@[simp]
theorem homCoboundaries_zero : P.homCoboundaries R₀ Y 0 = ⊥ := rfl

omit [HasExt.{w} C] in
/-- The coboundaries of degree `n + 1` of $\operatorname{Hom}(P,Y)$ are the image of the
differential $\operatorname{Hom}(P_n,Y)\to\operatorname{Hom}(P_{n+1},Y)$. -/
@[simp]
theorem homCoboundaries_succ (n : ℕ) :
    P.homCoboundaries R₀ Y (n + 1) = LinearMap.range (P.homD R₀ Y n) := rfl

/-- The augmentation $P_0 \to X$ of a projective resolution. -/
def augmentationZero : P.complex.X 0 ⟶ X := P.π.f 0

instance : Epi P.augmentationZero := inferInstanceAs (Epi (P.π.f 0))

omit [HasExt.{w} C] in
/-- For a projective resolution `P` of `X`, the composite $P_1\to P_0\to X$ of the differential and
the augmentation is zero. -/
@[reassoc (attr := simp)]
theorem d_comp_augmentationZero : P.complex.d 1 0 ≫ P.augmentationZero = 0 :=
  P.complex_d_comp_π_f_zero

/-- Composition with the augmentation identifies $\operatorname{Hom}(X, Y)$ with the cocycles of
degree zero of $\operatorname{Hom}(P, Y)$. -/
noncomputable def homLinearEquivKerHomD :
    (X ⟶ Y) ≃ₗ[R₀] LinearMap.ker (P.homD R₀ Y 0) :=
  LinearEquiv.ofBijective
    ((Linear.leftComp R₀ Y P.augmentationZero).codRestrict _ fun g ↦ by
      change P.complex.d 1 0 ≫ P.augmentationZero ≫ g = 0
      rw [d_comp_augmentationZero_assoc, zero_comp])
    ⟨fun _ _ h ↦ (cancel_epi P.augmentationZero).mp (congrArg Subtype.val h), fun g ↦
      ⟨P.isColimitCokernelCofork.desc (CokernelCofork.ofπ g.1 g.2), Subtype.ext
        (P.isColimitCokernelCofork.fac (CokernelCofork.ofπ g.1 g.2) WalkingParallelPair.one)⟩⟩

/-- The map from the cocycles of degree `n` of $\operatorname{Hom}(P, Y)$ to
$\operatorname{Ext}^n(X, Y)$. -/
noncomputable def extMkLinearMap (n : ℕ) :
    LinearMap.ker (P.homD R₀ Y n) →ₗ[R₀] Ext.{w} X Y n where
  toFun g := P.extMk g.1 (n + 1) rfl g.2
  map_add' g g' := (P.add_extMk g.1 g'.1 (n + 1) rfl g.2 g'.2).symm
  map_smul' a g := (P.smul_extMk a g.1 (n + 1) rfl g.2).symm

/-- Every class of $\operatorname{Ext}^n(X, Y)$ comes from a cocycle. -/
theorem extMkLinearMap_surjective (n : ℕ) : Function.Surjective (P.extMkLinearMap R₀ Y n) := by
  intro α
  obtain ⟨g, hg, rfl⟩ := P.extMk_surjective α (n + 1) rfl
  exact ⟨⟨g, hg⟩, rfl⟩

/-- In positive degrees, a cocycle gives the zero class exactly when it is a coboundary. -/
theorem ker_extMkLinearMap_succ (n : ℕ) :
    LinearMap.ker (P.extMkLinearMap R₀ Y (n + 1)) =
      (P.homCoboundaries R₀ Y (n + 1)).comap (LinearMap.ker (P.homD R₀ Y (n + 1))).subtype := by
  ext g
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  exact (P.extMk_eq_zero_iff g.1 (n + 2) rfl g.2 n rfl).trans
    ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh⟩⟩

/-- The length of $\operatorname{Ext}^n(X, Y)$ is the length of the cocycles modulo the
coboundaries of degree `n` of $\operatorname{Hom}(P, Y)$, for a projective resolution `P` of
`X`. -/
theorem length_ext_eq (n : ℕ) :
    Module.length R₀ (Ext.{w} X Y n) = Module.length R₀ (LinearMap.ker (P.homD R₀ Y n) ⧸
      (P.homCoboundaries R₀ Y n).comap (LinearMap.ker (P.homD R₀ Y n)).subtype) := by
  cases n with
  | zero =>
    have hbot : (P.homCoboundaries R₀ Y 0).comap (LinearMap.ker (P.homD R₀ Y 0)).subtype = ⊥ := by
      rw [homCoboundaries_zero]
      exact LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _)
    exact (Ext.linearEquiv₀.trans ((P.homLinearEquivKerHomD R₀ Y).trans
      (Submodule.quotEquivOfEqBot _ hbot).symm)).length_eq
  | succ n =>
    rw [← ker_extMkLinearMap_succ]
    exact ((P.extMkLinearMap R₀ Y (n + 1)).quotKerEquivOfSurjective
      (P.extMkLinearMap_surjective R₀ Y (n + 1))).length_eq.symm

end CategoryTheory.ProjectiveResolution
