/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.IsoDerived
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.ProjectiveSpaceDualizing.ModelTransport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPullbackTensorSingle
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.DerivedPushforwardTwist

/-!
# The derived direct image of a module with at most one higher direct image

Let $f \colon X \to Y$ be a morphism of schemes and $M$ a module on $X$.

## Main results

* `DCAG.Duality.isZero_derivedPushforward_single`: if all $R^kf_*M$ vanish, then
  $\mathbf{R}f_*M = 0$.
* `DCAG.Duality.nonempty_derivedPushforward_single_iso`: if only $R^nf_*M$ is not zero, then
  $\mathbf{R}f_*M \cong R^nf_*M[-n]$.
* `DCAG.Duality.nonempty_derivedPushforward_pullback_iso`: invariance under isomorphisms of `X`.
-/

public noncomputable section

open DCAG CategoryTheory Limits AlgebraicGeometry Pretriangulated
open DCAG.Duality.DerivedPushforward

universe w u

namespace DCAG.Duality

section General

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w} Y.Modules] (M : X.Modules)

/-- If all higher direct images of `M` vanish, so does its derived pushforward. -/
theorem isZero_derivedPushforward_single
    (h : ∀ k : ℕ, IsZero (((Scheme.Modules.pushforward f).rightDerived k).obj M)) :
    IsZero ((derivedPushforward.{w} f).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  refine SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj _ fun q ↦ ?_
  rcases lt_or_ge q 0 with hq | hq
  · exact isZero_homology_derivedPushforward_of_neg _ _ q hq
  · lift q to ℕ using hq
    obtain ⟨e⟩ := nonempty_homology_derivedPushforward_iso_rightDerived.{w} f M q
    exact (h q).of_iso e

/-- If only the direct image `R^n f_* M` is not zero, the derived pushforward of `M` is that
module in degree `n`. -/
theorem nonempty_derivedPushforward_single_iso (n : ℕ)
    (h : ∀ k : ℕ, k ≠ n → IsZero (((Scheme.Modules.pushforward f).rightDerived k).obj M))
    {N : Y.Modules} (e : ((Scheme.Modules.pushforward f).rightDerived n).obj M ≅ N) :
    Nonempty ((derivedPushforward.{w} f).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules (n : ℤ)).obj N) := by
  set K := (derivedPushforward.{w} f).obj ((DerivedCategory.singleFunctor _ 0).obj M)
  have hK (q : ℤ) (hq : q ≠ n) : IsZero ((DerivedCategory.homologyFunctor Y.Modules q).obj K) := by
    rcases lt_or_ge q 0 with hq' | hq'
    · exact isZero_homology_derivedPushforward_of_neg _ _ q hq'
    · lift q to ℕ using hq'
      obtain ⟨t⟩ := nonempty_homology_derivedPushforward_iso_rightDerived.{w} f M q
      exact (h q (by exact_mod_cast hq)).of_iso t
  have : K.IsGE (n : ℤ) := (DerivedCategory.isGE_iff K _).2 fun i hi ↦ hK i (by lia)
  have : K.IsLE (n : ℤ) := (DerivedCategory.isLE_iff K _).2 fun i hi ↦ hK i (by lia)
  obtain ⟨Y', ⟨e'⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K (n : ℤ)
  obtain ⟨t⟩ := nonempty_homology_derivedPushforward_iso_rightDerived.{w} f M n
  exact ⟨e' ≪≫ (DerivedCategory.singleFunctor Y.Modules _).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso Y.Modules (n : ℤ)).app Y').symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules (n : ℤ)).mapIso e'.symm ≪≫ t ≪≫ e)⟩

end General

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The derived direct image of a quasi-coherent module does not change under an isomorphism of the
source. -/
theorem nonempty_derivedPushforward_pullback_iso {P P' S : Scheme.{u}} (b : P ⟶ P') [IsIso b]
    (p : P ⟶ S) (p' : P' ⟶ S) (h : b ≫ p' = p) (M : P'.Modules) [M.IsQuasicoherent] :
    Nonempty ((derivedPushforward p).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((Scheme.Modules.pullback b).obj M)) ≅
      (derivedPushforward p').obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  subst h
  have : ((Scheme.Modules.pullback b).obj M).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback b M inferInstance
  have : IsIso (Scheme.Modules.pullbackPushforwardAdjunction b).unit :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.isIso_pullbackPushforwardAdjunction_unit b
  exact ⟨((derivedPushforwardCompIso b p').app _).symm ≪≫ (derivedPushforward p').mapIso
    (ProjectiveSpaceDualizing.derivedPushforwardSingleIsoOfIsAffineHom b _ 0 ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        ((asIso (Scheme.Modules.pullbackPushforwardAdjunction b).unit).symm.app M))⟩

end DCAG.Duality
