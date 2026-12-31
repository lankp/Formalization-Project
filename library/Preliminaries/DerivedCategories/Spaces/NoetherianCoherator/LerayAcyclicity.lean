/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/LerayAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.MayerVietorisDegreeOne

/-!
# Higher direct images of a direct image

Let `j` and `h` be left exact functors, where `j` preserves injective objects, and let
`R^q j(M) = 0` for `q ≥ 1`. If `R^p(j ⋙ h)(M) = 0` for some `p ≥ 1`, then `R^p h(j M) = 0`.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_succ_iff_of_shortExact`: dimension shifting.
* `CategoryTheory.Functor.isZero_rightDerived_map_of_comp`: the statement above.
* `AlgebraicGeometry.Space.isZero_rightDerived_modulePushforward_obj_of_isEtale`: the case of an
  étale morphism of algebraic spaces followed by any morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace CategoryTheory.Functor

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [EnoughInjectives A] [EnoughInjectives A']

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence with `R^p F(X₂) = R^{p+1} F(X₂) = 0`. Then
`R^{p+1} F(X₁) = 0` if and only if `R^p F(X₃) = 0`. -/
theorem isZero_rightDerived_succ_iff_of_shortExact (F : A ⥤ B) [F.Additive]
    {S : ShortComplex A} (hS : S.ShortExact) (p : ℕ)
    (h₁ : IsZero ((F.rightDerived p).obj S.X₂)) (h₂ : IsZero ((F.rightDerived (p + 1)).obj S.X₂)) :
    IsZero ((F.rightDerived (p + 1)).obj S.X₁) ↔ IsZero ((F.rightDerived p).obj S.X₃) := by
  let := HasDerivedCategory.standard A
  let := HasDerivedCategory.standard B
  let D := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F
  have hmono : Mono (D.δ hS p) := (D.exact_δ₁ hS p).mono_g (h₁.eq_of_src _ _)
  have hepi : Epi (D.δ hS p) := (D.exact_δ₂ hS p).epi_f (h₂.eq_of_tgt _ _)
  have : IsIso (D.δ hS p) := isIso_of_mono_of_epi _
  exact (asIso (D.δ hS p)).isZero_iff.symm

omit [EnoughInjectives A] in
/-- If `j` is left exact and `R¹j` vanishes at the first term of a short exact sequence, then the
image of the sequence under `j` is short exact. -/
private lemma shortExact_map_of_isZero_rightDerived_one (j : A' ⥤ A) [j.Additive]
    [PreservesFiniteLimits j] {S : ShortComplex A'} (hS : S.ShortExact)
    (h : IsZero ((j.rightDerived 1).obj S.X₁)) : (S.map j).ShortExact := by
  let := HasDerivedCategory.standard A'
  let := HasDerivedCategory.standard A
  let D := DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives j
  have := hS.mono_f
  exact {
    exact := hS.exact.map_of_mono_of_preservesKernel j hS.mono_f inferInstance
    mono_f := inferInstanceAs (Mono (j.map S.f))
    epi_g := epi_map_of_epi_rightDerived_zero_map j S.g
      ((D.exact_δ₁ hS 0).epi_f (h.eq_of_tgt _ _)) }

/-- Let `j` and `h` be left exact functors, where `j` preserves injective objects, and let `M`
satisfy `R^q j(M) = 0` for all `q ≥ 1`. If `R^p(j ⋙ h)(M) = 0` for some `p ≥ 1`, then
`R^p h(j M) = 0`. -/
theorem isZero_rightDerived_map_of_comp (j : A' ⥤ A) [j.Additive] [PreservesFiniteLimits j]
    [j.PreservesInjectiveObjects] (h : A ⥤ B) [h.Additive] [PreservesFiniteLimits h] :
    ∀ (p : ℕ) (M : A'), (∀ q : ℕ, IsZero ((j.rightDerived (q + 1)).obj M)) →
      IsZero (((j ⋙ h).rightDerived (p + 1)).obj M) →
        IsZero ((h.rightDerived (p + 1)).obj (j.obj M)) := by
  intro p
  induction p with
  | zero => exact fun M _ hM ↦ isZero_rightDerived_one_map_of_comp j h M hM
  | succ p ih =>
    intro M hj hM
    let ι := Injective.ι M
    let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel ι }
    have hjQ (q : ℕ) : IsZero ((j.rightDerived (q + 1)).obj (cokernel ι)) :=
      (isZero_rightDerived_succ_iff_of_shortExact j hS (q + 1)
        (isZero_rightDerived_obj_injective_succ j q _)
        (isZero_rightDerived_obj_injective_succ j (q + 1) _)).1 (hj (q + 1))
    have hFQ : IsZero (((j ⋙ h).rightDerived (p + 1)).obj (cokernel ι)) :=
      (isZero_rightDerived_succ_iff_of_shortExact (j ⋙ h) hS (p + 1)
        ((j ⋙ h).isZero_rightDerived_obj_injective_succ p (Injective.under M))
        ((j ⋙ h).isZero_rightDerived_obj_injective_succ (p + 1) _)).1 hM
    have : Injective (S.map j).X₂ := j.injective_obj (Injective.under M)
    exact (isZero_rightDerived_succ_iff_of_shortExact h
      (shortExact_map_of_isZero_rightDerived_one j hS (hj 0)) (p + 1)
      (h.isZero_rightDerived_obj_injective_succ p _)
      (h.isZero_rightDerived_obj_injective_succ (p + 1) _)).2 (ih (cokernel ι) hjQ hFQ)

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  isGrothendieckAbelian_modules

attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `j : Y ⟶ X` be an étale morphism of algebraic spaces, `f : X ⟶ Z` a morphism, and `M` a
module on `Y` with `R^q j_* M = 0` for `q ≥ 1`. If `R^{p+1}(j ≫ f)_* M = 0`, then
`R^{p+1} f_*(j_* M) = 0`. -/
theorem isZero_rightDerived_modulePushforward_obj_of_isEtale {X Y Z : AlgebraicSpaces B S hS}
    (j : Y ⟶ X) (hj : IsEtale B S hS j.hom) (f : X ⟶ Z) (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hj0 : ∀ q : ℕ, IsZero (((modulePushforward B S hS j).rightDerived (q + 1)).obj M)) (p : ℕ)
    (hp : IsZero (((modulePushforward B S hS (j ≫ f)).rightDerived (p + 1)).obj M)) :
    IsZero (((modulePushforward B S hS f).rightDerived (p + 1)).obj
      ((modulePushforward B S hS j).obj M)) := by
  have := preservesInjectiveObjects_modulePushforward_of_isEtale B S hS j hj
  have := preservesFiniteLimits_modulePushforward B S hS j
  have := preservesFiniteLimits_modulePushforward B S hS f
  exact Functor.isZero_rightDerived_map_of_comp _ _ p M hj0 <|
    hp.of_iso ((DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
      (modulePushforwardCompIso B S hS j f) (p + 1)).app M)

end AlgebraicGeometry.Space

end
