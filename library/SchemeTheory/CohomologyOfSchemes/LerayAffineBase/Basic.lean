/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LerayAffineBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Leray
public import Preliminaries.HomologicalAlgebra.HigherDirectImage.DimensionShifting
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.QcohInduction.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist

/-!
# Cohomology and higher direct images over an affine base

Let `f : X ⟶ Y` be a morphism of schemes and `ℱ` a module on `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.LerayAffineBase.hdi`: the higher direct image `Rᑫ f_* ℱ`, `q : ℕ`.
* `DCAG.AlgebraicGeometry.LerayAffineBase.HasAcyclicDirectImages`: the property that every `Rᑫ f_*
  ℱ` has no cohomology in positive degrees.

## Main results

* `DCAG.AlgebraicGeometry.LerayAffineBase.isZero_hgroup_of_isZero_hdi`: if `ℱ` has this property and
  `Rᑫ f_* ℱ = 0` for `q ≥ n`, then `Hᵖ(X, ℱ) = 0` for `p ≥ n`, `p > 0`.
* `DCAG.AlgebraicGeometry.LerayAffineBase.hasAcyclicDirectImages_of_isAffine`: quasi-coherent
  modules have this property if `Y` is affine and `f` is quasi-compact and quasi-separated.

## References

* [Stacks Project, Tag 01F4](https://stacks.math.columbia.edu/tag/01F4)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u v

open DCAG.HighTwistDevissage (isZero_obj_X₁_succ isZero_obj_X₂ isZero_obj_X₃)

namespace DCAG.AlgebraicGeometry.LerayAffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

-- For modules over `X.ringCatSheaf`: an abelian category with enough injectives.
attribute [local instance] _root_.DCAG.SchemeCohomology.sheafOfModules_abelian
  _root_.DCAG.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The higher direct image `Rᑫ f_* F`, `q : ℕ`; reducible, as it is only an abbreviation. -/
abbrev hdi (q : ℕ) (F : X.Modules) : Y.Modules :=
  ((Scheme.Modules.pushforward f).rightDerived q).obj F

/-- The cohomology of modules on a scheme as a cohomological `δ`-functor. -/
abbrev secDelta (Z : Scheme.{u}) :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (secF Z.ringCatSheaf (⊤ : Opens Z.carrier))

/-- The degree-`n` part of `secDelta` is the cohomology functor `Hⁿ(Z, -)`. -/
theorem secDelta_functor (Z : Scheme.{u}) (n : ℕ) :
    (secDelta Z).functor n = Hfunctor Z.ringCatSheaf ⊤ n :=
  rfl

/-! ### Vanishing on injectives -/

/-- The higher direct images of an injective module vanish in positive degrees. -/
theorem isZero_hdi_injective (q : ℕ) (I : X.Modules) (hI : Injective I) :
    IsZero (hdi f (q + 1) I) :=
  have := hI
  Functor.isZero_rightDerived_obj_injective_succ (Scheme.Modules.pushforward f) q I

/-- The cohomology of an injective module vanishes in positive degrees. -/
theorem isZero_hgroup_injective (p : ℕ) (I : X.Modules) (hI : Injective I) :
    IsZero (Hgroup X.ringCatSheaf ⊤ (p + 1) I) :=
  @Functor.isZero_rightDerived_obj_injective_succ _ _ _ _ _ _ _
    (secF X.ringCatSheaf ⊤) _ p I hI

/-- Let `F ≅ G`.  If `Hᵖ(Y, F) = 0`, then `Hᵖ(Y, G) = 0`. -/
private theorem isZero_hgroup_of_iso {p : ℕ} {G H : Y.Modules} (e : G ≅ H)
    (h : IsZero (Hgroup Y.ringCatSheaf ⊤ p H)) : IsZero (Hgroup Y.ringCatSheaf ⊤ p G) :=
  h.of_iso ((Hfunctor Y.ringCatSheaf ⊤ p).mapIso e)

/-- The direct image of an injective module has no cohomology in positive degrees. -/
theorem isZero_hgroup_pushforward_injective (p : ℕ) (hp : 0 < p) (I : X.Modules)
    (hI : Injective I) :
    IsZero (Hgroup Y.ringCatSheaf ⊤ p ((Scheme.Modules.pushforward f).obj I)) := by
  have h := DCAG.LeraySections.rightAcyclic_secF_schemePushforward_obj f ⊤ I hI
  have h2 := ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    (secF Y.ringCatSheaf ⊤) _).2 inferInstance).1 h (p : ℤ) (by exact_mod_cast hp)
  exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff _ rfl _).1 h2

/-- For an injective module `ℐ`, `R⁰ f_* ℐ` has no cohomology in positive degrees. -/
theorem isZero_hgroup_hdi_zero_injective (p : ℕ) (hp : 0 < p) (I : X.Modules)
    (hI : Injective I) : IsZero (Hgroup Y.ringCatSheaf ⊤ p (hdi f 0 I)) :=
  isZero_hgroup_of_iso ((Functor.rightDerivedZeroIsoSelf (Scheme.Modules.pushforward f)).app I)
    (isZero_hgroup_pushforward_injective f p hp I hI)

/-! ### The acyclicity hypothesis -/

/-- Every higher direct image of `ℱ` has no cohomology in positive degrees. -/
def HasAcyclicDirectImages (F : X.Modules) : Prop :=
  ∀ q p : ℕ, 0 < p → IsZero (Hgroup Y.ringCatSheaf ⊤ p (hdi f q F))

/-! ### The dévissage step -/

/-- Let `A ⟶ B ⟶ C ⟶ D ⟶ 0` be exact.  Then `0 ⟶ coker (A ⟶ B) ⟶ C ⟶ D ⟶ 0` is exact. -/
private theorem shortExact_cokernel_desc {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C D : 𝒜}
    {u : A ⟶ B} {v : B ⟶ C} {δ : C ⟶ D} [Epi δ] {huv : u ≫ v = 0} {hvδ : v ≫ δ = 0}
    (h₁ : (ShortComplex.mk u v huv).Exact) (h₂ : (ShortComplex.mk v δ hvδ).Exact) :
    ∃ h, (ShortComplex.mk (cokernel.desc u v huv) δ h).ShortExact := by
  have h : cokernel.desc u v huv ≫ δ = 0 := by
    rw [← cancel_epi (cokernel.π u), cokernel.π_desc_assoc, hvδ, comp_zero]
  have : Mono (cokernel.desc u v huv) := h₁.mono_cokernelDesc
  refine ⟨h, ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance⟩
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    ({ τ₁ := cokernel.π u, τ₂ := 𝟙 C, τ₃ := 𝟙 D } :
      ShortComplex.mk v δ hvδ ⟶ ShortComplex.mk (cokernel.desc u v huv) δ h)).1 h₂

section Devissage

variable {S : ShortComplex X.Modules}

/-- Let `0 → ℱ → ℐ → 𝒬 → 0` be a short exact sequence with `ℐ` injective.  The connecting morphism
`Rᑫ⁺¹ f_* 𝒬 ⟶ Rᑫ⁺² f_* ℱ` is an isomorphism. -/
theorem isIso_pushDelta_δ (hS : S.ShortExact) (hinj : Injective S.X₂) (q : ℕ) :
    IsIso ((HigherDirectImage.pushforwardDeltaFunctor f).δ hS (q + 1)) := by
  have := (HigherDirectImage.pushforwardDeltaFunctor f).mono_δ_of_map_g_eq_zero hS (q + 1)
    ((isZero_hdi_injective f q S.X₂ hinj).eq_zero_of_src _)
  have := (HigherDirectImage.pushforwardDeltaFunctor f).epi_δ_of_map_f_eq_zero hS (q + 1)
    ((isZero_hdi_injective f (q + 1) S.X₂ hinj).eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

/-- Let `0 → ℱ → ℐ → 𝒬 → 0` be a short exact sequence with `ℐ` injective.  The isomorphism `Rᑫ⁺¹ f_*
𝒬 ≅ Rᑫ⁺² f_* ℱ`. -/
def hdiδIso (hS : S.ShortExact) (hinj : Injective S.X₂) (q : ℕ) :
    ((HigherDirectImage.pushforwardDeltaFunctor f).functor (q + 1)).obj S.X₃ ≅
      ((HigherDirectImage.pushforwardDeltaFunctor f).functor (q + 1 + 1)).obj S.X₁ :=
  have := isIso_pushDelta_δ f hS hinj q
  asIso ((HigherDirectImage.pushforwardDeltaFunctor f).δ hS (q + 1))

/-- Let `0 → ℱ → ℐ → 𝒬 → 0` be a short exact sequence with `ℐ` injective.  If `Rᑫ⁺² f_* ℱ = 0`, then
`Rᑫ⁺¹ f_* 𝒬 = 0`. -/
theorem isZero_hdi_X₃_of_isZero_hdi_X₁ (hS : S.ShortExact) (hinj : Injective S.X₂) (q : ℕ)
    (h : IsZero (hdi f (q + 1 + 1) S.X₁)) : IsZero (hdi f (q + 1) S.X₃) :=
  h.of_iso (hdiδIso f hS hinj q)

/-- Let `0 → ℱ → ℐ → 𝒬 → 0` be a short exact sequence with `ℐ` injective.  If `Hᵐ(X, 𝒬) = 0`, then
`Hᵐ⁺¹(X, ℱ) = 0`. -/
theorem isZero_hgroup_succ_of_isZero_hgroup (hS : S.ShortExact) (hinj : Injective S.X₂) (m : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ m S.X₃)) :
    IsZero (Hgroup X.ringCatSheaf ⊤ (m + 1) S.X₁) := by
  have hz := isZero_obj_X₁_succ (secDelta X) hS m
    (isZero_hgroup_injective m S.X₂ hinj) h
  rwa [secDelta_functor] at hz

/-- Let `0 → ℱ → ℐ → 𝒬 → 0` be a short exact sequence with `ℐ` injective.  If every higher direct
image of `ℱ` has no cohomology in positive degrees, then the same holds for `𝒬`. -/
theorem hasAcyclicDirectImages_X₃ (hS : S.ShortExact) (hinj : Injective S.X₂)
    (h₁ : HasAcyclicDirectImages f S.X₁) : HasAcyclicDirectImages f S.X₃ := by
  intro q p hp
  match q with
  | q + 1 =>
      exact isZero_hgroup_of_iso (hdiδIso f hS hinj q) (h₁ (q + 1 + 1) p hp)
  | 0 =>
      let u := ((HigherDirectImage.pushforwardDeltaFunctor f).functor 0).map S.f
      have : Mono u := (HigherDirectImage.pushforwardDeltaFunctor f).mono_map_f hS
      have : Epi ((HigherDirectImage.pushforwardDeltaFunctor f).δ hS 0) :=
        (HigherDirectImage.pushforwardDeltaFunctor f).epi_δ_of_map_f_eq_zero hS 0
          ((isZero_hdi_injective f 0 S.X₂ hinj).eq_zero_of_tgt _)
      have h₂ : (ShortComplex.mk u (cokernel.π u) (cokernel.condition u)).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u))
          inferInstance inferInstance
      obtain ⟨_, h₃⟩ := shortExact_cokernel_desc
        ((HigherDirectImage.pushforwardDeltaFunctor f).exact_map hS 0)
        ((HigherDirectImage.pushforwardDeltaFunctor f).exact_δ₁ hS 0)
      exact isZero_obj_X₂ (secDelta Y) h₃ p (isZero_obj_X₃ (secDelta Y) h₂ p
        (isZero_hgroup_hdi_zero_injective f p hp S.X₂ hinj) (h₁ 0 (p + 1) (by lia))) (h₁ 1 p hp)

end Devissage

/-! ### The degeneration -/

/-- Let `ℱ` be a module on `X` whose higher direct images have no cohomology in positive degrees.
If `Rᑫ f_* ℱ = 0` for `q ≥ n`, then `Hᵖ(X, ℱ) = 0` for `p ≥ n` with `p > 0`. -/
theorem isZero_hgroup_of_isZero_hdi (n : ℕ) :
    ∀ F : X.Modules, HasAcyclicDirectImages f F →
      (∀ q : ℕ, 0 < q → n ≤ q → IsZero (hdi f q F)) →
        ∀ p : ℕ, 0 < p → n ≤ p → IsZero (Hgroup X.ringCatSheaf ⊤ p F) := by
  induction n with
  | zero =>
      intro F hA hvan p hp _
      exact (isZero_hgroup_of_iso
        ((Functor.rightDerivedZeroIsoSelf (Scheme.Modules.pushforward f)).app F).symm
          (hA 0 p hp)).of_iso
        (DCAG.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages f
          (fun q hq ↦ hvan q hq (Nat.zero_le q)) p)
  | succ n ih =>
      intro F hA hvan p hp hnp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ih F hA (fun q hq _ ↦ hvan q hq hq) p hp (Nat.zero_le p)
      set S : ShortComplex X.Modules :=
        ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
          (cokernel.condition _) with hSdef
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
          mono_f := inferInstance
          epi_g := inferInstance }
      have hinj : Injective S.X₂ := Injective.injective_under F
      have hvan₃ : ∀ q : ℕ, 0 < q → n ≤ q → IsZero (hdi f q S.X₃) := by
        intro q hq hnq
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
        exact isZero_hdi_X₃_of_isZero_hdi_X₁ f hS hinj q'
          (hvan (q' + 1 + 1) (by lia) (by lia))
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by lia⟩
      have hQ := ih S.X₃ (hasAcyclicDirectImages_X₃ f hS hinj hA) hvan₃ m (by lia) (by lia)
      exact isZero_hgroup_succ_of_isZero_hgroup hS hinj m hQ

/-- Let `Y` be affine, `f` quasi-compact and quasi-separated and `ℱ` quasi-coherent.  The higher
direct images of `ℱ` have no cohomology in positive degrees. -/
theorem hasAcyclicDirectImages_of_isAffine [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules) [F.IsQuasicoherent] : HasAcyclicDirectImages f F := by
  intro q p hp
  have : (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj F).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage f F
      (q : ℤ)
  exact isZero_hgroup_of_iso
    ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) q).app F)
    (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffine Y
      (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj F) p hp)

/-- Let `Y` be affine, `f` quasi-compact and quasi-separated and `ℱ` quasi-coherent.  If `Rᑫ f_* ℱ =
0` for `q ≥ n`, then `Hᵖ(X, ℱ) = 0` for `p ≥ n` with `p > 0`. -/
theorem isZero_hgroup_of_isZero_rightDerivedPlus [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
    (n : ℕ) (F : X.Modules) [F.IsQuasicoherent]
    (hvan : ∀ q : ℕ, n ≤ q →
      IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus (q : ℤ)).obj F))
    (p : ℕ) (hp : 0 < p) (hnp : n ≤ p) : IsZero (Hgroup X.ringCatSheaf ⊤ p F) :=
  isZero_hgroup_of_isZero_hdi f n F (hasAcyclicDirectImages_of_isAffine f F)
    (fun q _ hnq ↦
      (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff _ rfl F).1 (hvan q hnq)) p hp hnp

end DCAG.AlgebraicGeometry.LerayAffineBase

end
