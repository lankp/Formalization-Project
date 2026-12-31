/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerQuotientCohomologyBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.InverseSystemModuleCat
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.AlgebraicAndFormalGeometry.ComparisonInjectivity
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.IdealPowerCohomologySequence

/-!
# The Artin-Rees step of the theorem on formal functions

Let `A` be a ring, `I` an ideal, `X` a scheme over `Spec A`, `F` a module on `X` and `𝓘 = I 𝒪_X`.
Suppose that the images of `Hᵖ(X, 𝓘ᵏ F)` and the kernels of `Hᵖ⁺¹(X, 𝓘ᵏ F) ⟶ Hᵖ⁺¹(X, F)` satisfy
the Artin-Rees property.  Then there is a constant `c` such that

1. the kernel of `Hᵖ(X, F) ⟶ Hᵖ(X, F / 𝓘ⁿ F)` is contained in `Iⁿ⁻ᶜ Hᵖ(X, F)` for `n ≥ c`;
2. the system `n ↦ Hᵖ(X, F / 𝓘ⁿ F)` satisfies the Mittag-Leffler condition;
3. for `k ≥ n + c` the image of `Hᵖ(X, F / 𝓘ᵏ F)` in `Hᵖ(X, F / 𝓘ⁿ F)` is that of `Hᵖ(X, F)`.

## Main definitions

* `cohomologyOverBase`: the group `Hᵖ(X, F)` as a module over `A`.

## Main results

* `range_cohomology_idealPowerQuotientDrop_eq`: the third statement for one `k`.
* `exists_uniform_bound_cohomology_idealPowerQuotient_of_range_le`: the three statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02OA, 02OB
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Cohomology.FormalFunctions

open DCAG.Cohomology.AffineBase DCAG.Algebraization

/-! ### Submodule inclusions and the adic tower -/

/-- The inclusions of nested submodules compose. -/
lemma submoduleInclusion_comp {X : Scheme.{u}} {F : X.Modules} {N₃ N₂ N₁ : F.Submodule}
    (h₃₂ : N₃ ≤ N₂) (h₂₁ : N₂ ≤ N₁) :
    submoduleInclusion h₃₂ ≫ submoduleInclusion h₂₁ = submoduleInclusion (h₃₂.trans h₂₁) :=
  (AlgebraicGeometry.Scheme.Modules.mono_submodule_ι N₁).right_cancellation _ _ <|
    (Category.assoc _ _ _).trans <|
      ((congrArg (submoduleInclusion h₃₂ ≫ ·) (submoduleInclusion_comp_ι h₂₁)).trans
        (submoduleInclusion_comp_ι h₃₂)).trans
          (submoduleInclusion_comp_ι (h₃₂.trans h₂₁)).symm

/-- The transition maps of the system `F / 𝓘ⁿ F` are the projections `F / 𝓘ᵏ F ⟶ F / 𝓘ⁿ F`. -/
lemma adicQuotientSystem_map_eq_idealPowerQuotientDrop {X : Scheme.{u}}
    (I : X.IdealSheafData) (F : X.Modules) {n k : ℕ} (h : n ≤ k) :
    (adicQuotientSystem I F).map (homOfLE h).op = idealPowerQuotientDrop I h F :=
  (cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple I k F).ι)).1 <|
    (quotientMapOfLE_π (idealPowerMultiple_antitone I F h)).trans
      (idealPowerQuotientDrop_π I h F).symm

/-- Let `c ≤ k` and `n ≤ k - c`.  If the kernels of `Hᵖ⁺¹(X, 𝓘ᵏ F) ⟶ Hᵖ⁺¹(X, F)` and
`Hᵖ⁺¹(X, 𝓘ᵏ F) ⟶ Hᵖ⁺¹(X, 𝓘ᵏ⁻ᶜ F)` agree, then `Hᵖ(X, F / 𝓘ᵏ F)` and `Hᵖ(X, F)` have the same image
in `Hᵖ(X, F / 𝓘ⁿ F)`. -/
theorem range_cohomology_idealPowerQuotientDrop_eq {X : Scheme.{u}} (𝓘 : X.IdealSheafData)
    (F : X.Modules) (p : ℕ) {n k c : ℕ} (hnk : n ≤ k) (hn : n ≤ k - c)
    (hker : LinearMap.ker (((moduleGlobalSections X).rightDerived (p + 1)).map
        (idealPowerMultiple 𝓘 k F).ι).hom =
      LinearMap.ker (((moduleGlobalSections X).rightDerived (p + 1)).map
        (submoduleInclusion (idealPowerMultiple_antitone 𝓘 F (Nat.sub_le k c)))).hom) :
    LinearMap.range (((moduleGlobalSections X).rightDerived p).map
        (idealPowerQuotientDrop 𝓘 hnk F)).hom =
      LinearMap.range (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple 𝓘 n F).ι)).hom := by
  have apply_comp {M N P : ModuleCat.{u} Γ(X, ⊤)} {φ : M ⟶ N} {ψ : N ⟶ P} {χ : M ⟶ P}
      (e : φ ≫ ψ = χ) (x : M) : ψ.hom (φ.hom x) = χ.hom x :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 e) x
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hz : (idealPowerδ 𝓘 F k p).hom x ∈
        LinearMap.ker (((moduleGlobalSections X).rightDerived (p + 1)).map
          (idealPowerMultiple 𝓘 k F).ι).hom :=
      (exact_δ_cohomology_idealPowerMultiple 𝓘 F k p).apply_apply_eq_zero x
    rw [hker, LinearMap.mem_ker] at hz
    have hfac := (Functor.map_comp ((moduleGlobalSections X).rightDerived (p + 1)) _ _).symm.trans
      (congrArg _ (submoduleInclusion_comp
        (idealPowerMultiple_antitone 𝓘 F (Nat.sub_le k c)) (idealPowerMultiple_antitone 𝓘 F hn)))
    refine (exact_cohomology_idealPowerQuotient_δ 𝓘 F n p _).1 ?_
    refine (apply_comp (idealPowerδ_naturality 𝓘 F p hnk) x).trans
      ((apply_comp hfac ((idealPowerδ 𝓘 F k p).hom x)).symm.trans ?_)
    rw [hz, map_zero]
  · rw [← idealPowerQuotientDrop_π 𝓘 hnk F, Functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _

/-! ### Cohomology as a module over the base ring -/

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The homomorphism from `A` to the global functions of a scheme over `Spec A`. -/
abbrev baseRingHom : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

/-- The group `Hᵖ(X, F)` as a module over `A`. -/
abbrev cohomologyOverBase (p : ℕ) (F : X.Modules) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (baseRingHom A f)).obj
    (((moduleGlobalSections X).rightDerived p).obj F)

/-- The homomorphism of `A`-modules `Hᵖ(X, F) ⟶ Hᵖ(X, G)` of a homomorphism `F ⟶ G`. -/
abbrev cohomologyOverBaseMap (p : ℕ) {F G : X.Modules} (φ : F ⟶ G) :
    cohomologyOverBase A f p F ⟶ cohomologyOverBase A f p G :=
  (ModuleCat.restrictScalars (baseRingHom A f)).map
    (((moduleGlobalSections X).rightDerived p).map φ)

variable (I : Ideal A) (F : X.Modules) (p : ℕ)

/-- Suppose that in every degree `q` the image of `H^q(X, 𝓘ᵏ F)` lies in `Iᵏ⁻ᶜ H^q(X, F)` and that
`H^q(X, 𝓘ᵏ F) ⟶ H^q(X, F)` and `H^q(X, 𝓘ᵏ F) ⟶ H^q(X, 𝓘ᵏ⁻ᶜ F)` have the same kernel, for all `k ≥ c`
and a constant `c` that depends on `q`.  Then there is a `c` such that the kernel of
`Hᵖ(X, F) ⟶ Hᵖ(X, F / 𝓘ⁿ F)` lies in `Iⁿ⁻ᶜ Hᵖ(X, F)` for `n ≥ c`, the system `Hᵖ(X, F / 𝓘ⁿ F)`
satisfies the Mittag-Leffler condition, and `Hᵖ(X, F / 𝓘ᵏ F)` and `Hᵖ(X, F)` have the same image in
`Hᵖ(X, F / 𝓘ⁿ F)` for `k ≥ n + c`. -/
theorem exists_uniform_bound_cohomology_idealPowerQuotient_of_range_le
    (hImage : ∀ q : ℕ, ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      LinearMap.range (cohomologyOverBaseMap A f q
          (idealPowerMultiple (baseIdealSheaf A I f) k F).ι).hom ≤
        I ^ (k - c) • (⊤ : Submodule A (cohomologyOverBase A f q F)))
    (hKernel : ∀ q : ℕ, ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      LinearMap.ker (((moduleGlobalSections X).rightDerived q).map
          (idealPowerMultiple (baseIdealSheaf A I f) k F).ι).hom =
        LinearMap.ker (((moduleGlobalSections X).rightDerived q).map
          (submoduleInclusion (idealPowerMultiple_antitone (baseIdealSheaf A I f) F
            (Nat.sub_le k c)))).hom) :
    ∃ c : ℕ,
      (∀ n : ℕ, c ≤ n →
          LinearMap.ker (cohomologyOverBaseMap A f p
              (cokernel.π (C := X.Modules)
                (idealPowerMultiple (baseIdealSheaf A I f) n F).ι)).hom ≤
            I ^ (n - c) • (⊤ : Submodule A (cohomologyOverBase A f p F))) ∧
        IsMittagLefflerCategorical
          (adicQuotientSystem (baseIdealSheaf A I f) F ⋙
            (moduleGlobalSections X).rightDerived p) ∧
        ∀ n k : ℕ, (hk : n + c ≤ k) →
          LinearMap.range (((moduleGlobalSections X).rightDerived p).map
              (idealPowerQuotientDrop (baseIdealSheaf A I f)
                ((Nat.le_add_right n c).trans hk) F)).hom =
            LinearMap.range (((moduleGlobalSections X).rightDerived p).map
              (cokernel.π (C := X.Modules)
                (idealPowerMultiple (baseIdealSheaf A I f) n F).ι)).hom := by
  obtain ⟨c₂, hc₂⟩ := hImage p
  obtain ⟨c₃, hc₃⟩ := hKernel (p + 1)
  set 𝓘 := baseIdealSheaf A I f
  have key (n k : ℕ) (hnk : n ≤ k) (hk : n + max c₂ c₃ ≤ k) :=
    range_cohomology_idealPowerQuotientDrop_eq 𝓘 F p hnk (by lia) (hc₃ k (by lia))
  refine ⟨max c₂ c₃, fun n hn x hx ↦ ?_, ?_, fun n k hk ↦ key n k _ hk⟩
  · have hx' : x ∈ LinearMap.ker (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple 𝓘 n F).ι)).hom := hx
    rw [ker_cohomology_idealPowerQuotient_eq_range] at hx'
    exact Submodule.smul_mono_left
      (Ideal.pow_le_pow_right (Nat.sub_le_sub_left (le_max_left c₂ c₃) n))
      (hc₂ n ((le_max_left c₂ c₃).trans hn) hx')
  · refine isMittagLefflerCategorical_of_range_eq_submodule _ (fun i ↦ i + max c₂ c₃)
      (fun i ↦ Nat.le_add_right i _)
      (fun i ↦ LinearMap.range (((moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple 𝓘 i F).ι)).hom) fun i k hbi hik ↦ ?_
    have h : (adicQuotientSystem 𝓘 F ⋙ (moduleGlobalSections X).rightDerived p).map
          (homOfLE hik).op =
        ((moduleGlobalSections X).rightDerived p).map (idealPowerQuotientDrop 𝓘 hik F) :=
      congrArg (((moduleGlobalSections X).rightDerived p).map)
        (adicQuotientSystem_map_eq_idealPowerQuotientDrop 𝓘 F hik)
    rw [h]
    exact key i k hik hbi

end DCAG.Cohomology.FormalFunctions
