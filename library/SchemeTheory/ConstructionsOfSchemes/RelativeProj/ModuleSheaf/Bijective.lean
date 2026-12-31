/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Bijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.ComapOpens
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Fibre

/-!
# The sheaf of a degreewise localization of a graded module

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree
zero in every degree, and `f : M → N` a `φ`-semilinear map of graded modules with the same
property.  Then the map from the sections of `M~` over an open `W` of `Proj 𝒜` on which `g` does not
vanish to those of `N~` over its inverse image is bijective.

## Main results

* `DCAG.ProjModuleComparison.bijective_sectionsMap`

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization
open scoped DCAG.GradedLocalization

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjModuleComparison

variable {A B M N : Type u} {σ τ μ ν : Type u}
  [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike μ M] [AddSubgroupClass μ M] [SetLike ν N] [AddSubgroupClass ν N]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {ℳ : ℤ → μ} {𝒩 : ℤ → ν} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul ℬ 𝒩]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)
  (f : M →ₛₗ[φ.toRingHom] N) (hf : ∀ (i : ℤ) {m : M}, m ∈ ℳ i → f m ∈ 𝒩 i) {g : A}

omit [AddSubgroupClass μ M] [DirectSum.Decomposition ℳ] in
/-- Multiplication by a power of an element of degree zero preserves degrees. -/
private theorem pow_smul_mem_grading (hg : g ∈ 𝒜 0) (j : ℕ) {x : M} {i : ℤ} (hx : x ∈ ℳ i) :
    g ^ j • x ∈ ℳ i := by
  have hgj : g ^ j ∈ 𝒜 0 := by simpa using SetLike.pow_mem_graded j hg
  have hmem : g ^ j • x ∈ ℳ ((0 : ℕ) +ᵥ i) := SetLike.GradedSMul.smul_mem hgj hx
  have hvadd : ((0 : ℕ) +ᵥ i) = i := by
    change ((0 : ℕ) : ℤ) + i = i
    simp
  rwa [hvadd] at hmem

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- If `f m' = (φ g)ⁱ m` and `φ s' = (φ g)ⁱ s`, the map of localized modules sends `m' / s'` to
`m / s`. -/
private theorem localizedModuleMap_mk_eq {I : Ideal A} [I.IsPrime] {J : Ideal B} [J.IsPrime]
    (hIJ : I = J.comap φ.toRingHom) {m' : M} {s' : A} {m : N} {s : B} {i : ℕ}
    (hs' : s' ∈ I.primeCompl) (hs : s ∈ J.primeCompl)
    (hmeq : f m' = φ g ^ i • m) (hseq : φ s' = φ g ^ i * s) :
    localizedModuleMap φ f I J hIJ (LocalizedModule.mk m' ⟨s', hs'⟩)
      = LocalizedModule.mk m ⟨s, hs⟩ := by
  rw [localizedModuleMap_mk]
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, coe_localizedDenomMap, hmeq, hseq, smul_smul]
  exact congrArg (fun c : B ↦ c • m) (mul_comm _ _)

omit [AddSubgroupClass μ M] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] in
/-- Let `b` be a section of `N~` over the inverse image of `W`.  At every point `x` of `W` there is
an element of the localization of `M` whose image is the value of `b` at the points over `x`. -/
private theorem exists_fibre_localizedModuleMap_eq (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal)
    (b : moduleSections ℬ 𝒩 (W.comap (ProjectiveSpectrum.comap φ hφ)))
    (x : W) :
    ∃ z : ModuleFiber (M := M) 𝒜 x.1,
      ∀ (y : W.comap (ProjectiveSpectrum.comap φ hφ))
        (_ : ProjectiveSpectrum.comapFun φ hφ y.1 = x.1)
        (hIJ : x.1.asHomogeneousIdeal.toIdeal
          = y.1.asHomogeneousIdeal.toIdeal.comap φ.toRingHom),
        localizedModuleMap φ f x.1.asHomogeneousIdeal.toIdeal
          y.1.asHomogeneousIdeal.toIdeal hIJ z = b.1 y := by
  obtain ⟨y₀, hy₀⟩ := DCAG.ProjTwistComparison.exists_comapFun_eq φ h hg hφ (hW x)
  have hy₀W : ProjectiveSpectrum.comapFun φ hφ y₀ ∈ W := hy₀ ▸ x.2
  obtain ⟨z, hz⟩ := surjective_localizedModuleMap φ f x.1.asHomogeneousIdeal.toIdeal
    y₀.asHomogeneousIdeal.toIdeal h hmod
    (DCAG.ProjTwistComparison.ideal_eq_comap_of_comapFun_eq φ hφ hy₀)
    (b.1 ⟨y₀, hy₀W⟩)
  refine ⟨z, fun y hxy hIJ ↦ ?_⟩
  obtain rfl : y = ⟨y₀, hy₀W⟩ :=
    Subtype.ext (DCAG.ProjTwistComparison.injective_comapFun φ h hg hφ (hxy.trans hy₀.symm))
  exact hz

/-- A family of elements of the localizations of `M` whose images are the values of a section of
`N~` is locally given by fractions of elements of equal degree. -/
private theorem locallyModuleFraction_of_localizedModuleMap_eq (h : IsAwayDegreewise φ g)
    (hg : g ∈ 𝒜 0) (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g)
    (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal)
    (b : moduleSections ℬ 𝒩 (W.comap (ProjectiveSpectrum.comap φ hφ)))
    (a : ∀ x : W, ModuleFiber (M := M) 𝒜 x.1)
    (ha : ∀ (x : W) (y : W.comap (ProjectiveSpectrum.comap φ hφ)),
      ProjectiveSpectrum.comapFun φ hφ y.1 = x.1 →
      ∀ hIJ : x.1.asHomogeneousIdeal.toIdeal
          = y.1.asHomogeneousIdeal.toIdeal.comap φ.toRingHom,
        localizedModuleMap φ f x.1.asHomogeneousIdeal.toIdeal
          y.1.asHomogeneousIdeal.toIdeal hIJ (a x) = b.1 y) :
    (locallyModuleFraction 𝒜 ℳ).pred a := by
  intro x
  obtain ⟨y₀, hy₀⟩ := DCAG.ProjTwistComparison.exists_comapFun_eq φ h hg hφ (hW x)
  have hy₀W : ProjectiveSpectrum.comapFun φ hφ y₀ ∈ W := hy₀ ▸ x.2
  obtain ⟨V, hy₀V, iV, k, m, s, hm, hs, hns, hfrac⟩ := b.2 ⟨y₀, hy₀W⟩
  obtain ⟨m', s', i, hm', hs', hmeq, hseq⟩ :=
    hmod.exists_common_pow_smul_eq_map h hg (pow_smul_mem_grading hg) hm hs
  have hle : DCAG.ProjTwistComparison.imageOpens φ h hg hφ V ≤ W := by
    intro p hp
    obtain ⟨z, hzV, hz⟩ := (DCAG.ProjTwistComparison.mem_imageOpens φ h hg hφ V).mp hp
    rw [← hz]
    exact (iV ⟨z, hzV⟩).2
  have hns' : ∀ p : DCAG.ProjTwistComparison.imageOpens φ h hg hφ V,
      s' ∉ p.1.asHomogeneousIdeal := by
    intro p
    obtain ⟨z, hzV, hz⟩ := (DCAG.ProjTwistComparison.mem_imageOpens φ h hg hφ V).mp p.2
    exact h.mem_primeCompl_of_map_eq p.1.asHomogeneousIdeal.toIdeal
      z.asHomogeneousIdeal.toIdeal
      (DCAG.ProjTwistComparison.ideal_eq_comap_of_comapFun_eq φ hφ hz)
      (hns ⟨z, hzV⟩) hseq
  refine ⟨DCAG.ProjTwistComparison.imageOpens φ h hg hφ V,
    (DCAG.ProjTwistComparison.mem_imageOpens φ h hg hφ V).mpr ⟨y₀, hy₀V, hy₀⟩, homOfLE hle,
    k, m', s', hm', hs', hns', fun p ↦ ?_⟩
  obtain ⟨z, hzV, hz⟩ := (DCAG.ProjTwistComparison.mem_imageOpens φ h hg hφ V).mp p.2
  have hIJ := DCAG.ProjTwistComparison.ideal_eq_comap_of_comapFun_eq φ hφ hz
  refine injective_localizedModuleMap φ f p.1.asHomogeneousIdeal.toIdeal
    z.asHomogeneousIdeal.toIdeal h hmod hIJ ?_
  refine Eq.trans (ha (homOfLE hle p) ⟨z, (iV ⟨z, hzV⟩).2⟩ hz hIJ) ?_
  exact Eq.trans (hfrac ⟨z, hzV⟩)
    (localizedModuleMap_mk_eq φ f hIJ (hns' p) (hns ⟨z, hzV⟩) hmeq hseq).symm

include hf in
/-- If `g` does not vanish on `W`, the map from the sections of `M~` over `W` to those of `N~` is
injective. -/
theorem injective_sectionsMap (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Injective (sectionsMap φ hφ f hf W) := by
  intro a a' hyp
  refine Subtype.ext (funext ?_)
  refine (DCAG.ProjTwistComparison.surjective_comapRestrict φ h hg hφ W hW).forall.mpr
    fun y ↦ ?_
  exact injective_localizedModuleMap φ f
    (ProjectiveSpectrum.comapFun φ hφ y.1).asHomogeneousIdeal.toIdeal
    y.1.asHomogeneousIdeal.toIdeal h hmod rfl (congrFun (congrArg Subtype.val hyp) y)

include hf in
/-- If `g` does not vanish on `W`, the map from the sections of `M~` over `W` to those of `N~` is
surjective. -/
theorem surjective_sectionsMap (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Surjective (sectionsMap φ hφ f hf W) := by
  intro b
  choose a ha using exists_fibre_localizedModuleMap_eq φ hφ f h hg hmod W hW b
  exact ⟨⟨a, locallyModuleFraction_of_localizedModuleMap_eq φ hφ f h hg hmod W hW b a ha⟩,
    Subtype.ext (funext fun y ↦
      ha ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ y rfl rfl)⟩

include hf in
/-- If `g` does not vanish on `W`, the map from the sections of `M~` over `W` to those of `N~` over
the inverse image of `W` is bijective. -/
theorem bijective_sectionsMap (h : IsAwayDegreewise φ g) (hg : g ∈ 𝒜 0)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (W : Opens (ProjectiveSpectrum.top 𝒜))
    (hW : ∀ x : W, g ∉ x.1.asHomogeneousIdeal) :
    Function.Bijective (sectionsMap φ hφ f hf W) :=
  ⟨injective_sectionsMap φ hφ f hf h hg hmod W hW,
    surjective_sectionsMap φ hφ f hf h hg hmod W hW⟩

end DCAG.ProjModuleComparison
