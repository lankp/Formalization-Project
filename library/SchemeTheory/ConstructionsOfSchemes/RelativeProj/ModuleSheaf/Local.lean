/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Comparison

/-!
# Bijectivity of the map of associated sheaves is local

Let `f : M → N` be a semilinear map of graded modules over a graded ring map `φ : 𝒜 → ℬ`.
The map of sections `DCAG.ProjModuleComparison.sectionsMap` over an open `U` is bijective if it is
surjective over the members of a cover of `U`, the maps of localizations are injective, and every
point of `U` is the image of a point of `Proj ℬ`.

## Main definitions

* `DCAG.ProjModuleComparison.restrictModuleSections`: restriction of sections to a smaller open.

## Main results

* `DCAG.ProjModuleComparison.bijective_sectionsMap_of_cover`: the local criterion.
* `DCAG.ProjModuleComparison.bijective_fibreMap_of_eq_comp` and
  `DCAG.ProjModuleComparison.surjective_sectionsMap_of_eq_comp`: the maps for `f` from those for a
  composite `f' ∘ f`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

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
  (f : M →ₛₗ[φ.toRingHom] N) (hf : ∀ (i : ℤ) {m : M}, m ∈ ℳ i → f m ∈ 𝒩 i)

/-- Restriction of a section of `N~` to a smaller open. -/
def restrictModuleSections {V U : Opens (ProjectiveSpectrum.top ℬ)} (hVU : V ≤ U)
    (a : moduleSections ℬ 𝒩 U) : moduleSections ℬ 𝒩 V :=
  ⟨fun x ↦ a.1 ⟨x.1, hVU x.2⟩, (locallyModuleFraction ℬ 𝒩).res (homOfLE hVU) a.1 a.2⟩

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
include hf in
/-- The map of sections over `U` is injective if the maps of localizations are and every point of
`U` is the image of a point of `Proj ℬ`. -/
private theorem injective_sectionsMap_of_pointwise (U : Opens (ProjectiveSpectrum.top 𝒜))
    (hpt : ∀ x : U, ∃ y : ProjectiveSpectrum ℬ, ProjectiveSpectrum.comapFun φ hφ y = x.1)
    (hfib : ∀ y : ProjectiveSpectrum ℬ, Function.Injective (fibreMap φ hφ f y)) :
    Function.Injective (sectionsMap φ hφ f hf U) := by
  intro a a' hyp
  refine Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨y, hy⟩ := hpt x
  have hyU : y ∈ U.comap (ProjectiveSpectrum.comap φ hφ) := by
    change ProjectiveSpectrum.comapFun φ hφ y ∈ U
    rw [hy]
    exact x.2
  have hval := congrFun (congrArg Subtype.val hyp) ⟨y, hyU⟩
  rw [sectionsMap_apply, sectionsMap_apply] at hval
  have hx : (⟨ProjectiveSpectrum.comapFun φ hφ y, hyU⟩ : U) = x := Subtype.ext hy
  rw [← hx]
  exact hfib y hval

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
include hf in
/-- The map of sections over `U` is bijective if it is surjective over the members of a cover of
`U`, the maps of localizations are injective, and every point of `U` is the image of a point of
`Proj ℬ`. -/
theorem bijective_sectionsMap_of_cover (U : Opens (ProjectiveSpectrum.top 𝒜))
    {ι : Type*} (V : ι → Opens (ProjectiveSpectrum.top 𝒜))
    (hVU : ∀ i, V i ≤ U) (hcov : ∀ x : U, ∃ i, x.1 ∈ V i)
    (hpt : ∀ x : U, ∃ y : ProjectiveSpectrum ℬ, ProjectiveSpectrum.comapFun φ hφ y = x.1)
    (hfib : ∀ y : ProjectiveSpectrum ℬ, Function.Injective (fibreMap φ hφ f y))
    (hsurj : ∀ i, Function.Surjective (sectionsMap φ hφ f hf (V i))) :
    Function.Bijective (sectionsMap φ hφ f hf U) := by
  refine ⟨injective_sectionsMap_of_pointwise φ hφ f hf U hpt hfib, fun b ↦ ?_⟩
  have hleB : ∀ i, (V i).comap (ProjectiveSpectrum.comap φ hφ) ≤
      U.comap (ProjectiveSpectrum.comap φ hφ) := fun i _ hz ↦ hVU i hz
  choose a ha using fun i ↦ hsurj i (restrictModuleSections (hleB i) b)
  have key : ∀ (i : ι) (y : ProjectiveSpectrum ℬ)
      (hyi : ProjectiveSpectrum.comapFun φ hφ y ∈ V i)
      (hyU : ProjectiveSpectrum.comapFun φ hφ y ∈ U),
      fibreMap φ hφ f y ((a i).1 ⟨ProjectiveSpectrum.comapFun φ hφ y, hyi⟩) = b.1 ⟨y, hyU⟩ :=
    fun i y hyi _ ↦ congrFun (congrArg Subtype.val (ha i)) ⟨y, hyi⟩
  have hagree : ∀ (i j : ι) (p : ProjectiveSpectrum.top 𝒜) (hpU : p ∈ U)
      (hpi : p ∈ V i) (hpj : p ∈ V j), (a i).1 ⟨p, hpi⟩ = (a j).1 ⟨p, hpj⟩ := by
    intro i j p hpU hpi hpj
    obtain ⟨y, hy⟩ := hpt ⟨p, hpU⟩
    subst hy
    exact hfib y ((key i y hpi hpU).trans (key j y hpj hpU).symm)
  choose idx hidx using hcov
  have hval : ∀ (p : ProjectiveSpectrum.top 𝒜) (hpU : p ∈ U) (i : ι) (hpi : p ∈ V i),
      (a (idx ⟨p, hpU⟩)).1 ⟨p, hidx ⟨p, hpU⟩⟩ = (a i).1 ⟨p, hpi⟩ :=
    fun p hpU i hpi ↦ hagree _ i p hpU _ hpi
  refine ⟨⟨fun x ↦ (a (idx x)).1 ⟨x.1, hidx x⟩, fun x ↦ ?_⟩, ?_⟩
  · obtain ⟨W, hxW, iW, hfrac⟩ := (a (idx x)).2 ⟨x.1, hidx x⟩
    refine ⟨W, hxW, iW ≫ homOfLE (hVU (idx x)), ?_⟩
    have heq : (fun w : W ↦ (a (idx ((iW ≫ homOfLE (hVU (idx x))) w))).1
          ⟨((iW ≫ homOfLE (hVU (idx x))) w).1, hidx _⟩)
        = fun w : W ↦ (a (idx x)).1 (iW w) :=
      funext fun w ↦ hval w.1 _ (idx x) (iW w).2
    rwa [heq]
  · exact Subtype.ext (funext fun y ↦
      key (idx ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩) y.1
        (hidx ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩) y.2)

section Factor

variable {C P : Type u} {ρ π : Type u} [CommRing C] [AddCommGroup P] [Module C P]
  [SetLike ρ C] [AddSubgroupClass ρ C] [SetLike π P] [AddSubgroupClass π P]
  {𝒞 : ℕ → ρ} [GradedRing 𝒞] {𝒬 : ℤ → π} [DirectSum.Decomposition 𝒬]
  [SetLike.GradedSMul 𝒞 𝒬]
  (ψ : ℬ →+*ᵍ 𝒞) (hψ : 𝒞₊ ≤ ℬ₊.map ψ)
  (f' : N →ₛₗ[ψ.toRingHom] P) (hf' : ∀ (i : ℤ) {y : N}, y ∈ 𝒩 i → f' y ∈ 𝒬 i)

/-- The map of localizations of a composite is the composite of the maps of localizations. -/
theorem fibreMap_comp (hψφ : 𝒞₊ ≤ 𝒜₊.map (ψ.comp φ))
    (fψφ : M →ₛₗ[(ψ.comp φ).toRingHom] P) (hfcomp : ∀ m : M, fψφ m = f' (f m))
    (y : ProjectiveSpectrum 𝒞)
    (z : ModuleFiber (M := M) 𝒜 (ProjectiveSpectrum.comapFun (ψ.comp φ) hψφ y)) :
    fibreMap (ψ.comp φ) hψφ fψφ y z
      = fibreMap ψ hψ f' y (fibreMap φ hφ f (ProjectiveSpectrum.comapFun ψ hψ y) z) := by
  induction z using LocalizedModule.induction_on with
  | h m t =>
    simp only [fibreMap_mk]
    exact congrArg₂ LocalizedModule.mk (hfcomp m) (Subtype.ext rfl)

/-- If the map of localizations of `f' ∘ f` at `y` is bijective and that of `f'` is injective, then
that of `f` at the image of `y` is bijective. -/
theorem bijective_fibreMap_of_eq_comp {χ : 𝒜 →+*ᵍ 𝒞} (hχ : 𝒞₊ ≤ 𝒜₊.map χ)
    (hcomp : χ = ψ.comp φ) (fχ : M →ₛₗ[χ.toRingHom] P) (hfcomp : ∀ m : M, fχ m = f' (f m))
    (y : ProjectiveSpectrum 𝒞)
    (h₁ : Function.Bijective (fibreMap χ hχ fχ y))
    (h₂ : Function.Injective (fibreMap ψ hψ f' y)) :
    Function.Bijective (fibreMap φ hφ f (ProjectiveSpectrum.comapFun ψ hψ y)) := by
  subst hcomp
  have hfun : fibreMap (ψ.comp φ) hχ fχ y =
      fibreMap ψ hψ f' y ∘ fibreMap φ hφ f (ProjectiveSpectrum.comapFun ψ hψ y) :=
    funext fun z ↦ fibreMap_comp φ hφ f ψ hψ f' hχ fχ hfcomp y z
  rw [hfun] at h₁
  refine ⟨fun u v huv ↦ h₁.1 (congrArg (fibreMap ψ hψ f' y) huv), fun t ↦ ?_⟩
  obtain ⟨w, hw⟩ := h₁.2 (fibreMap ψ hψ f' y t)
  exact ⟨w, h₂ hw⟩

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition 𝒬] in
include hf hf' in
/-- If the map of sections of `f' ∘ f` over `U` is surjective and that of `f'` over the inverse
image of `U` is injective, then that of `f` over `U` is surjective. -/
theorem surjective_sectionsMap_of_eq_comp {χ : 𝒜 →+*ᵍ 𝒞} (hχ : 𝒞₊ ≤ 𝒜₊.map χ)
    (hcomp : χ = ψ.comp φ) (fχ : M →ₛₗ[χ.toRingHom] P)
    (hfχ : ∀ (i : ℤ) {m : M}, m ∈ ℳ i → fχ m ∈ 𝒬 i)
    (hfcomp : ∀ m : M, fχ m = f' (f m)) (U : Opens (ProjectiveSpectrum.top 𝒜))
    (h₁ : Function.Surjective (sectionsMap χ hχ fχ hfχ U))
    (h₂ : Function.Injective
      (sectionsMap ψ hψ f' hf' (U.comap (ProjectiveSpectrum.comap φ hφ)))) :
    Function.Surjective (sectionsMap φ hφ f hf U) := by
  subst hcomp
  intro b
  obtain ⟨a, ha⟩ := h₁ (sectionsMap ψ hψ f' hf' (U.comap (ProjectiveSpectrum.comap φ hφ)) b)
  refine ⟨a, h₂ (Eq.trans (Subtype.ext (funext fun y ↦ ?_)) ha)⟩
  exact (fibreMap_comp φ hφ f ψ hψ f' hχ fχ hfcomp y.1 _).symm

end Factor

end DCAG.ProjModuleComparison
