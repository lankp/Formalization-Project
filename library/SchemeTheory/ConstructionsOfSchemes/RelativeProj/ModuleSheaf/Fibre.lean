/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Fibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Degreewise
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.AwayRing

/-!
# Localizations at primes of a degreewise localization of a graded module

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree
zero in every degree, and `f : M → N` a `φ`-semilinear map of graded modules with the same
property.  For a prime ideal `J` of `ℬ` with inverse image `I`, the map `M_I → N_J` is bijective.

## Main definitions

* `DCAG.ProjModuleComparison.localizedModuleMap`: the map `M_I → N_J`, for any `φ` and `f`.

## Main results

* `DCAG.ProjModuleComparison.bijective_localizedModuleMap`: it is bijective.
* `DCAG.ProjModuleComparison.bijective_fibreMap`: the case of the points of `Proj ℬ`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization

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
  (φ : 𝒜 →+*ᵍ ℬ) (f : M →ₛₗ[φ.toRingHom] N) {g : A}

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- If `I` is the inverse image of `J`, elements outside `I` map to elements outside `J`. -/
theorem map_notMem_of_comap_eq {I : Ideal A} {J : Ideal B}
    (hIJ : I = J.comap φ.toRingHom) {s : A} (hs : s ∉ I) : φ s ∉ J := by
  subst hIJ
  exact hs

variable (I : Ideal A) [I.IsPrime] (J : Ideal B) [J.IsPrime]

/-- The map `φ` on denominators, from the complement of `I` to that of `J`. -/
def localizedDenomMap (hIJ : I = J.comap φ.toRingHom) : I.primeCompl →* J.primeCompl where
  toFun s := ⟨φ s, map_notMem_of_comap_eq φ hIJ s.2⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map `localizedDenomMap φ I J hIJ` is `φ`. -/
@[simp] theorem coe_localizedDenomMap (hIJ : I = J.comap φ.toRingHom)
    (s : I.primeCompl) : (localizedDenomMap φ I J hIJ s : B) = φ s := rfl

/-- The map `M_I → N_J`, `m / s ↦ f m / φ s`, for `I` the inverse image of `J`. -/
def localizedModuleMap (hIJ : I = J.comap φ.toRingHom)
    (z : LocalizedModule I.primeCompl M) : LocalizedModule J.primeCompl N :=
  LocalizedModule.liftOn z
    (fun p ↦ LocalizedModule.mk (f p.1) (localizedDenomMap φ I J hIJ p.2)) (by
      rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
      refine LocalizedModule.mk_eq.mpr ⟨localizedDenomMap φ I J hIJ u, ?_⟩
      simpa only [Submonoid.smul_def, coe_localizedDenomMap, map_smulₛₗ,
        GradedRingHom.coe_toRingHom] using congrArg f hu)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The map `M_I → N_J` sends `m / s` to `f m / φ s`. -/
@[simp] theorem localizedModuleMap_mk (hIJ : I = J.comap φ.toRingHom) (m : M)
    (s : I.primeCompl) :
    localizedModuleMap φ f I J hIJ (LocalizedModule.mk m s) =
      LocalizedModule.mk (f m) (localizedDenomMap φ I J hIJ s) :=
  LocalizedModule.liftOn_mk _ m s

omit [AddSubgroupClass σ A] [AddSubgroupClass μ M] [GradedRing 𝒜] [DirectSum.Decomposition ℳ] in
/-- For degreewise localizations, the map `M_I → N_J` is surjective. -/
theorem surjective_localizedModuleMap (h : IsAwayDegreewise φ g)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (hIJ : I = J.comap φ.toRingHom) :
    Function.Surjective (localizedModuleMap φ f I J hIJ) := by
  intro z
  induction z using LocalizedModule.induction_on with
  | h b t =>
    obtain ⟨k, a, hak⟩ := hmod.exists_pow_smul_eq_map b
    obtain ⟨m, s, hms⟩ := h.exists_pow_mul_eq_map (t : B)
    have hs : s ∈ I.primeCompl := h.mem_primeCompl_of_map_eq I J hIJ t.2 hms
    have hg : g ∈ I.primeCompl := h.mem_primeCompl I J hIJ
    have hfa : f (g ^ m • a) = φ g ^ m • (φ g ^ k • b) := by
      rw [map_smulₛₗ, hak]
      simp only [GradedRingHom.coe_toRingHom, map_pow]
    refine ⟨LocalizedModule.mk (g ^ m • a)
      ⟨s * g ^ k, Submonoid.mul_mem _ hs (Submonoid.pow_mem _ hg k)⟩, ?_⟩
    rw [localizedModuleMap_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, coe_localizedDenomMap, map_mul, map_pow, hfa,
      smul_smul, hms]
    refine congrArg (fun c : B ↦ c • b) ?_
    ring

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- For degreewise localizations, the map `M_I → N_J` is injective. -/
theorem injective_localizedModuleMap (h : IsAwayDegreewise φ g)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (hIJ : I = J.comap φ.toRingHom) :
    Function.Injective (localizedModuleMap φ f I J hIJ) := by
  have key : ∀ (a a' : M) (p p' : I.primeCompl),
      localizedModuleMap φ f I J hIJ (LocalizedModule.mk a p) =
        localizedModuleMap φ f I J hIJ (LocalizedModule.mk a' p') →
      (LocalizedModule.mk a p : LocalizedModule I.primeCompl M) = LocalizedModule.mk a' p' := by
    intro a a' p p' hzw
    rw [localizedModuleMap_mk, localizedModuleMap_mk, LocalizedModule.mk_eq] at hzw
    obtain ⟨c, hc⟩ := hzw
    obtain ⟨m, s, hms⟩ := h.exists_pow_mul_eq_map (c : B)
    have hs : s ∈ I.primeCompl := h.mem_primeCompl_of_map_eq I J hIJ c.2 hms
    have hg : g ∈ I.primeCompl := h.mem_primeCompl I J hIJ
    have hc' : (c : B) • (φ (p' : A) • f a) = (c : B) • (φ (p : A) • f a') := by
      simpa only [Submonoid.smul_def, coe_localizedDenomMap,
        GradedRingHom.coe_toRingHom] using hc
    have hexp : f (s • ((p' : A) • a - (p : A) • a')) =
        φ g ^ m • ((c : B) • (φ (p' : A) • f a) - (c : B) • (φ (p : A) • f a')) := by
      simp only [map_smulₛₗ, map_sub, GradedRingHom.coe_toRingHom, map_mul, hms, smul_sub,
        smul_smul, mul_assoc]
    rw [hc', sub_self, smul_zero] at hexp
    obtain ⟨j, hj⟩ := hmod.exists_pow_smul_eq_zero hexp
    refine LocalizedModule.mk_eq.mpr
      ⟨⟨g ^ j * s, Submonoid.mul_mem _ (Submonoid.pow_mem _ hg j) hs⟩, ?_⟩
    have hj' : (g ^ j * s) • ((p' : A) • a) - (g ^ j * s) • ((p : A) • a') = 0 := by
      rw [← smul_sub, mul_smul]
      exact hj
    simpa only [Submonoid.smul_def] using sub_eq_zero.mp hj'
  intro z w
  induction z using LocalizedModule.induction_on with
  | h a p =>
    induction w using LocalizedModule.induction_on with
    | h a' p' => exact key a a' p p'

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- For degreewise localizations, the map `M_I → N_J` is bijective. -/
theorem bijective_localizedModuleMap (h : IsAwayDegreewise φ g)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (hIJ : I = J.comap φ.toRingHom) :
    Function.Bijective (localizedModuleMap φ f I J hIJ) :=
  ⟨injective_localizedModuleMap φ f I J h hmod hIJ,
    surjective_localizedModuleMap φ f I J h hmod hIJ⟩

/-- For degreewise localizations, the map from the localization of `M` at the image of a point `y`
of `Proj ℬ` to that of `N` at `y` is bijective. -/
theorem bijective_fibreMap (hφ : ℬ₊ ≤ 𝒜₊.map φ) (h : IsAwayDegreewise φ g)
    (hmod : IsAwayDegreewiseModule φ ℳ 𝒩 f g) (y : ProjectiveSpectrum ℬ) :
    Function.Bijective (fibreMap φ hφ f y) :=
  bijective_localizedModuleMap φ f _ y.asHomogeneousIdeal.toIdeal h hmod
    (comapFun_toIdeal φ hφ y)

end DCAG.ProjModuleComparison
