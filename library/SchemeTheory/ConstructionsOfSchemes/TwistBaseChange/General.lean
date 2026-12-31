/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistBaseChange/General.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.Iso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGeneral.Basic

/-!
# The comparison maps of the twists for nested affine opens

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S` and `U ⊆ V` affine opens. The
comparison map from the pullback of `𝒪(n)` on `Proj 𝒜(V)` to `𝒪(n)` on `Proj 𝒜(U)` is an isomorphism
for every `n` [Stacks, Tag 01NO].

## Main results

* `isIso_twistMap_res_of_le_opens`: for affine opens `U ⊆ V`, the comparison map of the `n`-th
  twists on `Proj 𝒜(V)` and `Proj 𝒜(U)` is an isomorphism for every `n`.
* `injective_twistFibreMap_res`: for affine opens `U ⊆ V`, the map on fibres of `𝒜(V) ⟶ 𝒜(U)` is
  injective at every point.
* `fractionLift_res`: for affine opens `U ⊆ V`, homogeneous fractions lift along `𝒜(V) ⟶ 𝒜(U)`.
* `exists_comap_eq_of_isLocalizationAway`: if `φ : 𝒜 →+*ᵍ 𝒞` exhibits `C` as the localization of `A`
  at `t`, every point of `Proj 𝒜` at which `t` does not vanish is the image of a point of `Proj 𝒞`.
* `fibreMap_comp`: the map on fibres of a composite of graded homomorphisms is the composite of the
  maps on fibres.
* `injective_fibreMap_of_injective_comp`: if the map on fibres of `χ.comp φ` is injective, so is
  that of `φ`.
* `exists_str_notMem`: for affine opens `U ⊆ V` and a point of `Proj 𝒜(U)` there is a function `f`
  on `V` with `D(f) ⊆ U` whose image does not vanish at the point.
* `isOpenImmersion_mapHom_of_mapHomOfTop`: let `U(ψ) = Proj ℬ`. If `Proj ℬ ⟶ Proj 𝒜` is an open
  immersion, so is `U(ψ) ⟶ Proj 𝒜`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.RelativeProj DCAG.AlgebraicGeometry.RelativeProjGeneral

namespace DCAG.AlgebraicGeometry.TwistBaseChange

universe u w w' w''

/-! ### The open immersion -/

section OpenImmersion

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- Let `U(ψ) = Proj ℬ`. If `Proj ℬ ⟶ Proj 𝒜` is an open immersion, so is `U(ψ) ⟶ Proj 𝒜`. -/
theorem isOpenImmersion_mapHom_of_mapHomOfTop (ψ : 𝒜 →+*ᵍ ℬ)
    (hdom : mapDomain 𝒜 ℬ ψ = ⊤) (htop : IsOpenImmersion (mapHomOfTop 𝒜 ℬ ψ hdom)) :
    IsOpenImmersion (mapHom 𝒜 ℬ ψ) := by
  rw [mapHomOfTop] at htop
  have h1 : IsOpenImmersion
      (((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom ≫ mapHom 𝒜 ℬ ψ) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion)
      (Scheme.topIso (AlgebraicGeometry.Proj ℬ)).inv _).mp htop
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion)
    ((AlgebraicGeometry.Proj ℬ).isoOfEq hdom.symm).hom _).mp h1

end OpenImmersion

/-! ### Points over a basic open -/

section ChartPoint

variable {A C : Type u} {σ : Type w} {ω : Type w''}
  [CommRing A] [CommRing C] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike ω C] [AddSubgroupClass ω C]
  (𝒜 : ℕ → σ) (𝒞 : ℕ → ω) [GradedRing 𝒜] [GradedRing 𝒞]

/-- If `φ : 𝒜 →+*ᵍ 𝒞` exhibits `C` as the localization of `A` at `t`, every point of `Proj 𝒜` at
which `t` does not vanish is the image of a point of `Proj 𝒞`. -/
theorem exists_comap_eq_of_isLocalizationAway (φ : 𝒜 →+*ᵍ 𝒞) (t : A) [Algebra A C]
    (halg : (algebraMap A C : A →+* C) = φ.toRingHom) [IsLocalization.Away t C]
    (q : ProjectiveSpectrum 𝒜) (ht : t ∉ q.asHomogeneousIdeal) :
    ∃ r : ProjectiveSpectrum 𝒞, q.asHomogeneousIdeal = r.asHomogeneousIdeal.comap φ := by
  have hd : Disjoint (Submonoid.powers t : Set A) (q.asHomogeneousIdeal.toIdeal : Set A) := by
    rw [Set.disjoint_left]
    rintro a ⟨k, rfl⟩ ha
    exact ht (q.isPrime.mem_of_pow_mem k ha)
  have hmapeq : ∀ I : Ideal A, Ideal.map (algebraMap A C) I = Ideal.map φ I := fun I ↦
    congrArg (fun ρ : A →+* C ↦ Ideal.map ρ I) halg
  have hcomapeq : ∀ J : Ideal C, Ideal.comap (algebraMap A C) J = Ideal.comap φ J := fun J ↦
    congrArg (fun ρ : A →+* C ↦ Ideal.comap ρ J) halg
  have hprime : (q.asHomogeneousIdeal.map φ).toIdeal.IsPrime := by
    rw [HomogeneousIdeal.toIdeal_map, ← hmapeq]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) C _ q.isPrime hd
  have hcm : (q.asHomogeneousIdeal.map φ).comap φ = q.asHomogeneousIdeal := by
    refine HomogeneousIdeal.ext ?_
    rw [HomogeneousIdeal.toIdeal_comap, HomogeneousIdeal.toIdeal_map, ← hmapeq, ← hcomapeq]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) C q.isPrime hd
  have hnirr : ¬ HomogeneousIdeal.irrelevant 𝒞 ≤ q.asHomogeneousIdeal.map φ := by
    intro hle
    refine q.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒜).mpr fun i hi x hx ↦ ?_)
    have h1 : x ∈ (q.asHomogeneousIdeal.map φ).comap φ :=
      hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒞 hi (φ.map_mem hx))
    rwa [hcm] at h1
  exact ⟨⟨q.asHomogeneousIdeal.map φ, hprime, hnirr⟩, hcm.symm⟩

end ChartPoint

/-! ### The maps on fibres of a composite -/

section Factor

variable {A B C : Type u} {σ : Type w} {τ : Type w'} {ω : Type w''}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ω C] [AddSubgroupClass ω C]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (𝒞 : ℕ → ω) [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- The map on fibres of a composite of graded homomorphisms is the composite of the maps on fibres.
-/
theorem fibreMap_comp (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞) (x : ProjectiveSpectrum 𝒜)
    (y : ProjectiveSpectrum ℬ) (z : ProjectiveSpectrum 𝒞)
    (hxy : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap φ)
    (hyz : y.asHomogeneousIdeal = z.asHomogeneousIdeal.comap χ)
    (hxz : x.asHomogeneousIdeal = z.asHomogeneousIdeal.comap (χ.comp φ)) :
    fibreMap 𝒜 𝒞 (χ.comp φ) x z hxz =
      (fibreMap ℬ 𝒞 χ y z hyz).comp (fibreMap 𝒜 ℬ φ x y hxy) :=
  Localization.localRingHom_comp x.asHomogeneousIdeal.toIdeal y.asHomogeneousIdeal.toIdeal
    z.asHomogeneousIdeal.toIdeal (φ : A →+* B) (congrArg HomogeneousIdeal.toIdeal hxy)
    (χ : B →+* C) (congrArg HomogeneousIdeal.toIdeal hyz)

/-- If the map on fibres of `χ.comp φ` is injective, so is that of `φ`. -/
theorem injective_fibreMap_of_injective_comp (φ : 𝒜 →+*ᵍ ℬ) (χ : ℬ →+*ᵍ 𝒞)
    (x : ProjectiveSpectrum 𝒜) (y : ProjectiveSpectrum ℬ) (z : ProjectiveSpectrum 𝒞)
    (hxy : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap φ)
    (hyz : y.asHomogeneousIdeal = z.asHomogeneousIdeal.comap χ)
    (hxz : x.asHomogeneousIdeal = z.asHomogeneousIdeal.comap (χ.comp φ))
    (hinj : Function.Injective (fibreMap 𝒜 𝒞 (χ.comp φ) x z hxz)) :
    Function.Injective (fibreMap 𝒜 ℬ φ x y hxy) := by
  rw [fibreMap_comp 𝒜 ℬ 𝒞 φ χ x y z hxy hyz hxz, RingHom.coe_comp] at hinj
  exact hinj.of_comp

end Factor

/-! ### Injectivity on fibres and lifting of fractions -/

section Relative

variable {S : Scheme.{u}} (𝒜 : RelativeProj.GradedAlgebra S)

/-- For affine opens `U ⊆ V` and a point of `Proj 𝒜(U)` there is a function `f` on `V` with `D(f) ⊆
U` whose image does not vanish at the point. -/
theorem exists_str_notMem {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens)
    (q : ProjectiveSpectrum (𝒜.grading U)) :
    ∃ f : Γ(S, V.toOpens), S.basicOpen f ≤ U.toOpens ∧
      𝒜.str U (S.presheaf.map (homOfLE h).op f) ∉ q.asHomogeneousIdeal := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hle : Ideal.span {x : Γ(S, U.toOpens) | ∃ f : Γ(S, V.toOpens),
        S.basicOpen f ≤ U.toOpens ∧ S.presheaf.map (homOfLE h).op f = x} ≤
      Ideal.comap (𝒜.str U).hom q.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro x ⟨f, hfU, rfl⟩
    exact hcon f hfU
  rw [span_res_sections_eq_top (S := S) h] at hle
  have h1 : (1 : Γ(S, U.toOpens)) ∈
      Ideal.comap (𝒜.str U).hom q.asHomogeneousIdeal.toIdeal := hle Submodule.mem_top
  rw [Ideal.mem_comap, map_one] at h1
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Let `W = D(f) = D(g)` for functions `f` on `V` and `g` on `U ⊆ V`. The map on fibres of `𝒜(V) ⟶
𝒜(U)` is injective at every point where `g` does not vanish. -/
theorem injective_twistFibreMap_of_eq {U V W : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) (hWU : W.toOpens ≤ U.toOpens) (f : Γ(S, V.toOpens))
    (g : Γ(S, U.toOpens)) (hWf : W = V.basicOpen f) (hWg : W = U.basicOpen g)
    (y : (mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h)).toScheme)
    (hgy : 𝒜.str U g ∉
      (ambientPoint (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y).asHomogeneousIdeal) :
    Function.Injective (twistFibreMap (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y) := by
  let := 𝒜.algebra hWU
  let := 𝒜.algebra (hWU.trans h)
  have hlocU : IsLocalization.Away (𝒜.str U g) (𝒜.ring W) := isLocalization_res_of_eq 𝒜 g hWg hWU
  have hlocV : IsLocalization.Away (𝒜.str V f) (𝒜.ring W) :=
    isLocalization_res_of_eq 𝒜 f hWf (hWU.trans h)
  obtain ⟨r, hr⟩ := exists_comap_eq_of_isLocalizationAway (𝒜.grading U) (𝒜.grading W)
    (𝒜.res hWU) (𝒜.str U g) (𝒜.algebraMap_eq hWU) _ hgy
  have hxy := basePoint_asHomogeneousIdeal (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y
  have hxz : (basePoint (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y).asHomogeneousIdeal =
      r.asHomogeneousIdeal.comap ((𝒜.res hWU).comp (𝒜.res h)) := by
    rw [hxy, hr, HomogeneousIdeal.comap_comap]
  have halgc : (algebraMap (𝒜.ring V) (𝒜.ring W) : 𝒜.ring V →+* 𝒜.ring W) =
      ((𝒜.res hWU).comp (𝒜.res h)).toRingHom := by
    rw [← 𝒜.res_comp hWU h]
    exact 𝒜.algebraMap_eq (hWU.trans h)
  exact injective_fibreMap_of_injective_comp (𝒜.grading V) (𝒜.grading U) (𝒜.grading W)
    (𝒜.res h) (𝒜.res hWU) _ _ r hxy hr hxz
    (bijective_fibreMap (𝒜.grading V) (𝒜.grading W) ((𝒜.res hWU).comp (𝒜.res h)) _ r hxz
      (𝒜.str V f) halgc).1

/-- For affine opens `U ⊆ V`, the map on fibres of `𝒜(V) ⟶ 𝒜(U)` is injective at every point. -/
theorem injective_twistFibreMap_res {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens)
    (y : (mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h)).toScheme) :
    Function.Injective (twistFibreMap (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y) := by
  obtain ⟨f, hfU, hfy⟩ := exists_str_notMem 𝒜 h
    (ambientPoint (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y)
  exact injective_twistFibreMap_of_eq 𝒜 h
    (W := U.basicOpen (S.presheaf.map (homOfLE h).op f)) (S.basicOpen_le _) f _
    (Subtype.ext (basicOpen_res_of_le h f hfU)) rfl y hfy

/-- Two elements of `𝒜(U)` with the same restriction to `D(g)` agree after multiplication by a power
of `g`. -/
private theorem exists_str_pow_mul_eq {U W : S.AffineZariskiSite} (g : Γ(S, U.toOpens))
    (hWg : W = U.basicOpen g) (hWU : W.toOpens ≤ U.toOpens) {x z : 𝒜.ring U}
    (hxz : 𝒜.res hWU x = 𝒜.res hWU z) : ∃ N : ℕ, 𝒜.str U g ^ N * x = 𝒜.str U g ^ N * z := by
  let := 𝒜.algebra hWU
  have := isLocalization_res_of_eq 𝒜 g hWg hWU
  obtain ⟨⟨_, N, rfl⟩, hu⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (𝒜.str U g))
    (S := 𝒜.ring W) (x := x) (y := z) (by rw [𝒜.algebraMap_eq hWU]; exact hxz)
  exact ⟨N, hu⟩

/-- Let `W = D(f) = D(g)` for functions `f` on `V` and `g` on `U ⊆ V` with the same image in `𝒜(U)`,
not vanishing at `q`. A homogeneous fraction `b / s` of a twist of `𝒜(U)` with `s` not vanishing at
`q` is the image of a homogeneous fraction `β / c` of the same degree over `𝒜(V)` with `c` not
vanishing at `q`. -/
theorem exists_fraction_lift_of_eq {U V W : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) (hWU : W.toOpens ≤ U.toOpens) (f : Γ(S, V.toOpens))
    (g : Γ(S, U.toOpens)) (hWf : W = V.basicOpen f) (hWg : W = U.basicOpen g)
    (hg : 𝒜.str U g = 𝒜.res h (𝒜.str V f)) (q : ProjectiveSpectrum (𝒜.grading U))
    (hgq : 𝒜.str U g ∉ q.asHomogeneousIdeal) (m : ℤ) (K : ℕ) {b s : 𝒜.ring U}
    (hb : b ∈ twistGrading (S := 𝒜.ring U) (𝒜.grading U) m (K : ℤ))
    (hs : s ∈ 𝒜.grading U K) (hsq : s ∉ q.asHomogeneousIdeal) :
    ∃ β c : 𝒜.ring V, β ∈ twistGrading (S := 𝒜.ring V) (𝒜.grading V) m (K : ℤ) ∧
      c ∈ 𝒜.grading V K ∧ 𝒜.res h c ∉ q.asHomogeneousIdeal ∧
      s * 𝒜.res h β = 𝒜.res h c * b := by
  let := 𝒜.algebra (hWU.trans h)
  have hlocV : IsLocalization.Away (𝒜.str V f) (𝒜.ring W) :=
    isLocalization_res_of_eq 𝒜 f hWf (hWU.trans h)
  have hcomp : ∀ x : 𝒜.ring V, 𝒜.res (hWU.trans h) x = 𝒜.res hWU (𝒜.res h x) := fun x ↦ by
    rw [𝒜.res_comp hWU h, GradedRingHom.comp_apply]
  obtain ⟨β, c, p, hβ, hc, hce, hfrac⟩ := exists_fraction_lift (𝒜.grading V) (𝒜.grading W)
    (𝒜.res (hWU.trans h)) (𝒜.str_mem V f) (𝒜.algebraMap_eq (hWU.trans h)) m K
    (map_mem_twistGrading (𝒜.grading U) (𝒜.grading W) (𝒜.res hWU) m (K : ℤ) hb)
    ((𝒜.res hWU).map_mem hs)
  have hstr : 𝒜.res (hWU.trans h) (𝒜.str V f) = 𝒜.res hWU (𝒜.str U g) := by rw [hcomp, ← hg]
  have hpowmem : ∀ N : ℕ, 𝒜.str V f ^ N ∈ 𝒜.grading V 0 := fun N ↦ by
    simpa using SetLike.pow_mem_graded N (𝒜.str_mem V f)
  have hgq' : 𝒜.str U g ∈ q.asHomogeneousIdeal.toIdeal.primeCompl := hgq
  have hcq : 𝒜.res h c ∉ q.asHomogeneousIdeal := fun hcmem ↦ by
    obtain ⟨M, hM⟩ := exists_str_pow_mul_eq 𝒜 g hWg hWU (x := 𝒜.res h c) (z := s * 𝒜.str U g ^ p)
      (by rw [map_mul, map_pow, ← hcomp, hce, hstr]; rfl)
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ hgq' M) (Submonoid.mul_mem _ hsq
      (Submonoid.pow_mem _ hgq' p)) (hM ▸ Ideal.mul_mem_left _ _ hcmem)
  have he2 : 𝒜.res hWU (s * 𝒜.res h β) = 𝒜.res hWU (𝒜.res h c * b) := by
    rw [map_mul, map_mul, ← hcomp, ← hcomp]
    exact hfrac
  obtain ⟨N, hN⟩ := exists_str_pow_mul_eq 𝒜 g hWg hWU he2
  refine ⟨𝒜.str V f ^ N * β, 𝒜.str V f ^ N * c,
    mul_mem_twistGrading (𝒜.grading V) (hpowmem N) hβ, ?_, ?_, ?_⟩
  · have hmem := SetLike.mul_mem_graded (hpowmem N) hc
    rwa [zero_add] at hmem
  · rw [map_mul, map_pow, ← hg]
    exact Submonoid.mul_mem _ (Submonoid.pow_mem _ hgq' N) hcq
  · rw [map_mul, map_mul, map_pow, ← hg]
    linear_combination hN

/-- For affine opens `U ⊆ V`, homogeneous fractions lift along `𝒜(V) ⟶ 𝒜(U)`. -/
theorem fractionLift_res {U V : S.AffineZariskiSite} (h : U.toOpens ≤ V.toOpens) :
    FractionLift (𝒜.grading V) (𝒜.grading U) (𝒜.res h) := by
  intro y m K b s hb hs hsy
  obtain ⟨f, hfU, hfy⟩ := exists_str_notMem 𝒜 h
    (ambientPoint (𝒜.grading V) (𝒜.grading U) (𝒜.res h) y)
  exact exists_fraction_lift_of_eq 𝒜 h
    (W := U.basicOpen (S.presheaf.map (homOfLE h).op f)) (S.basicOpen_le _) f _
    (Subtype.ext (basicOpen_res_of_le h f hfU)) rfl (𝒜.res_str h f).symm _ hfy m K hb hs hsy

/-! ### The isomorphism -/

/-- For affine opens `U ⊆ V`, the comparison map of the `n`-th twists on `Proj 𝒜(V)` and `Proj 𝒜(U)`
is an isomorphism for every `n`. -/
theorem isIso_twistMap_res_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) (n : ℤ) :
    IsIso (twistMap (𝒜.grading V) (𝒜.grading U) (𝒜.res h) n) :=
  have : IsOpenImmersion (mapHom (𝒜.grading V) (𝒜.grading U) (𝒜.res h)) :=
    isOpenImmersion_mapHom_of_mapHomOfTop (𝒜.grading V) (𝒜.grading U) (𝒜.res h)
      (mapDomain_res_eq_top_of_le_opens 𝒜 h)
      (isOpenImmersion_transition_of_le_opens 𝒜 h (mapDomain_res_eq_top_of_le_opens 𝒜 h))
  isIso_twistMap_of_injective_of_fractionLift (𝒜.grading V) (𝒜.grading U) (𝒜.res h)
    (injective_twistFibreMap_res 𝒜 h) (fractionLift_res 𝒜 h) n

/-- For affine opens `U ⊆ V`, the comparison map `ProjTwistCompare.projMapData` of the `n`-th twists
is an isomorphism for every `n`. -/
theorem isIso_projMapData_twistMap_res_of_le_opens {U V : S.AffineZariskiSite}
    (h : U.toOpens ≤ V.toOpens) (n : ℤ) :
    IsIso ((projMapData (𝒜.grading V) (𝒜.grading U) (𝒜.res h)).twistMap n) := by
  rw [projMapData_twistMap]
  exact isIso_twistMap_res_of_le_opens 𝒜 h n

end Relative

end DCAG.AlgebraicGeometry.TwistBaseChange

end
