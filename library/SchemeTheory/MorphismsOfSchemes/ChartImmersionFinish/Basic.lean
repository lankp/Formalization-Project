/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartImmersionFinish/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleChartsOverBase.Basic
public import SchemeTheory.MorphismsOfSchemes.ChartDegreeEqualisation.Basic
public import SchemeTheory.MorphismsOfSchemes.ChartDictionary.Basic

/-!
# Some power of an ample module gives an immersion into projective space

Let `ℒ` be an ample invertible module on `X` and `f : X ⟶ S` locally of finite type. Some positive
power of `ℒ` has generating sections whose morphism to `ℙⁿ_S` is an immersion: the sections include
numerators of generators of the rings of the charts.

## Main results

* `DCAG.ChartImmersionFinish.isImmersion_of_closure_subcover`: the morphism of sections is an
  immersion if the ratios generate the rings of enough affine charts to cover `X`.
* `DCAG.ChartImmersionFinish.chartImmersion`: the statement on the powers of `ℒ`.

## References

* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections

universe u

namespace DCAG.ChartImmersionFinish

/-- A composite of an immersion and an open immersion is an immersion. -/
instance respectsRight_isOpenImmersion :
    MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion where
  postcomp _ hi _ hf := by
    have := hi
    have := hf
    infer_instance

/-! ### Finite type as a generating set -/

/-- If `φ : R →+* A` is of finite type, a finite set and the image of `R` generate the ring `A`. -/
theorem exists_finset_forall_mem_closure {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (h : φ.FiniteType) :
    ∃ t : Finset A, ∀ y : A, y ∈ Subring.closure (Set.range φ ∪ (↑t : Set A)) := by
  let _ := φ.toAlgebra
  obtain ⟨t, ht⟩ : (⊤ : Subalgebra R A).FG := h.out
  refine ⟨t, fun y ↦ ?_⟩
  have := DCAG.ChartDictionary.mem_closure_of_adjoin_eq_top (R := R) (A := A)
    (subset_refl (↑t : Set A)) ht y
  rwa [RingHom.algebraMap_toAlgebra] at this

/-- Let `θ : A →+* B` be surjective. If a set `t` and the image of `R` generate the ring `A`, then
`θ(t)` and the image of `R` generate `B`. -/
theorem forall_mem_closure_map {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (θ : A →+* B) (hθ : Function.Surjective θ) {t : Set A}
    (h : ∀ y : A, y ∈ Subring.closure (Set.range φ ∪ t)) (z : B) :
    z ∈ Subring.closure (Set.range (θ.comp φ) ∪ θ '' t) := by
  obtain ⟨y, rfl⟩ := hθ z
  have hle : Subring.closure (Set.range φ ∪ t) ≤
      (Subring.closure (Set.range (θ.comp φ) ∪ θ '' t)).comap θ := by
    refine Subring.closure_le.mpr ?_
    rintro x (⟨r, rfl⟩ | hx)
    · exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  exact hle (h y)

/-! ### Restriction along an equality of opens -/

section Restriction

variable {X : Scheme.{u}}

/-- Two successive restrictions of a function are one restriction. -/
theorem resO_resO {W₁ W₂ W₃ : X.Opens} (h₁₂ : W₂ ≤ W₁) (h₂₃ : W₃ ≤ W₂) (a : Γ(X, W₁)) :
    resO h₂₃ (resO h₁₂ a) = resO (h₂₃.trans h₁₂) a := by
  change (X.presheaf.map (homOfLE h₂₃).op).hom ((X.presheaf.map (homOfLE h₁₂).op).hom a) = _
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  exact congrArg (fun q ↦ (X.presheaf.map q).hom a) (Subsingleton.elim _ _)

/-- The restriction of a function to its own domain is the function. -/
theorem resO_self {W : X.Opens} (h : W ≤ W) (a : Γ(X, W)) : resO h a = a := by
  simp [resO]

/-- The restriction of functions between equal opens is surjective. -/
theorem surjective_resO_of_eq {W W' : X.Opens} (h : W = W') (h' : W ≤ W') :
    Function.Surjective fun a : Γ(X, W') ↦ resO h' a := by
  subst h
  exact fun a ↦ ⟨a, resO_self h' a⟩

/-- The restriction of functions as a ring homomorphism. -/
def resOHom {W W' : X.Opens} (h : W' ≤ W) : Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

/-- The value of `resOHom h` at a function is its restriction. -/
@[simp] theorem resOHom_apply {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) :
    resOHom h a = resO h a := rfl

end Restriction

/-! ### Re-indexing the coordinate ratios -/

section Reindex

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- If `s' ∘ φ = s`, the ratios of `s'` at indices `φ i` and `φ k` are the restrictions of the
ratios of `s`. -/
theorem ratio_reindex {ι ι' : Type*} (s : ι → Γ(L, ⊤)) (s' : ι' → Γ(L, ⊤)) (φ : ι → ι')
    (hφ : ∀ i, s' (φ i) = s i) (i k : ι) :
    ratio s' (φ i) (φ k) = resO (le_of_eq (congrArg (nvOpen L) (hφ i))) (ratio s i k) := by
  have hle := le_of_eq (congrArg (nvOpen L) (hφ i))
  refine (eq_div (s' (φ i)) le_rfl ?_).symm
  have h := resO_ratio_smul s hle k
  have e₁ : resT (nvCover s' (φ i)) (s' (φ i)) = resT (nvCover s' (φ i)) (s i) :=
    congrArg _ (hφ i)
  have e₂ : resT (nvCover s' (φ i)) (s' (φ k)) = resT (nvCover s' (φ i)) (s k) :=
    congrArg _ (hφ k)
  exact (congrArg (fun z ↦ resO hle (ratio s i k) • z) e₁).trans (h.trans e₂.symm)

/-- If `s' ∘ φ = s`, the nonvanishing open of `s'` at `φ i` is that of `s` at `i`. -/
theorem nvCover_reindex {ι ι' : Type*} (s : ι → Γ(L, ⊤)) (s' : ι' → Γ(L, ⊤)) (φ : ι → ι')
    (hφ : ∀ i, s' (φ i) = s i) (i : ι) : nvCover s' (φ i) = nvCover s i :=
  congrArg (nvOpen L) (hφ i)

end Reindex

/-! ### Immersions from a part of the charts -/

section Subcover

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L] {n : ℕ}

open DCAG.SectionsToProjectiveSpace in
/-- Let `p : X ⟶ ℙⁿ_S` be the morphism of generating sections `s₀, …, sₙ`. If the `X_{sᵢ}` with `i`
in a part of the indices cover `X`, and `p` is an immersion of each of these into `D₊(Tᵢ)`, then `p`
is an immersion. -/
theorem isImmersion_of_isImmersion_standardOpen_subcover {S : Scheme.{u}}
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) (p : X ⟶ projectiveSpaceOver n S)
    (hchart : ∀ k, (nvCover s k).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s k) (span_range_chartRatio s k))
    {J : Type*} (ψ : J → Fin (n + 1)) (hJ : ∀ x : X, ∃ j, x ∈ nvCover s (ψ j))
    (hcl : ∀ j : J, ∃ g : (nvCover s (ψ j)).toScheme ⟶
        (ProjectiveSpace.standardOpen n S (ψ j)).toScheme,
      IsImmersion g ∧
        g ≫ (ProjectiveSpace.standardOpen n S (ψ j)).ι = (nvCover s (ψ j)).ι ≫ p) :
    IsImmersion p := by
  have hop : MorphismProperty.HasOfPostcompProperty (@IsImmersion) (@IsOpenImmersion) :=
    ⟨fun q i _ hqi ↦ MorphismProperty.HasOfPostcompProperty.of_postcomp
      (W := @IsImmersion) (W' := (⊤ : MorphismProperty Scheme)) q i trivial hqi⟩
  apply IsZariskiLocalAtTarget.of_forall_source_exists_preimage (P := @IsImmersion) p
  intro x
  obtain ⟨j, hi⟩ := hJ x
  have hpre : p ⁻¹ᵁ ProjectiveSpace.standardOpen n S (ψ j) = nvCover s (ψ j) :=
    DCAG.AmpleImmersionReduction.preimage_standardOpen s hs p hchart (ψ j)
  refine ⟨ProjectiveSpace.standardOpen n S (ψ j), ?_, ?_⟩
  · exact show x ∈ p ⁻¹ᵁ ProjectiveSpace.standardOpen n S (ψ j) from hpre ▸ hi
  · rw [hpre]
    obtain ⟨g, hgcl, hgfac⟩ := hcl j
    rw [← hgfac]
    have := hgcl
    infer_instance

open DCAG.SectionsToProjectiveSpace in
/-- Let `p : X ⟶ ℙⁿ_S` be the morphism of generating sections `s₀, …, sₙ`. If the affine `X_{sᵢ}`
with `i` in a part of the indices cover `X`, lie over affine opens `Vᵢ` of `S`, and have rings
generated by the ratios `sₖ / sᵢ` and the functions from `Vᵢ`, then `p` is an immersion. -/
theorem isImmersion_of_closure_subcover (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
    {S : Scheme.{u}} {f : X ⟶ S} (p : X ⟶ projectiveSpaceOver n S)
    (hpf : p ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (hchart : ∀ i, (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i))
    {J : Type*} (ψ : J → Fin (n + 1)) (hJ : ∀ x : X, ∃ j, x ∈ nvCover s (ψ j))
    (haff : ∀ j : J, IsAffineOpen (nvCover s (ψ j)))
    (V : J → S.Opens) (hV : ∀ j : J, IsAffineOpen (V j))
    (hle : ∀ j : J, nvCover s (ψ j) ≤ f ⁻¹ᵁ V j)
    (hgen : ∀ (j : J) (y : Γ(X, nvCover s (ψ j))), y ∈ Subring.closure
      (Set.range (fun r ↦ (f.appLE (V j) (nvCover s (ψ j)) (hle j)).hom r) ∪
        Set.range (ratio s (ψ j)))) :
    IsImmersion p :=
  isImmersion_of_isImmersion_standardOpen_subcover s hs p hchart ψ hJ
    fun j ↦ DCAG.ChartDictionary.exists_isImmersion_standardOpen s p hpf (ψ j) (hchart (ψ j))
      (hV j) (hle j) (haff j) (hgen j)

end Subcover

/-! ### Generators on equal opens -/

section Transport

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- Let `W = U` be opens of `X` over `V`. If a set `t` and the functions from `V` generate `Γ(X,
U)`, then a set that contains the restrictions of `t` and the functions from `V` generate `Γ(X, W)`.
-/
theorem forall_mem_closure_chart {U W : X.Opens} (hWU : W = U) {V : S.Opens}
    (hleU : U ≤ f ⁻¹ᵁ V) (hleW : W ≤ f ⁻¹ᵁ V) {t : Set Γ(X, U)}
    (ht : ∀ y : Γ(X, U), y ∈ Subring.closure
      (Set.range (fun r ↦ (f.appLE V U hleU).hom r) ∪ t))
    {T : Set Γ(X, W)} (hT : resO hWU.le '' t ⊆ T) (y : Γ(X, W)) :
    y ∈ Subring.closure (Set.range (fun r ↦ (f.appLE V W hleW).hom r) ∪ T) := by
  have hcomp : (resOHom hWU.le).comp (f.appLE V U hleU).hom = (f.appLE V W hleW).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_map f hleU (homOfLE hWU.le).op)
  have h := forall_mem_closure_map (f.appLE V U hleU).hom (resOHom hWU.le)
    (surjective_resO_of_eq hWU hWU.le) ht y
  rw [hcomp] at h
  exact Subring.closure_mono (Set.union_subset_union_right _ hT) h

end Transport

/-! ### The immersion of a power of an ample module -/

section Main

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive
attribute [local instance] MvPolynomial.gradedAlgebra

variable {X S : Scheme.{u}}

/-- A section of a power of `ℒ` has the nonvanishing open of an element of the section ring. -/
private theorem exists_powSections_nvOpen_eq (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (N : ℕ) (s : Γ(tensorPowModule X L (N : ℤ), ⊤)) :
    ∃ a : DCAG.GradedSections.powSections L N, DCAG.AmpleFiniteAvoidance.nvOpen L a =
      nvOpen (tensorPowModule X L (N : ℤ)) s := by
  obtain ⟨a, ha⟩ := DCAG.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L N s
  refine ⟨a, TopologicalSpace.Opens.ext ?_⟩
  rw [DCAG.AmpleFiniteAvoidance.coe_nvOpen, ha, DCAG.NonvanishingOpen.coe_nonvanishingOpen]

/-- Let `ℒ` be ample on `X` and `f : X ⟶ S` locally of finite type. Some positive power of `ℒ` has
generating sections `s₀, …, sₙ` such that some of the `X_{sᵢ}` are affine, cover `X`, lie over
affine opens `Vᵢ` of `S`, and have rings generated by the ratios `sₖ / sᵢ` and the functions from
`Vᵢ`. -/
private theorem exists_family_mem_closure (f : X ⟶ S) [LocallyOfFiniteType f] (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (hL : IsAmple X L) :
    ∃ (N m n : ℕ) (s : Fin (n + 1) → Γ(tensorPowModule X L (N : ℤ), ⊤)) (ψ : Fin m → Fin (n + 1))
      (V : Fin m → S.Opens) (hle : ∀ i, nvCover s (ψ i) ≤ f ⁻¹ᵁ V i), 1 ≤ N ∧
      (∀ x : X, ∃ i, x ∈ nvCover s (ψ i)) ∧ (∀ i, IsAffineOpen (nvCover s (ψ i))) ∧
      (∀ i, IsAffineOpen (V i)) ∧ ∀ i (y : Γ(X, nvCover s (ψ i))), y ∈ Subring.closure
        (Set.range (fun r ↦ (f.appLE (V i) (nvCover s (ψ i)) (hle i)).hom r) ∪
          Set.range (ratio s (ψ i))) := by
  obtain ⟨N₀, m, s₀, hN₀, hgen₀, haff₀, hover⟩ :=
    DCAG.AmpleChartsOverBase.exists_generating_family_finiteType_of_isAmple L hL f
  choose V hVaff hle₀ hFT using hover
  choose t ht using fun i ↦ exists_finset_forall_mem_closure _ (hFT i)
  choose a ha using fun i ↦ exists_powSections_nvOpen_eq L N₀ (s₀ i)
  have hcov {U : Fin (m + 1) → X.Opens} (hU : ∀ i, U i = nvCover s₀ i) (x : X) : ∃ i, x ∈ U i :=
    (exists_mem_nvCover_of_generatesStalks s₀ hgen₀ x).imp fun i hi ↦ (hU i).ge hi
  obtain ⟨N₁, s₁, hnv, hN₁, -, hr⟩ :=
    DCAG.ChartDegreeEqualisation.exists_family_ratio_eq L hL hN₀ a (hcov ha)
      fun i (j : {x : Γ(X, nvCover s₀ i) // x ∈ t i}) ↦ resO (ha i).le j.1
  obtain ⟨n, s, φ, hφ, -⟩ := DCAG.AmpleChartsOverBase.exists_fin_family s₁
  have hW (i) : nvCover s (φ (Sum.inl i)) = nvCover s₀ i :=
    (nvCover_reindex s₁ s φ hφ (Sum.inl i)).trans ((hnv i).trans (ha i))
  refine ⟨N₁, m + 1, n, s, fun i ↦ φ (Sum.inl i), V, fun i ↦ (hW i).le.trans (hle₀ i), hN₁,
    hcov hW, fun i ↦ hW i ▸ haff₀ i, hVaff, fun i ↦ forall_mem_closure_chart (hW i) (hle₀ i) _
      (ht i) ?_⟩
  rintro z ⟨w, hw, rfl⟩
  refine ⟨φ (Sum.inr ⟨i, w, hw⟩), ?_⟩
  rw [ratio_reindex s₁ s φ hφ (Sum.inl i) (Sum.inr ⟨i, w, hw⟩), hr i ⟨w, hw⟩]
  simp only [resO_resO]

/-- Let `ℒ` be ample on `X` and `f : X ⟶ S` locally of finite type. Some positive power of `ℒ` has
generating sections whose morphism to `ℙⁿ_S` is an immersion. -/
theorem chartImmersion (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.AmpleImmersionReduction.ChartImmersion f L := by
  intro hL hft
  obtain ⟨N, m, n, s, ψ, V, hle, hN, hcov, haff, hV, hgen⟩ := exists_family_mem_closure f L hL
  have hs : GeneratesStalks s :=
    DCAG.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem s fun x ↦
      (hcov x).elim fun i hi ↦ ⟨_, hi⟩
  exact ⟨N, n, s, by exact_mod_cast hN, hs, fun p hpf hchart ↦
    isImmersion_of_closure_subcover s hs p hpf hchart ψ hcov haff V hV hle hgen⟩

end Main

end DCAG.ChartImmersionFinish
