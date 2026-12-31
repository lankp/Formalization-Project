/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasicoherentBasicOpen/LocalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic

/-!
# Membership in submodules of sections over an affine open is local

Let `F` be a quasi-coherent module on a scheme `X`, `U` an affine open and `C` a submodule of
`Γ(F, U)`.

## Main definitions

* `AlgebraicGeometry.basicOpenSaturation`: the sections over the basic open of `g` that a power of
  `g` maps to the restriction of an element of `C`.

## Main results

* `AlgebraicGeometry.mem_of_locally_pow_smul_restrict_mem` and
  `AlgebraicGeometry.mem_of_locally_mem_span_restrict`: a section over `U` lies in `C` if it does so
  locally, up to powers of the functions, or in the span of the restrictions.
* `AlgebraicGeometry.surjective_app_of_epi_of_isAffineOpen`: an epimorphism of quasi-coherent
  modules is surjective on sections over an affine open.
* `Submodule.mem_of_span_eq_top_of_exists_pow_smul_mem`: the algebraic form.

## References

* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

/-- Let the family `s` generate the unit ideal. If for every `i` some `s i ^ n • x` lies in the
submodule `C`, then so does `x`. -/
theorem Submodule.mem_of_span_eq_top_of_exists_pow_smul_mem {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (C : Submodule R M) {ι : Type*} (s : ι → R)
    (hs : Ideal.span (Set.range s) = ⊤) (x : M)
    (H : ∀ i, ∃ n : ℕ, s i ^ n • x ∈ C) : x ∈ C := by
  choose n hn using H
  refine C.mem_of_span_top_of_smul_mem (Set.range fun i ↦ s i ^ n i) ?_ x ?_
  · rw [← Ideal.radical_eq_top, eq_top_iff, ← hs, Ideal.span_le]
    rintro a ⟨i, rfl⟩
    exact ⟨n i, Ideal.subset_span ⟨i, rfl⟩⟩
  · rintro ⟨-, i, rfl⟩
    exact hn i

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Let `C` be a submodule of the sections of a quasi-coherent module over an affine open `U`. A
section `t` lies in `C` if every point of `U` has a neighbourhood `X.basicOpen g` on which some `g ^
N • t` agrees with an element of `C`. -/
theorem mem_of_locally_pow_smul_restrict_mem (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (C : Submodule Γ(X, U) Γ(F, U)) (t : Γ(F, U))
    (h : ∀ x ∈ U, ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧ ∃ N : ℕ, ∃ c ∈ C,
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ N • t) =
        F.presheaf.map (homOfLE (X.basicOpen_le g)).op c) :
    t ∈ C := by
  set s : Set Γ(X, U) := {g : Γ(X, U) | ∃ N : ℕ, ∃ c ∈ C,
    F.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ N • t) =
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op c}
  have hspan : Ideal.span s = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨g, hmem, hg⟩ := h y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hg⟩, hmem⟩
  refine C.mem_of_span_eq_top_of_exists_pow_smul_mem (fun g : s ↦ (g : Γ(X, U))) ?_ t ?_
  · simpa using hspan
  · rintro ⟨g, N, c, hcC, hres⟩
    have : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
      hU.isLocalization_basicOpen g
    let : Module Γ(X, U) Γ(F, X.basicOpen g) :=
      Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen g))
    have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let ρ : Γ(F, U) →ₗ[Γ(X, U)] Γ(F, X.basicOpen g) :=
      { toFun a := F.presheaf.map (homOfLE (X.basicOpen_le g)).op a
        map_add' a b := map_add _ a b
        map_smul' r a := Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r a }
    have hloc : IsLocalizedModule (Submonoid.powers g) ρ :=
      isLocalizedModule_restrict_basicOpen F hU g ρ fun _ ↦ rfl
    have hρ : ρ (g ^ N • t) = ρ c := hres
    obtain ⟨⟨_, k, rfl⟩, hd⟩ :=
      (IsLocalizedModule.eq_iff_exists (S := Submonoid.powers g) ρ).mp hρ
    replace hd : g ^ k • g ^ N • t = g ^ k • c := hd
    refine ⟨k + N, ?_⟩
    rw [pow_add, mul_smul, hd]
    exact C.smul_mem _ hcC

/-- Restriction of sections to a basic open is semilinear. -/
theorem smul_restrict_basicOpen (F : X.Modules) {U : X.Opens} (g : Γ(X, U)) (r : Γ(X, U))
    (x : Γ(F, U)) :
    (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) r •
        F.presheaf.map (homOfLE (X.basicOpen_le g)).op x =
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op (r • x) :=
  (Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r x).symm

/-- The submodule of the sections over `X.basicOpen g` that some power of `g` maps to the
restriction of an element of `C`. -/
def basicOpenSaturation (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (C : Submodule Γ(X, U) Γ(F, U)) (g : Γ(X, U)) :
    Submodule Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) where
  carrier := {u | ∃ (N : ℕ) (c : Γ(F, U)), c ∈ C ∧
    (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) g ^ N • u =
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op c}
  zero_mem' := ⟨0, 0, C.zero_mem, by simp⟩
  add_mem' := by
    rintro u v ⟨N, c, hc, hu⟩ ⟨M, d, hd, hv⟩
    refine ⟨N + M, g ^ M • c + g ^ N • d,
      C.add_mem (C.smul_mem _ hc) (C.smul_mem _ hd), ?_⟩
    rw [map_add, ← smul_restrict_basicOpen, ← smul_restrict_basicOpen, ← hu, ← hv,
      map_pow, map_pow, smul_smul, smul_smul, smul_add, pow_add,
      mul_comm ((algebraMap Γ(X, U) Γ(X, X.basicOpen g)) g ^ M)
        ((algebraMap Γ(X, U) Γ(X, X.basicOpen g)) g ^ N)]
  smul_mem' := by
    rintro r u ⟨N, c, hc, hu⟩
    have : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
      hU.isLocalization_basicOpen g
    obtain ⟨⟨a, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g) r
    obtain ⟨M, hM₀⟩ := s.2
    have hM : (g : Γ(X, U)) ^ M = (s : Γ(X, U)) := hM₀
    refine ⟨M + N, a • c, C.smul_mem _ hc, ?_⟩
    have hcalc : (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) g ^ (M + N) * r =
        (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) a *
          (algebraMap Γ(X, U) Γ(X, X.basicOpen g)) g ^ N := by
      rw [pow_add, ← map_pow, hM, ← hr]
      ring
    rw [← smul_restrict_basicOpen, ← hu, smul_smul, smul_smul, hcalc]

/-- Let `C` be a submodule of the sections of a quasi-coherent module over an affine open `U`. A
section lies in `C` if every point of `U` has a neighbourhood `X.basicOpen g` on which it lies in
the span of the restrictions of `C`. -/
theorem mem_of_locally_mem_span_restrict (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (C : Submodule Γ(X, U) Γ(F, U)) (t : Γ(F, U))
    (h : ∀ x ∈ U, ∃ g : Γ(X, U), x ∈ X.basicOpen g ∧
      F.presheaf.map (homOfLE (X.basicOpen_le g)).op t ∈
        Submodule.span Γ(X, X.basicOpen g)
          (F.presheaf.map (homOfLE (X.basicOpen_le g)).op '' C)) :
    t ∈ C := by
  refine mem_of_locally_pow_smul_restrict_mem F hU C t fun x hx ↦ ?_
  obtain ⟨g, hmem, hspan⟩ := h x hx
  have hle : Submodule.span Γ(X, X.basicOpen g)
      (F.presheaf.map (homOfLE (X.basicOpen_le g)).op '' C) ≤ basicOpenSaturation F hU C g := by
    rw [Submodule.span_le]
    rintro - ⟨c, hc, rfl⟩
    exact ⟨0, c, hc, by simp⟩
  obtain ⟨N, c, hc, hNc⟩ := hle hspan
  refine ⟨g, hmem, N, c, hc, ?_⟩
  rw [← hNc, ← smul_restrict_basicOpen, map_pow]

/-- An epimorphism of quasi-coherent modules is surjective on sections over an affine open. -/
theorem surjective_app_of_epi_of_isAffineOpen {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (φ.app U) := by
  let f := hU.fromSpec
  let φ₂ := (Scheme.Modules.restrictFunctor f).map φ
  have hEpi₂ : Epi φ₂ := inferInstance
  let P := SheafOfModules.isQuasicoherent (Spec (CommRingCat.of Γ(X, U))).ringCatSheaf
  let qM : P.FullSubcategory := ⟨M.restrict f, by infer_instance⟩
  let qN : P.FullSubcategory := ⟨N.restrict f, by infer_instance⟩
  let φq : qM ⟶ qN := ⟨φ₂⟩
  have hEpiQ : Epi φq :=
    ⟨fun a b hab ↦ ObjectProperty.hom_ext _ ((cancel_epi φ₂).mp (congrArg (fun k ↦ k.hom) hab))⟩
  have hEpiΓ :
      Epi ((AlgebraicGeometry.tildeEquiv (R := CommRingCat.of Γ(X, U))).inverse.map φq) :=
    inferInstance
  have hs₂ : Function.Surjective (φ₂.app ⊤) := by
    have h := (ModuleCat.epi_iff_surjective _).mp hEpiΓ
    exact h
  rw [← show f ''ᵁ ⊤ = U by simp [f]]
  intro y
  obtain ⟨x, hx⟩ := hs₂ ((N.restrictAppIso f ⊤).inv y)
  refine ⟨(M.restrictAppIso f ⊤).hom x, ?_⟩
  have h : (N.restrictAppIso f ⊤).hom (φ₂.app ⊤ x) =
      φ.app (f ''ᵁ ⊤) ((M.restrictAppIso f ⊤).hom x) := rfl
  rw [← h, hx]
  simp

end AlgebraicGeometry
