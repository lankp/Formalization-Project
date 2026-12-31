/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/QuasiAffineOpenImmersionSubring.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.LimitsOfSchemes.CompactOpenLocalization.StageOpenImmersion
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.FibreProductOpenImmersion
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic

/-!
# Immersions of a quasi-affine scheme given by finitely many functions

Let `V ⟶ U` be locally of finite type, `V` quasi-affine and `U` affine. There is a finite set `s` of
functions on `V` such that a morphism from `V` to an affine scheme `P` over `U` is an immersion as
soon as every member of `s` comes from a function on `P`; it is an open immersion if moreover `Γ(P)
⟶ Γ(V)` is injective.

## Main results

* `AlgebraicGeometry.exists_finset_isOpenImmersion_toSpecΓ_comp_specMap`: open immersions.
* `AlgebraicGeometry.exists_finset_isImmersion_of_range_appTop`: immersions.

## References

* [Stacks Project, Tag 0871](https://stacks.math.columbia.edu/tag/0871)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quasi-affine scheme is covered by finitely many affine basic opens of global sections. -/
theorem Scheme.exists_fin_isAffineOpen_basicOpen_iSup_eq_top (V : Scheme.{u})
    [V.IsQuasiAffine] :
    ∃ (n : ℕ) (b : Fin n → Γ(V, ⊤)), (∀ i, IsAffineOpen (V.basicOpen (b i))) ∧
      ⨆ i, V.basicOpen (b i) = ⊤ := by
  classical
  have hpt : ∀ x : V, ∃ g : Γ(V, ⊤), IsAffineOpen (V.basicOpen g) ∧ x ∈ V.basicOpen g := by
    intro x
    obtain ⟨g, haff, hx, -⟩ :=
      DCAG.AmpleCluster.exists_affine_basicOpen_of_finite_of_isQuasiAffine
      (X := V) (E := {x}) (Set.finite_singleton x) ⊤ (by simp)
    exact ⟨g, haff, hx rfl⟩
  choose g hgaff hgmem using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V.basicOpen (g x) : Set V))
    (fun x => (V.basicOpen (g x)).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hgmem x⟩)
  refine ⟨t.card, fun i => g (t.equivFin.symm i), fun i => hgaff _, ?_⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

/-- Let
`φ : C ⟶ A` be injective, `c ∈ C` with `φ c = a`, and suppose `A_a` is generated, as an algebra
over a ring `R` mapping to `C`, by finitely many fractions whose numerators lie in the image of
`φ`.  Then `C_c ⟶ A_a` is bijective. -/
theorem bijective_awayMap_of_adjoin {R C A : Type u} [CommRing R] [CommRing C] [CommRing A]
    (ψ : R →+* C) (φ : C →+* A) (hφ : Function.Injective φ) (θ : R →+* A)
    (hθ : ∀ r, θ r = φ (ψ r)) (c : C) (T : Finset (Localization.Away (φ c)))
    (hT : letI : Algebra R (Localization.Away (φ c)) :=
        ((algebraMap A (Localization.Away (φ c))).comp θ).toAlgebra
      Algebra.adjoin R (T : Set (Localization.Away (φ c))) = ⊤)
    (hnum : ∀ t ∈ T, ∃ h ∈ Set.range φ, ∃ y : Submonoid.powers (φ c),
      t = IsLocalization.mk' (Localization.Away (φ c)) h y) :
    Function.Bijective (Localization.awayMap φ c) := by
  let : Algebra R (Localization.Away (φ c)) :=
    ((algebraMap A (Localization.Away (φ c))).comp θ).toAlgebra
  refine ⟨?_, ?_⟩
  · rw [Localization.awayMap_injective_iff]
    intro z hz
    exact ⟨0, by rw [hφ (hz.trans (map_zero φ).symm), mul_zero]⟩
  · let S' : Subalgebra R (Localization.Away (φ c)) :=
      { (Localization.awayMap φ c).range with
        algebraMap_mem' := fun r => by
          refine ⟨algebraMap C (Localization.Away c) (ψ r), ?_⟩
          change Localization.awayMap φ c (algebraMap C _ (ψ r)) =
            algebraMap A (Localization.Away (φ c)) (θ r)
          rw [hθ, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq] }
    have hle : (⊤ : Subalgebra R (Localization.Away (φ c))) ≤ S' := by
      rw [← hT, Algebra.adjoin_le_iff]
      intro t ht
      obtain ⟨_, ⟨h, rfl⟩, ⟨y, hy⟩, rfl⟩ := hnum t ht
      obtain ⟨N, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
      refine ⟨IsLocalization.mk' (Localization.Away c) h
        ⟨c ^ N, (Submonoid.mem_powers_iff _ _).2 ⟨N, rfl⟩⟩, ?_⟩
      change Localization.awayMap φ c _ = _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
      congr 1
      exact Subtype.ext (map_pow φ c N)
    exact fun z => hle Algebra.mem_top

/-- Let `A` be an algebra over `R` and `b` an element of `A` such that `A_b` is of finite type over
`R`. There is a finite subset `s` of `A` such that for every injective map `φ : C ⟶ A` of
`R`-algebras whose image contains `s` and every `c` with `φ c = b`, the map `C_c ⟶ A_b` is
bijective. -/
theorem exists_finset_bijective_awayMap {R A : Type u} [CommRing R] [CommRing A] (θ : R →+* A)
    (b : A) (h : ((algebraMap A (Localization.Away b)).comp θ).FiniteType) :
    ∃ s : Finset A, ∀ {C : Type u} [CommRing C] (ψ : R →+* C) (φ : C →+* A),
      Function.Injective φ → (∀ r, θ r = φ (ψ r)) → ∀ c, φ c = b → (s : Set A) ⊆ Set.range φ →
        Function.Bijective (Localization.awayMap φ c) := by
  classical
  let : Algebra R (Localization.Away b) := ((algebraMap A (Localization.Away b)).comp θ).toAlgebra
  obtain ⟨T, hT⟩ := (show Algebra.FiniteType R (Localization.Away b) from h).out
  choose x y hxy using fun t : Localization.Away b ↦
    IsLocalization.exists_mk'_eq (Submonoid.powers b) t
  refine ⟨T.image x, ?_⟩
  rintro C _ ψ φ hφ hθ c rfl hs
  exact bijective_awayMap_of_adjoin ψ φ hφ θ hθ c T hT fun t ht ↦
    ⟨x t, hs (Finset.mem_image_of_mem x ht), y t, (hxy t).symm⟩

/-- Let `π : V ⟶ U` be locally of finite type, `V` quasi-affine and `U` affine. If `D(b)` is an
affine open of `V`, then `Γ(V)_b` is of finite type over `Γ(U)`. -/
theorem finiteType_localizationAway_of_isAffineOpen_basicOpen {V U : Scheme.{u}} (π : V ⟶ U)
    [IsAffine U] [V.IsQuasiAffine] [LocallyOfFiniteType π] (b : Γ(V, ⊤))
    (hb : IsAffineOpen (V.basicOpen b)) :
    ((algebraMap Γ(V, ⊤) (Localization.Away b)).comp π.appTop.hom).FiniteType := by
  have hloc : IsLocalization.Away b Γ(V, V.basicOpen b) :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ b
  let e : Γ(V, V.basicOpen b) ≃+* Localization.Away b :=
    (IsLocalization.algEquiv (Submonoid.powers b) Γ(V, V.basicOpen b)
      (Localization.Away b)).toRingEquiv
  have hcomp : (e : Γ(V, V.basicOpen b) →+* Localization.Away b).comp
      (π.appLE ⊤ (V.basicOpen b) le_top).hom =
        (algebraMap Γ(V, ⊤) (Localization.Away b)).comp π.appTop.hom := by
    ext x
    simp only [RingHom.comp_apply, Scheme.Hom.appLE, CommRingCat.hom_comp, e]
    exact IsLocalization.algEquiv_apply _ _ _ _ |>.trans
      (IsLocalization.map_eq (S := Γ(V, V.basicOpen b)) _ _)
  exact hcomp ▸ (π.finiteType_appLE (isAffineOpen_top U) hb le_top).comp_surjective e.surjective

/-- Let `π : V ⟶ U` be locally of finite type, `V` quasi-affine and `U` affine. There is a finite
set `s` of global functions on `V` such that for every ring `C` under `Γ(U)` and every injective
`Γ(U)`-algebra map `φ : C ⟶ Γ(V)` whose image contains `s`, the composite `V ⟶ Spec Γ(V) ⟶ Spec C`
is an open immersion. -/
theorem exists_finset_isOpenImmersion_toSpecΓ_comp_specMap {V U : Scheme.{u}} (π : V ⟶ U)
    [IsAffine U] [V.IsQuasiAffine] [LocallyOfFiniteType π] :
    ∃ s : Finset Γ(V, ⊤), ∀ {C : CommRingCat.{u}} (ψ : Γ(U, ⊤) ⟶ C) (φ : C ⟶ Γ(V, ⊤)),
      ψ ≫ φ = π.appTop → Function.Injective φ →
        (s : Set Γ(V, ⊤)) ⊆ Set.range φ → IsOpenImmersion (V.toSpecΓ ≫ Spec.map φ) := by
  classical
  obtain ⟨n, b, hbaff, hbcov⟩ := V.exists_fin_isAffineOpen_basicOpen_iSup_eq_top
  choose s hs using fun i ↦ exists_finset_bijective_awayMap π.appTop.hom (b i)
    (finiteType_localizationAway_of_isAffineOpen_basicOpen π (b i) (hbaff i))
  refine ⟨Finset.univ.image b ∪ Finset.univ.biUnion s, ?_⟩
  intro C ψ φ hq hinj hsub
  choose c hc using fun i ↦
    hsub (Finset.mem_union_left _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  have hloc (i : Fin n) : Function.Bijective (Localization.awayMap φ.hom (c i)) :=
    hs i ψ.hom φ.hom hinj (fun r ↦ by rw [← hq]; rfl) (c i) (hc i) fun x hx ↦
      hsub (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩))
  have hcart : IsPullback (CommRingCat.ofHom (RingHom.id C))
      (CommRingCat.ofHom φ.hom) (CommRingCat.ofHom φ.hom)
      (CommRingCat.ofHom (RingHom.id Γ(V, ⊤))) := by
    rw [CommRingCat.ofHom_id, CommRingCat.ofHom_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact isOpenImmersion_toSpecΓ_comp' b hbcov (Spec.map φ)
    (isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback φ.hom (RingHom.id C) φ.hom
      (RingHom.id Γ(V, ⊤)) hcart b c (fun i => (hc i).symm) hloc)

/-- Let `π : V ⟶ U` be locally of finite type, `V` quasi-affine and `U` affine. There is a finite
set `s` of global functions on `V` such that every morphism `g : V ⟶ P` over `U` to an affine scheme
`P` whose map on global functions has image containing `s` is an immersion. -/
theorem exists_finset_isImmersion_of_range_appTop {V U : Scheme.{u}} (π : V ⟶ U)
    [IsAffine U] [V.IsQuasiAffine] [LocallyOfFiniteType π] :
    ∃ s : Finset Γ(V, ⊤), ∀ {P : Scheme.{u}} [IsAffine P] (q : P ⟶ U) (g : V ⟶ P),
      g ≫ q = π → (s : Set Γ(V, ⊤)) ⊆ Set.range g.appTop → IsImmersion g := by
  obtain ⟨s, hs⟩ := exists_finset_isOpenImmersion_toSpecΓ_comp_specMap π
  refine ⟨s, fun {P} _ q g hq hsr => ?_⟩
  let R' : CommRingCat.{u} := CommRingCat.of g.appTop.hom.range
  let φ : R' ⟶ Γ(V, ⊤) := CommRingCat.ofHom g.appTop.hom.range.subtype
  let ρ : Γ(P, ⊤) ⟶ R' := CommRingCat.ofHom g.appTop.hom.rangeRestrict
  have hfac : ρ ≫ φ = g.appTop := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  have h2 : IsOpenImmersion (V.toSpecΓ ≫ Spec.map φ) := by
    refine hs (q.appTop ≫ ρ) φ ?_ Subtype.val_injective ?_
    · rw [Category.assoc, hfac, ← hq, Scheme.Hom.comp_appTop]
    · intro t ht
      obtain ⟨a, ha⟩ := hsr ht
      exact ⟨⟨g.appTop a, a, rfl⟩, ha⟩
  have hcl : IsClosedImmersion (Spec.map ρ) :=
    IsClosedImmersion.spec_of_surjective _ (RingHom.rangeRestrict_surjective g.appTop.hom)
  have : IsImmersion (g ≫ P.toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality, ← hfac, Spec.map_comp, ← Category.assoc]
    exact IsImmersion.comp _ _
  have hg : g = (g ≫ P.toSpecΓ) ≫ inv P.toSpecΓ := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hg]
  exact IsImmersion.comp _ _

end AlgebraicGeometry
