/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Projection
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Splitting
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Linear

/-!
# Factorizations through complexes with smaller support

Let `R` be a Noetherian ring, `T` a closed subset of `Spec R` and `p : Q ⟶ Spec R` a proper morphism
from an algebraic space.  Let `A` and `D` be bounded coherent complexes on `Q`, where `A` is
supported over `T`.  There is a morphism `π : D' ⟶ D` from a bounded coherent complex supported over
`T` such that every morphism `A ⟶ D` factors through `π`, and every morphism `Rp_*A ⟶ Rp_*D` through
`Rp_*π`; if `Rp_*D = 0`, then `Rp_*D' = 0`.  The complex `D'` is the tensor product of `D` with the
dual of a Koszul complex.  Dually for the morphisms `D ⟶ A`.

## Main results

* `DCAG.DirectImageLocalization.exists_dbCohSupported_and_forall_exists_comp_eq`: the
  morphisms from `A`.
* `DCAG.DirectImageLocalization.exists_dbCohSupported_and_forall_exists_eq_comp`: the
  morphisms to `A`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.16 and the proof
  of Lemma 4.12.

## Tags

Koszul complex, support, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform BigFppfOver

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj V)] {Q : AlgebraicSpaces B S hS} {p : Q ⟶ Affine.space V}
  (hV : IsNoetherianSpace (Affine.space V)) (hp : IsProperHom p) {T : Set (Pts (Affine.space V))}
  (hT : IsClosed T)

include hV hT in
/-- A closed subset of the spectrum of a Noetherian ring is the zero locus of finitely many
elements. -/
theorem exists_list_eq_zeroLocusPoints : ∃ x : List Γ((toScheme B S hS).obj V, ⊤),
    T = Affine.zeroLocusPoints V (Ideal.span {y | y ∈ x}) := by
  have := noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS
    (Affine.space V).1 (Affine.space V).2 hV.1 hV.2.2
  obtain ⟨I, ⟨s, rfl⟩, h⟩ := WeakApproximability.exists_fg_eq_zeroLocusPoints V T hT
    (TopologicalSpace.NoetherianSpace.isCompact _)
  exact ⟨s.toList, by simpa using h⟩

/-- `K ⊗ᴸ C = 0` if `C = 0`. -/
private theorem isZero_tensor_obj {Y : AlgebraicSpaces B S hS} (K : D B S hS Y) {C : D B S hS Y}
    (hC : IsZero C) : IsZero (((tensor Y).obj K).obj C) :=
  ((tensor Y).obj K).map_isZero hC

include hp in
/-- `exists_iso_push_koszul` for `p : Q ⟶ Spec R` and the identity of `Spec R`, at a complex `D`. -/
private theorem exists_iso_push_koszul_id (x : List Γ((toScheme B S hS).obj V, ⊤)) {D : D B S hS Q}
    (hD : Dqc Q D) :
    (∃ e : (push p).obj (((tensor Q).obj ((pullAffine p).obj
          (DerivedCategory.Koszul.obj x))).obj D) ≅
        ((tensor (Affine.space V)).obj ((pullAffine (𝟙 (Affine.space V))).obj
          (DerivedCategory.Koszul.obj x))).obj ((push p).obj D),
      (push p).map ((koszulι p x).app D) ≫ e.hom = (koszulι (𝟙 _) x).app ((push p).obj D)) ∧
    ∃ e : (push p).obj (((tensor Q).obj ((pullAffine p).obj
          (DerivedCategory.Koszul.dualObj x))).obj D) ≅
        ((tensor (Affine.space V)).obj ((pullAffine (𝟙 (Affine.space V))).obj
          (DerivedCategory.Koszul.dualObj x))).obj ((push p).obj D),
      e.hom ≫ (koszulπ (𝟙 _) x).app ((push p).obj D) = (push p).map ((koszulπ p x).app D) := by
  have key (q : Q ⟶ Affine.space V) (hq : p ≫ 𝟙 _ = q) :
      (∃ e : (push p).obj (((tensor Q).obj ((pullAffine q).obj
            (DerivedCategory.Koszul.obj x))).obj D) ≅
          ((tensor (Affine.space V)).obj ((pullAffine (𝟙 (Affine.space V))).obj
            (DerivedCategory.Koszul.obj x))).obj ((push p).obj D),
        (push p).map ((koszulι q x).app D) ≫ e.hom = (koszulι (𝟙 _) x).app ((push p).obj D)) ∧
      ∃ e : (push p).obj (((tensor Q).obj ((pullAffine q).obj
            (DerivedCategory.Koszul.dualObj x))).obj D) ≅
          ((tensor (Affine.space V)).obj ((pullAffine (𝟙 (Affine.space V))).obj
            (DerivedCategory.Koszul.dualObj x))).obj ((push p).obj D),
        e.hom ≫ (koszulπ (𝟙 _) x).app ((push p).obj D) = (push p).map ((koszulπ q x).app D) := by
    subst hq
    obtain ⟨⟨e, he⟩, e', he'⟩ := exists_iso_push_koszul p (𝟙 _) (isQuasiCompact_of_isProper hp)
      (isQuasiSeparated_of_isProper hp) x
    exact ⟨⟨e.app ⟨D, hD⟩, he ⟨D, hD⟩⟩, e'.app ⟨D, hD⟩, he' ⟨D, hD⟩⟩
  exact key p (Category.comp_id p)

include hV hp hT

/-- Let `p : Q ⟶ Spec R` be proper, for a Noetherian ring `R`, and let `A` and `D` be bounded
coherent complexes on `Q`, with `A` supported over the closed subset `T`.  There is a morphism
`π : D' ⟶ D` from a bounded coherent complex supported over `T` such that `Rp_*D' = 0` if
`Rp_*D = 0`, every morphism `A ⟶ D` factors through `π`, and every morphism `Rp_*A ⟶ Rp_*D` factors
through `Rp_*π`. -/
theorem exists_dbCohSupported_and_forall_exists_comp_eq {A D : D B S hS Q}
    (hA : DbCohSupported Q (ptsMap p ⁻¹' T) A) (hD : DbCoh Q D) :
    ∃ (D' : _) (π : D' ⟶ D), DbCohSupported Q (ptsMap p ⁻¹' T) D' ∧
      (IsZero ((push p).obj D) → IsZero ((push p).obj D')) ∧
      (∀ φ : A ⟶ D, ∃ a, a ≫ π = φ) ∧
      ∀ u : (push p).obj A ⟶ (push p).obj D, ∃ u', u' ≫ (push p).map π = u := by
  have hQ := BaseChange.isNoetherianSpace_of_isProperHom p hV hp
  have hA' := dbCohSupported_push p hV hp hT _ hA
  obtain ⟨x, rfl⟩ := exists_list_eq_zeroLocusPoints hV hT
  obtain ⟨n₀, h₀⟩ := exists_forall_splittings_and_factorizations p hQ x hA
  obtain ⟨n₁, h₁⟩ := exists_forall_splittings_and_factorizations (𝟙 _) hV x
    (C := (push p).obj A) ⟨hA'.1, by simpa [ptsMap] using hA'.2⟩
  let n := max (max n₀ n₁) 1
  obtain ⟨e, he⟩ := (exists_iso_push_koszul_id hp (x.map (· ^ n)) hD.1.2).2
  refine ⟨_, (koszulπ p (x.map (· ^ n))).app D, (dbCohSupported_koszul p hQ hD x (by lia)).2,
    fun h ↦ (isZero_tensor_obj _ h).of_iso e, fun φ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨a, ha⟩ := ((h₀ n (by lia)).2 D).1 φ
    exact ⟨a, ha.symm⟩
  · obtain ⟨a, ha⟩ := ((h₁ n (by lia)).2 _).1 u
    refine ⟨a ≫ e.inv, ?_⟩
    rw [← he, Category.assoc, e.inv_hom_id_assoc]
    exact ha.symm

/-- Let `p : Q ⟶ Spec R` be proper, for a Noetherian ring `R`, and let `A` and `D` be bounded
coherent complexes on `Q`, with `A` supported over the closed subset `T`.  There is a morphism
`ι : D ⟶ D'` to a bounded coherent complex supported over `T` such that `Rp_*D' = 0` if
`Rp_*D = 0`, every morphism `D ⟶ A` factors through `ι`, and every morphism `Rp_*D ⟶ Rp_*A` factors
through `Rp_*ι`. -/
theorem exists_dbCohSupported_and_forall_exists_eq_comp {A D : D B S hS Q}
    (hA : DbCohSupported Q (ptsMap p ⁻¹' T) A) (hD : DbCoh Q D) :
    ∃ (D' : _) (ι : D ⟶ D'), DbCohSupported Q (ptsMap p ⁻¹' T) D' ∧
      (IsZero ((push p).obj D) → IsZero ((push p).obj D')) ∧
      (∀ φ : D ⟶ A, ∃ a, ι ≫ a = φ) ∧
      ∀ u : (push p).obj D ⟶ (push p).obj A, ∃ u', (push p).map ι ≫ u' = u := by
  have hQ := BaseChange.isNoetherianSpace_of_isProperHom p hV hp
  have hA' := dbCohSupported_push p hV hp hT _ hA
  obtain ⟨x, rfl⟩ := exists_list_eq_zeroLocusPoints hV hT
  obtain ⟨n₀, h₀⟩ := exists_forall_splittings_and_factorizations p hQ x hA
  obtain ⟨n₁, h₁⟩ := exists_forall_splittings_and_factorizations (𝟙 _) hV x
    (C := (push p).obj A) ⟨hA'.1, by simpa [ptsMap] using hA'.2⟩
  let n := max (max n₀ n₁) 1
  obtain ⟨e, he⟩ := (exists_iso_push_koszul_id hp (x.map (· ^ n)) hD.1.2).1
  refine ⟨_, (koszulι p (x.map (· ^ n))).app D, (dbCohSupported_koszul p hQ hD x (by lia)).1,
    fun h ↦ (isZero_tensor_obj _ h).of_iso e, fun φ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨a, ha⟩ := ((h₀ n (by lia)).2 D).2 φ
    exact ⟨a, ha.symm⟩
  · obtain ⟨a, ha⟩ := ((h₁ n (by lia)).2 _).2 u
    refine ⟨e.hom ≫ a, ?_⟩
    rw [← Category.assoc, he]
    exact ha.symm

end DCAG.DirectImageLocalization
