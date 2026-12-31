/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/EtaleUniversallyBounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.TotallySplit
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FibreCardinality
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFromBasis
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.SpecTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import Preliminaries.CommutativeAlgebra.TotallySplit.PrimeSpectrum

/-!
# Degrees of the fibres of an étale morphism

## Main results

* `AlgebraicGeometry.etale_boundsFiberDegrees_tfae`: a bound for the degrees of the fibres of an
  étale morphism is one for the numbers of points of its geometric fibres.
* `AlgebraicGeometry.isFiniteLocallyFreeOfRank_of_etale_of_finite`: an étale scheme over a field
  with finitely many points is finite locally free.
* `AlgebraicGeometry.cardinalMk_eq_of_etale_over_sepClosed`: over a separably closed field its rank
  is the number of its points.

## References

* [Stacks Project, Tag 03WU](https://stacks.math.columbia.edu/tag/03WU)
* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- An étale scheme over a field with finitely many points is finite. -/
theorem isFinite_of_etale_of_finite (k : Type u) [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [Etale p] [Finite Z] : IsFinite p := by
  have : LocallyQuasiFinite p := (locallyQuasiFinite_of_etale p).2
  exact IsFinite.of_locallyQuasiFinite p

/-- The global sections of an étale affine scheme over a field form an étale algebra. -/
private theorem algebra_etale_sections_of_etale (k : Type u) [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [Etale p] [IsAffine Z] :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Algebra.Etale k Γ(Z, ⊤) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  rw [← RingHom.etale_algebraMap]
  change RingHom.Etale ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop).hom
  rw [CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv))
    (HasRingHomProperty.appTop (P := @Etale) p ‹Etale p›)

/-- The global sections of a finite étale scheme over a field form a finite étale algebra (compare
Stacks 02GL). -/
theorem algebra_etale_and_module_finite_sections (k : Type u) [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [Etale p] [IsFinite p] :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    Algebra.Etale k Γ(Z, ⊤) ∧ Module.Finite k Γ(Z, ⊤) := by
  have : IsAffine Z := isAffine_of_isAffineHom p
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  refine ⟨algebra_etale_sections_of_etale k p, ?_⟩
  let φ : CommRingCat.of k ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  have hφ : Spec.map φ = Z.isoSpec.inv ≫ p := by
    simpa only [φ, Spec.map_comp, ← Scheme.isoSpec_Spec_inv] using Scheme.isoSpec_inv_naturality p
  have hFi : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  exact RingHom.finite_algebraMap.mp (show (algebraMap k Γ(Z, ⊤)).Finite from
    (IsFinite.SpecMap_iff φ).mp hFi)

/-- An étale scheme `Z` over a field `k` with finitely many points is finite locally free of rank
`dim_k Γ(Z, 𝒪_Z)`. -/
theorem isFiniteLocallyFreeOfRank_of_etale_of_finite (k : Type u) [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) [Etale p] [Finite Z] :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank p (Module.finrank k Γ(Z, ⊤)) := by
  have : IsFinite p := isFinite_of_etale_of_finite k p
  have : IsAffine Z := isAffine_of_isAffineHom p
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  have : Module.Finite k Γ(Z, ⊤) := (algebra_etale_and_module_finite_sections k p).2
  exact DCAG.Morphisms.isFiniteLocallyFreeOfRank_of_basis p _
    ⟨Module.finBasis k Γ(Z, ⊤)⟩

/-- An étale affine scheme `Z` over a separably closed field `K` has `dim_K Γ(Z, 𝒪_Z)` points. -/
public theorem cardinalMk_eq_finrank_globalSections_of_etale {K : Type u} [Field K]
    [IsSepClosed K] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) [Etale p] [IsAffine Z] :
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
    Cardinal.mk (Z : Type u) = Module.finrank K ↑Γ(Z, ⊤) := by
  let _ := ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop).hom.toAlgebra
  have : Algebra.Etale K ↑Γ(Z, ⊤) := algebra_etale_sections_of_etale K p
  rw [← Algebra.IsFiniteSplit.cardinalMk_primeSpectrum_eq_finrank (K := K) (A := ↑Γ(Z, ⊤))]
  exact Cardinal.mk_congr Z.isoSpec.hom.homeomorph.toEquiv

/-- An étale scheme over a separably closed field that is finite locally free of rank `r` has `r`
points. -/
theorem cardinalMk_eq_of_etale_over_sepClosed (K : Type u) [Field K] [IsSepClosed K]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) [Etale p] (r : ℕ)
    [h : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r] :
    Cardinal.mk Z = r := by
  have : IsFinite p := ((DCAG.Morphisms.isFiniteLocallyFree_iff_of_specTarget p).mp
    (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p r)).1
  have : IsAffine Z := isAffine_of_isAffineHom p
  let : Algebra K Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  obtain ⟨-, hrank⟩ := finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank p r
  rw [cardinalMk_eq_finrank_globalSections_of_etale p, hrank]

/-- Let `Z` be étale over a field `K`. If the base change of `Z` to a separable closure of `K` has
at most `n` points, `Z` is finite locally free of rank at most `n`. -/
theorem exists_rank_le_of_cardinalMk_baseChange_le (K : Type u) [Field K]
    (ksep : Type u) [Field ksep] [Algebra K ksep] [IsSepClosure K ksep]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) [Etale p] (n : ℕ)
    (hpts : Cardinal.mk
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p : Scheme.{u}) ≤ n) :
    ∃ r ≤ n, DCAG.Morphisms.IsFiniteLocallyFreeOfRank p r := by
  classical
  have : IsSepClosed ksep := IsSepClosure.sep_closed (k := K)
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) := inferInstance
  have hsnd : Surjective
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p) := inferInstance
  have hle : Cardinal.mk Z ≤ n := le_trans (Cardinal.mk_le_of_surjective hsnd.surj) hpts
  have : Finite Z :=
    Cardinal.lt_aleph0_iff_finite.mp (lt_of_le_of_lt hle Cardinal.natCast_lt_aleph0)
  let : Algebra K Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  have hrank : DCAG.Morphisms.IsFiniteLocallyFreeOfRank p (Module.finrank K Γ(Z, ⊤)) :=
    isFiniteLocallyFreeOfRank_of_etale_of_finite K p
  have : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p)
      (Module.finrank K Γ(Z, ⊤)) :=
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p).flip
  have hcount : Cardinal.mk
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p : Scheme.{u}) =
      Module.finrank K Γ(Z, ⊤) :=
    cardinalMk_eq_of_etale_over_sepClosed ksep
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K ksep))) p) _
  refine ⟨Module.finrank K Γ(Z, ⊤), ?_, hrank⟩
  have hcard : (Module.finrank K Γ(Z, ⊤) : Cardinal.{u}) ≤ (n : Cardinal.{u}) := by
    rwa [← hcount]
  exact_mod_cast hcard

/-- **Stacks 03WU.** For an étale morphism `f` and `n ≥ 0` the following are equivalent:
1. the degrees of the fibres of `f` are at most `n`;
2. every base change of `f` to the spectrum of a field has at most `n` points;
3. every fibre of `f` has at most `n` points after base change to a separable closure of the residue
field. -/
@[stacks 03WU]
theorem etale_boundsFiberDegrees_tfae {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (n : ℕ) :
    List.TFAE [
      BoundsFiberDegrees f (n : ℤ),
      ∀ (k : Type u) [Field k] (g : Spec (.of k) ⟶ Y),
        Cardinal.mk (pullback g f : Scheme.{u}) ≤ n,
      ∀ (y : Y) (ksep : Type u) [Field ksep] [Algebra (Y.residueField y) ksep]
        [IsSepClosure (Y.residueField y) ksep],
        Cardinal.mk
          (pullback
            (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) ksep)))
            (f.fiberToSpecResidueField y) : Scheme.{u}) ≤ n] := by
  classical
  tfae_have 1 → 2 := by
    intro h
    refine cardinalMk_pullback_le_of_degree_le f n fun k _ g ↦ ?_
    obtain ⟨r, hr, hrank⟩ := (boundsFiberDegrees_iff_field_baseChange f (n : ℤ)).mp h k g
    exact ⟨r, by exact_mod_cast hr, hrank⟩
  tfae_have 2 → 3 := by
    intro h y ksep _ _ _
    let q : Spec (.of ksep) ⟶ Spec (.of (Y.residueField y)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) ksep))
    let g : Spec (.of ksep) ⟶ Y := q ≫ Y.fromSpecResidueField y
    let e : pullback q (f.fiberToSpecResidueField y) ≅ pullback g f :=
      pullbackSymmetry q (f.fiberToSpecResidueField y) ≪≫
        pullbackLeftPullbackSndIso f (Y.fromSpecResidueField y) q ≪≫
          pullbackSymmetry f (q ≫ Y.fromSpecResidueField y)
    calc
      Cardinal.mk (pullback q (f.fiberToSpecResidueField y) : Scheme.{u}) =
          Cardinal.mk (pullback g f : Scheme.{u}) :=
        Cardinal.mk_congr e.hom.homeomorph.toEquiv
      _ ≤ n := h ksep g
  tfae_have 3 → 1 := by
    intro h y
    have : Etale (f.fiberToSpecResidueField y) :=
      inferInstanceAs (Etale (pullback.snd f (Y.fromSpecResidueField y)))
    obtain ⟨r, hr, hrank⟩ := exists_rank_le_of_cardinalMk_baseChange_le (Y.residueField y)
      (SeparableClosure (Y.residueField y)) (f.fiberToSpecResidueField y) n
      (h y (SeparableClosure (Y.residueField y)))
    exact ⟨r, by exact_mod_cast hr, hrank⟩
  tfae_finish

end AlgebraicGeometry

end
