/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.KernelOnTwists

/-!
# The cohomology of the stages of the image system

Let `X` be a proper scheme over a field `k` with an ample invertible module and a resolution of the
diagonal, `Y` a `k`-scheme of finite type, and `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear exact
fully faithful functor which sends perfect complexes concentrated in degree `0` to complexes in
degrees `a, …, b`. Then the `m`-th stage `Kₘ[m]` of the image system, for large `m`, has cohomology
only in the degrees `a - m, …, b - m` and `a, …, b`.

## Main results

* `AlgebraicGeometry.DiagonalResolution.boundedCoherentDerived_transformedPostnikov`: the stages are
  in `D^b_coh(X ×_k Y)`.
* `AlgebraicGeometry.exists_forall_isZero_homology_transformedPostnikov`: the range of the
  cohomology.

## References

* [Bal09, Lemma 7.7]
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Ample
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [IsProper A.hom]
  (R : DiagonalResolution A.hom) (B : Over (Spec (.of k)))
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.CommShift ℤ]
  [F.IsTriangulated] (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)

/-- The stages `Kₘ[m]` of the image system are in `D^b_coh(X ×_k Y)`. -/
theorem DiagonalResolution.boundedCoherentDerived_transformedPostnikov
    [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] (hFF : F.FullyFaithful) (m : ℕ) :
    boundedCoherentDerived (pullback A.hom B.hom)
      (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧) := by
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : IsLocallyNoetherian (pullback A.hom B.hom) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom B.hom)
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : CompactSpace (pullback A.hom B.hom : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd A.hom B.hom)
  have : IsNoetherian (pullback A.hom B.hom) := ⟨⟩
  have hP (n : ℕ) : IsPerfect (X := (pullback A.hom B.hom).toRingedSpace)
      (AlgebraicGeometry.transformedTerm A B R F R.isPerfect_single_right n) :=
    isPerfect_derivedTensor _ _ (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u} _ _
      (R.leftPerfect n).property) (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u} _
        _ (F.obj (rightPerfect A R R.isPerfect_single_right n)).property)
  have h := (R.transformedPostnikov B F hF hFF).prop_obj
    (fun N : DerivedCategory (pullback A.hom B.hom).Modules ↦
      IsPerfect (X := (pullback A.hom B.hom).toRingedSpace) N)
    (fun e h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
      (X := (pullback A.hom B.hom).toRingedSpace) e h) hP m
  exact DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect
    (pullback A.hom B.hom) _ (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift
      (X := (pullback A.hom B.hom).toRingedSpace) h (m : ℤ))

variable {F} in
omit [IsProper A.hom] [F.IsTriangulated] in
/-- If `F` sends perfect complexes in degree `0` to complexes in degrees `a, …, b`, it sends perfect
complexes in degree `-m` to complexes in degrees `a - m, …, b - m`. -/
theorem isGE_and_isLE_obj_of_isLE_of_isGE {a b : ℤ} (hb : ∀ P : PerfectDerivedCategory A.left,
    P.obj.IsGE 0 → P.obj.IsLE 0 → (F.obj P).obj.IsGE a ∧ (F.obj P).obj.IsLE b)
    (S : PerfectDerivedCategory A.left) (m : ℤ) (hLE : S.obj.IsLE (-m)) (hGE : S.obj.IsGE (-m)) :
    (F.obj S).obj.IsGE (a - m) ∧ (F.obj S).obj.IsLE (b - m) := by
  let ιA := ObjectProperty.ι fun K : DerivedCategory A.left.Modules ↦
    IsPerfect (X := A.left.toRingedSpace) K
  let ιB := ObjectProperty.ι fun K : DerivedCategory B.left.Modules ↦
    IsPerfect (X := B.left.toRingedSpace) K
  have h₁ : (S.obj⟦-m⟧).IsLE 0 := DerivedCategory.TStructure.t.isLE_shift _ (-m) (-m) 0 (by lia)
  have h₂ : (S.obj⟦-m⟧).IsGE 0 := DerivedCategory.TStructure.t.isGE_shift _ (-m) (-m) 0 (by lia)
  let eA : S.obj⟦-m⟧ ≅ (S⟦-m⟧).obj := ((ιA.commShiftIso (-m)).app S).symm
  let eB : (F.obj (S⟦-m⟧)).obj ≅ (F.obj S).obj⟦-m⟧ := ((F ⋙ ιB).commShiftIso (-m)).app S
  obtain ⟨h₃, h₃'⟩ := hb (S⟦-m⟧) (DerivedCategory.TStructure.t.isGE_of_iso eA 0)
    (DerivedCategory.TStructure.t.isLE_of_iso eA 0)
  have h₄ : ((F.obj S).obj⟦-m⟧).IsGE a := DerivedCategory.TStructure.t.isGE_of_iso eB a
  have h₅ : ((F.obj S).obj⟦-m⟧).IsLE b := DerivedCategory.TStructure.t.isLE_of_iso eB b
  exact ⟨DerivedCategory.TStructure.t.isGE_of_shift _ (a - m) (-m) a (by lia),
    DerivedCategory.TStructure.t.isLE_of_shift _ (b - m) (-m) b (by lia)⟩

/-- An object of `D(𝒪_W)` in degrees `a, …, b` has no cohomology in other degrees. -/
theorem isZero_homology_of_notMem_Icc {W : Scheme.{u}} (K : DerivedCategory W.Modules) (a b : ℤ)
    (hGE : K.IsGE a) (hLE : K.IsLE b) (i : ℤ) (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj K) := by
  rcases not_and_or.1 hi with h | h
  · exact K.isZero_of_isGE a i (not_le.1 h)
  · exact K.isZero_of_isLE b i (not_le.1 h)

/-- **[Bal09, Lemma 7.7].** Let `F` send perfect complexes in degree `0` to complexes in degrees
`a, …, b`. For large `m`, the stage `Kₘ[m]` of the image system has cohomology only in the degrees
`a - m, …, b - m` and `a, …, b`.

Source statement: "Assume that $F(G)$ is concentrated in $[k_0,0]$ for any locally-free coherent
sheaf, $G$. $H^p(E'_m)=0$ unless $p\in[m+k_0,m]\cup[k_0,0]$."  There `m` is negative, `E'_m` is the
stage and `X` is quasi-projective; here `X` is projective and the bounds `a`, `b` are arbitrary. -/
@[paper Bal09 "7.7" "projective source"]
theorem exists_forall_isZero_homology_transformedPostnikov (L : A.left.Modules)
    [IsInvertibleModule A.left L] (hL : IsAmple A.left L) [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] (hFF : F.FullyFaithful) {a b : ℤ}
    (hb : ∀ P : PerfectDerivedCategory A.left, P.obj.IsGE 0 → P.obj.IsLE 0 →
      (F.obj P).obj.IsGE a ∧ (F.obj P).obj.IsLE b) :
    ∃ d : ℕ, ∀ m : ℕ, d ≤ m → ∀ i : ℤ, i ∉ Set.Icc (a - m) (b - m) → i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (pullback A.hom B.hom).Modules i).obj
        (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧)) := by
  obtain ⟨d, hd⟩ := exists_forall_iso_twistPerfect R L B F hF hL hFF
  refine ⟨d, fun m hm i hi hi' ↦ ?_⟩
  obtain ⟨p, -, N₁, h₁⟩ := hd m hm
  obtain ⟨N₂, h₂⟩ := exists_isZero_homology_fourierMukai_tensorPowModule_iff A.hom B.hom L hL _
    (R.boundedCoherentDerived_transformedPostnikov B F hF hFF m)
  obtain ⟨⟨S, j, hS₁, hS₂, hT⟩, -, -, γ, -⟩ := h₁ (max N₁ N₂) (le_max_left _ _)
  refine (h₂ _ (le_max_right _ _) i).1 (IsZero.of_iso ?_
    ((DerivedCategory.homologyFunctor B.left.Modules i).mapIso γ.symm))
  have hT' := (F ⋙ ObjectProperty.ι _).map_distinguished _ hT
  refine (DerivedCategory.HomologySequence.exact₂ _ hT' i).isZero_of_both_isZero ?_ ?_
  · obtain ⟨h, h'⟩ := isGE_and_isLE_obj_of_isLE_of_isGE B hb S m hS₁ hS₂
    exact isZero_homology_of_notMem_Icc (F.obj S).obj _ _ h h' i hi
  · obtain ⟨h, h'⟩ := hb (twistPerfect L (max N₁ N₂ : ℕ)) (inferInstanceAs
      (((DerivedCategory.singleFunctor A.left.Modules 0).obj _).IsGE 0)) (inferInstanceAs
      (((DerivedCategory.singleFunctor A.left.Modules 0).obj _).IsLE 0))
    exact isZero_homology_of_notMem_Icc (F.obj (twistPerfect L (max N₁ N₂ : ℕ))).obj _ _ h h' i hi'

end AlgebraicGeometry
