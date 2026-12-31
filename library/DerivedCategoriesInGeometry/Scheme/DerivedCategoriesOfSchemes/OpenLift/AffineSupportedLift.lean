/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/AffineSupportedLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.SheafHomSchemeOpenComplexModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.AffineLift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.SupportedLift

/-!
# Lifting perfect objects with support from an open of an affine scheme

Let `X` be an affine scheme, `T ⊆ X` a closed subset with quasi-compact complement and `U ⊆ X` a
quasi-compact open.

## Main results

* `exists_isPerfectComplex_supported_restrict_iso_biprod_shift_of_isAffine`:
  for every perfect object `F` of `D(𝒪_U)` supported on `T ∩ U` the object `F ⊕ F[1]` is the
  restriction of a perfect complex on `X` supported on `T`.

## References

* [Stacks, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

universe u

namespace DCAG.DerivedQCoh.OpenLift

open DCAG.Cohomology.SiteModules DCAG.ExtensionByZero DCAG.Cohomology.PerfectComplexes
open _root_.DCAG.StrictlyPerfect DCAG.DerivedQCoh
open DCAG.Duality.OpenImmersion (derivedRestrict)

attribute [local instance 10000] HasDerivedCategory.standard

/-- The object of the derived category that a perfect complex represents is perfect. -/
private theorem isPerfect_Q_obj {X : Scheme.{u}}
    {P : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ}
    (hP : IsPerfectComplex P) :
    IsPerfect (X := X.toRingedSpace) (DerivedCategory.Q.obj P :
      DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- An object of `D(𝒪_X)` that is isomorphic to one supported on `T` is supported on `T`. -/
private theorem cohomologySupportedOn_of_iso_symm {X : Scheme.{u}} {T : Set X}
    {E E' : DerivedCategory X.Modules} (e : E' ≅ E)
    (h : CohomologySupportedOn X.ringCatSheaf T E) :
    CohomologySupportedOn X.ringCatSheaf T E' :=
  h.of_iso e.symm

/-- The quasi-compact open complement of a closed subset `T` of an affine scheme `X` is the union of
finitely many principal opens `X_{φ_i}`. -/
private theorem exists_basicOpen_cover_compl (X : Scheme.{u}) [IsAffine X] {T : Set X}
    (hT : IsClosed T) (hTc : IsCompact Tᶜ) :
    ∃ (r : ℕ) (φ : Fin r → Γ(X, ⊤)), ∀ x : X, x ∉ T ↔ ∃ i, x ∈ X.basicOpen (φ i) := by
  obtain ⟨S, hS, hSeq⟩ := (isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen
    (X := X) (U := Tᶜ)).mp ⟨hTc, hT.isOpen_compl⟩
  obtain ⟨r, φ, rfl⟩ := hS.fin_embedding
  refine ⟨r, φ, fun x ↦ ?_⟩
  rw [← Set.mem_compl_iff, hSeq]
  simp

/-- Let `F` be a perfect object of `D(𝒪_U)` with cohomology supported on `T ∩ U` and `φ` a global
function on `X` that vanishes on `T`. Then a positive power of `φ` annihilates `F`. -/
private theorem exists_globalScalar_pow_smul_id_eq_zero {X : Scheme.{u}} {T : Set X} (U : X.Opens)
    [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme]
    (F : DerivedCategory U.toScheme.Modules)
    (hF : IsPerfect (X := U.toScheme.toRingedSpace) F)
    (hFT : CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) F)
    (φ : Γ(X, ⊤)) (hφ : ∀ x ∈ X.basicOpen φ, x ∉ T) :
    ∃ n : ℕ, globalScalar U.toScheme.ringCatSheaf (U.ι.appTop (φ ^ (n + 1))) • 𝟙 F = 0 := by
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_isPerfect_of_cohomologySupportedOn
    (X := U.toScheme) (U.ι.appTop φ) F F
    (PerfectApproximation.isQuasicoherent_homology_of_isPerfect U.toScheme F hF) hF
    (cohomologySupportedOn_mono_standard (fun y hy ↦ by
      rw [Scheme.zeroLocus_singleton, ← Scheme.preimage_basicOpen_top]
      exact fun hy' ↦ hφ y.1 hy' hy) hFT) (𝟙 F)
  have e : globalScalar U.toScheme.ringCatSheaf (U.ι.appTop (φ ^ (n + 1))) =
      globalScalar U.toScheme.ringCatSheaf (U.ι.appTop φ) *
        globalScalar U.toScheme.ringCatSheaf (U.ι.appTop φ) ^ n :=
    (congrArg (globalScalar U.toScheme.ringCatSheaf)
      (map_pow (ConcreteCategory.hom U.ι.appTop) φ (n + 1))).trans
      ((globalScalar_pow _ _ _).trans (pow_succ' _ _))
  exact ⟨n, by rw [e, mul_smul, hn, smul_zero]⟩

/-- Let `X`, `T`, `U` and `F` be as in
`exists_isPerfectComplex_supported_restrict_iso_biprod_shift_of_isAffine`. Then there is a perfect
object of `D(𝒪_X)` with cohomology supported on `T` whose restriction to `U` has `F` as a direct
summand. -/
private theorem exists_isPerfect_supported_restrict_iso_biprod
    (X : Scheme.{u}) [IsAffine X]
    (T : Set X) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (F : DerivedCategory U.toScheme.Modules)
    (hF : IsPerfect (X := U.toScheme.toRingedSpace) F)
    (hFT : CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) F) :
    ∃ (E : DerivedCategory X.Modules) (G : DerivedCategory U.toScheme.Modules)
      (_ : G ⊞ F ≅ (derivedRestrict U.ι).obj E),
      IsPerfect (X := X.toRingedSpace) E ∧ CohomologySupportedOn X.ringCatSheaf T E := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU
  have : QuasiSeparatedSpace U.toScheme := U.ι.isOpenEmbedding.quasiSeparatedSpace
  obtain ⟨r, φ, hφ⟩ := exists_basicOpen_cover_compl X hT hTc
  choose n hn using fun i ↦ exists_globalScalar_pow_smul_id_eq_zero U F hF hFT (φ i)
    fun x hx ↦ (hφ x).mpr ⟨i, hx⟩
  obtain ⟨P₀, hP₀, ⟨e₀⟩⟩ :=
    exists_isPerfectComplex_restrict_iso_biprod_shift_of_isAffine X U hU F hF
  let e₁ : F ⊞ F⟦(1 : ℤ)⟧ ≅ (derivedRestrict U.ι).obj (DerivedCategory.Q.obj P₀) := e₀ ≪≫
    (AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso _ U P₀).symm ≪≫
    (AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor X U).app _
  obtain ⟨E, G, b, hE, hEk⟩ := CategoryTheory.Pretriangulated.exists_coneTower_restrict_iso_biprod
    (derivedRestrict U.ι) (fun i ↦ globalScalar X.ringCatSheaf (φ i ^ (n i + 1)))
    (fun i ↦ globalScalar U.toScheme.ringCatSheaf (U.ι.appTop (φ i ^ (n i + 1))))
    (fun i _ _ g ↦ derivedRestrict_map_globalScalar_smul U.ι _ g)
    (fun K ↦ IsPerfect (X := X.toRingedSpace) K)
    (fun T' hT' h₁ h₂ ↦ isPerfect_obj₃_of_distinguished_modules X T' hT' h₁ h₂)
    _ (isPerfect_Q_obj hP₀) F (F⟦(1 : ℤ)⟧) (biprod.braiding _ _ ≪≫ e₁) fun i ↦
      CategoryTheory.Pretriangulated.smul_id_eq_zero_of_iso _ e₁
        (CategoryTheory.Pretriangulated.smul_id_biprod_eq_zero _ (hn i) (by
          rw [← (shiftFunctor (DerivedCategory U.toScheme.Modules) (1 : ℤ)).map_id,
            ← Functor.map_smul, hn i, Functor.map_zero]))
  refine ⟨E, G, b, hE, fun j x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := (hφ x).mp hx
  obtain ⟨k, hk⟩ := hEk i
  refine cohomologySupportedOn_compl_basicOpen_of_pow_smul_id _ E k hk j x ?_
  rw [Scheme.basicOpen_pow (X := X) (f := φ i) (Nat.succ_pos (n i))]
  exact fun h ↦ h hi

/-- Let `X` be an affine scheme, `T ⊆ X` a closed subset with quasi-compact complement and `U ⊆ X` a
quasi-compact open. For every perfect object `F` of `D(𝒪_U)` with cohomology supported on `T ∩ U`
there is a perfect complex of `𝒪_X`-modules with cohomology supported on `T` whose restriction to
`U` represents `F ⊕ F[1]`. -/
@[stacks 08EK]
theorem exists_isPerfectComplex_supported_restrict_iso_biprod_shift_of_isAffine
    (X : Scheme.{u}) [IsAffine X]
    (T : Set X) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (U : X.Opens) (hU : IsCompact (U : Set X))
    (F : DerivedCategory U.toScheme.Modules)
    (hF : IsPerfect (X := U.toScheme.toRingedSpace) F)
    (hFT : CohomologySupportedOn U.toScheme.ringCatSheaf (Subtype.val ⁻¹' T) F) :
    ∃ P : CochainComplex (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace) ℤ,
      IsPerfectComplex P ∧
      CohomologySupportedOn X.ringCatSheaf T (DerivedCategory.Q.obj P) ∧
      Nonempty ((F ⊞ F⟦(1 : ℤ)⟧) ≅ DerivedCategory.Q.obj
        (((AlgebraicGeometry.RingedSpace.restrictModules.{u, u} X.toRingedSpace
          U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  let R := AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U
  obtain ⟨E, G, b, hE, hET⟩ :=
    exists_isPerfect_supported_restrict_iso_biprod X T hT hTc U hU F hF hFT
  let b' : G ⊞ F ≅ R.obj E := b ≪≫
    ((AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor X U).app E).symm
  obtain ⟨E₁, γ, a, hE₁, ⟨I, ⟨eI⟩⟩, hα⟩ :=
    exists_isPerfect_derivedTensor_restrict_eq_biprod_map_id_zero_of_isAffine X U hU E hE G F b'
  have hE₁T : CohomologySupportedOn X.ringCatSheaf T E₁ :=
    (DCAG.SheafOfModules.cohomologySupportedOn_derivedTensor_left X.sheaf T E I
      hET).of_iso eI.symm
  let γ' : (E₁ : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) ⟶
      (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u, u} X.toRingedSpace)) := γ
  obtain ⟨Z, g, h, hTr⟩ := distinguished_cocone_triangle γ'
  obtain ⟨P, hP, ⟨iP⟩⟩ :=
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished _ hTr hE₁ hE
  have hZT : CohomologySupportedOn X.ringCatSheaf T Z :=
    cohomologySupportedOn_obj₃_of_distinguished _ T _ hTr hE₁T hET
  obtain ⟨eZ⟩ : Nonempty ((F ⊞ F⟦(1 : ℤ)⟧) ≅ R.obj Z) :=
    nonempty_iso_biprod_shift_of_map_eq_biprod_map_id_zero R γ' g h hTr a b' hα
  exact ⟨P, hP, cohomologySupportedOn_of_iso_symm iP hZT, ⟨eZ ≪≫ (R.mapIso iP).symm ≪≫
    AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso X.toRingedSpace U P⟩⟩

end DCAG.DerivedQCoh.OpenLift
