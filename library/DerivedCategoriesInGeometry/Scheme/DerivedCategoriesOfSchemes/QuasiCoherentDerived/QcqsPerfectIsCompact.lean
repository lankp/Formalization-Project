/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/QuasiCoherentDerived/QcqsPerfectIsCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings,
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.CompactAndPerfectLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts

/-!
# Perfect objects of `D_QCoh(𝒪_X)` are compact

Let `X` be a quasi-compact and quasi-separated scheme.  An object of `D_QCoh(𝒪_X)` that is perfect
in `D(𝒪_X)` is compact in `D_QCoh(𝒪_X)`, for direct sums indexed by types of the universe of `X`:
one implication of [Stacks, Tag 09M1].  The derived categories are the locally small ones.

## Main results

* `DCAG.DerivedQCoh.isPerfect_derivedRestrict_of_isOpenImmersion_of_model`: restriction along an
  open immersion preserves perfect objects, for every choice of the derived categories.
* `DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect`: perfect objects of `D_QCoh(𝒪_X)` are
  compact.

## References

* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
-/

-- The locally small models of derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DCAG.Duality.OpenImmersion (derivedRestrict)

universe u

/-! ### Restriction of perfect objects along an open immersion -/

namespace DCAG.DerivedQCoh

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- If a complex of `𝒪_X`-modules is perfect in the standard derived category, so is its restriction
along an open immersion. -/
private theorem isPerfect_q_restrictComplex_of_isOpenImmersion {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (E : CochainComplex X.Modules ℤ)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace)
      (DerivedCategory.Q.obj E)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := U.toRingedSpace)
      (DerivedCategory.Q.obj
        (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj E)) :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso.{u, u + 1}
    ((Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.app E)
    (AlgebraicGeometry.ComplexAndDivisorSituation.isPerfect_restrictFunctor_mapDerivedCategory
      j hE)

end Standard

section AnyModel

universe w

/-- **Restriction along an open immersion preserves perfect objects**, for every choice of the
derived categories.  See also [SGA 6, I, 4.18]. -/
theorem isPerfect_derivedRestrict_of_isOpenImmersion_of_model {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [hX : HasDerivedCategory.{w} X.Modules]
    [hU : HasDerivedCategory.{w} U.Modules] (K : DerivedCategory X.Modules)
    (hK : @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace hX K) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect U.toRingedSpace hU
      ((derivedRestrict j).obj K) := by
  obtain ⟨E, ⟨eE⟩⟩ : ∃ E : CochainComplex X.Modules ℤ,
      Nonempty ((@DerivedCategory.Q X.Modules _ _ hX).obj E ≅ K) :=
    ⟨DerivedCategory.Q.objPreimage K, ⟨DerivedCategory.Q.objObjPreimageIso K⟩⟩
  have eR : (@DerivedCategory.Q U.Modules _ _ hU).obj
        (((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) ≅
      (derivedRestrict j).obj K :=
    ((Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.app E).symm ≪≫
      (derivedRestrict j).mapIso eE
  exact (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model _ hU (Iso.refl _) eR).1
    (isPerfect_q_restrictComplex_of_isOpenImmersion j E
      ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model hX _ eE (Iso.refl _)).1 hK))

end AnyModel

end DCAG.DerivedQCoh

/-! ### Induction on the number of affine opens -/

namespace DCAG.Duality.QcqsPerfect

open DCAG.Duality.OpenImmersion DCAG.Duality.QcqsGeneration

/-- The restriction of a perfect object of `D_QCoh(𝒪_X)` along an open immersion is perfect. -/
theorem isPerfect_obj_restrictedDerivedRestrict {X U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (K : DCAG.Duality.quasiCoherentDerivedCategory X)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := U.toRingedSpace)
      ((restrictedDerivedRestrict j).obj K).obj :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
    ((restrictedDerivedRestrictCompιIso j).app K).symm
    (DCAG.DerivedQCoh.isPerfect_derivedRestrict_of_isOpenImmersion_of_model j K.obj hK)

open DCAG.Koszul.Truncation

/-- Compactness is local for a cover by `U` and `Spec A` whose overlap is an open `W` of `Spec A`
equal to `D(f₁) ∪ … ∪ D(f_r)`. -/
private theorem isCompactObject_of_eq_openComplement {Y : Scheme.{u}} [QuasiSeparatedSpace Y]
    [CompactSpace Y] {U : Scheme.{u}} [CompactSpace U] (jU : U ⟶ Y) [IsOpenImmersion jU]
    {A : Type u} [CommRing A] (jV : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion jV]
    {r : ℕ} (f : Fin r → A) {W : (Spec (CommRingCat.of A)).Opens} (hW : W = openComplement f)
    (iU : W.toScheme ⟶ U) [IsOpenImmersion iU] (hsq : IsPullback iU W.ι jU jV)
    (hcov : ∀ y : Y, (∃ x, jU x = y) ∨ (∃ x, jV x = y))
    (K : DCAG.Duality.quasiCoherentDerivedCategory Y)
    (hKU : IsCompactObject.{u} ((restrictedDerivedRestrict jU).obj K))
    (hKV : IsCompactObject.{u} ((restrictedDerivedRestrict jV).obj K)) :
    IsCompactObject.{u} K := by
  subst hW
  exact isCompactObject_of_isCompactObject_restrictedDerivedRestrict jU jV f iU hsq hcov K hKU hKV

/-- Let `Y` be a quasi-compact quasi-separated scheme covered by a quasi-compact open `U` and the
image of an open immersion `Spec A ⟶ Y`.  If the perfect objects of `D_QCoh(𝒪_U)` are compact, so
are those of `D_QCoh(𝒪_Y)`. -/
theorem isCompactObject_of_isPerfect_of_cover {Y : Scheme.{u}} [QuasiSeparatedSpace Y]
    [CompactSpace Y] (U : Y.Opens) (hUc : IsCompact (U : Set Y)) {A : Type u} [CommRing A]
    (jV : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion jV]
    (hcov : ∀ y : Y, y ∈ U ∨ (∃ x, jV x = y))
    (hU : ∀ L : DCAG.Duality.quasiCoherentDerivedCategory U.toScheme,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := U.toScheme.toRingedSpace) L.obj →
        IsCompactObject.{u} L)
    (K : DCAG.Duality.quasiCoherentDerivedCategory Y)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K.obj) :
    IsCompactObject.{u} K := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hUc
  obtain ⟨r, f, hW⟩ := exists_preimage_eq_openComplement jV U hUc
  exact isCompactObject_of_eq_openComplement U.ι jV f hW (jV ∣_ U)
    (isPullback_morphismRestrict jV U) (fun y ↦ (hcov y).imp (fun hy ↦ ⟨⟨y, hy⟩, rfl⟩) id) K
    (hU _ (isPerfect_obj_restrictedDerivedRestrict U.ι K hK))
    ((AlgebraicGeometry.isCompactObject_iff_isPerfect_spec_of_model (CommRingCat.of A) _).2
      (isPerfect_obj_restrictedDerivedRestrict jV K hK))

/-- On a quasi-separated scheme `Y` covered by `n` affine opens, perfect objects of `D_QCoh(𝒪_Y)`
are compact. -/
theorem isCompactObject_of_isPerfect_of_affineCover : ∀ (n : ℕ) (Y : Scheme.{u})
    [QuasiSeparatedSpace Y] (V : Fin n → Y.Opens), (∀ i, IsAffineOpen (V i)) →
    (⨆ i, V i) = ⊤ → ∀ K : DCAG.Duality.quasiCoherentDerivedCategory Y,
      DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace) K.obj →
        IsCompactObject.{u} K
  | 0, Y, _, V, _, hcov, K, _ => by
      have : IsEmpty Y := ⟨fun y ↦ by simpa using (hcov ▸ trivial : y ∈ ⨆ i, V i)⟩
      have h0 : IsZero K.obj :=
        @DCAG.Duality.QcqsGeneration.isZero_of_isZero_derivedRestrict Y K.obj Empty
          (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
          (fun y ↦ (IsEmpty.false y).elim) (fun i ↦ i.elim)
      exact isCompactObject_of_iso
        (CategoryTheory.ObjectProperty.isZero_fullSubcategory_of_isZero_obj h0).isoZero
        isCompactObject_zero'
  | n + 1, Y, _, V, hV, hcov, K, hK => by
      have : CompactSpace Y := ⟨by
        rw [← TopologicalSpace.Opens.coe_top, ← hcov, TopologicalSpace.Opens.coe_iSup]
        exact isCompact_iUnion fun i ↦ (hV i).isCompact⟩
      let U : Y.Opens := ⨆ i : Fin n, V i.castSucc
      have hUc : IsCompact (U : Set Y) := by
        rw [TopologicalSpace.Opens.coe_iSup]
        exact isCompact_iUnion fun i ↦ (hV i.castSucc).isCompact
      have : QuasiSeparatedSpace U.toScheme := U.ι.isOpenEmbedding.quasiSeparatedSpace
      obtain ⟨hVU, hU⟩ := isAffineOpen_preimage_ι_and_iSup_eq_top (fun i : Fin n ↦ V i.castSucc)
        fun i ↦ hV i.castSucc
      exact isCompactObject_of_isPerfect_of_cover U hUc (A := Γ(Y, V (Fin.last n)))
        (hV (Fin.last n)).fromSpec (mem_iSup_castSucc_or_exists_fromSpec V hV hcov)
        (isCompactObject_of_isPerfect_of_affineCover n U.toScheme _ hVU hU) K hK

/-! ### Perfect objects are compact -/

/-- **Perfect objects are compact** ([Stacks, Tag 09M1], one implication): for a quasi-compact and
quasi-separated scheme `X`, an object of `D_QCoh(𝒪_X)` that is perfect in `D(𝒪_X)` is compact, for
direct sums indexed by types of the universe of `X`. -/
@[stacks 09M1 "perfect implies compact"]
theorem isCompactObject_of_isPerfect (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (K : DCAG.Duality.quasiCoherentDerivedCategory X)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    IsCompactObject.{u} K := by
  obtain ⟨n, V, hV, hX⟩ := exists_fin_affine_cover_of_isCompact (⊤ : X.Opens) isCompact_univ
  exact isCompactObject_of_isPerfect_of_affineCover n X V hV hX K hK

end DCAG.Duality.QcqsPerfect

end
