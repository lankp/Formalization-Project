/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.SingleKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxTransform
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeAmple.TwistedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DerivedTensorSymmetry
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.FlatSingleIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProjectiveSpace.BeilinsonResolution
public import Preliminaries.DerivedCategories.BoundedWindows
public import Preliminaries.DerivedCategories.ExactFunctorBoundedOperations
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation

/-!
# Coherent sheaves on projective space from finitely many twists

Let `k` be a field. Every coherent sheaf on `ℙⁿ_k`, placed in degree zero, is a direct summand of
an `n`-fold extension of finite direct sums of the objects `𝒪(-a)[i]` with `0 ≤ a ≤ n` and `i` in a
range that does not depend on the sheaf. This is Beilinson's resolution of the diagonal
`0 → Ωⁿ(n) ⊠ 𝒪(-n) → ⋯ → 𝒪 ⊠ 𝒪 → 𝒪_Δ → 0`, tensored with the pullback of the sheaf along one
projection and pushed forward along the other.

## Main definitions

* `AlgebraicGeometry.twistFamily`: the objects `𝒪, 𝒪(-1), …, 𝒪(-n)`.

## Main results

* `AlgebraicGeometry.exists_forall_coherent_mem_twistTower`: the statement above.

## References

* [Bal09, Section 6 and proof of Lemma 7.2]
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (k : Type u) [Field k] (n : ℕ)

/-- The objects `𝒪, 𝒪(-1), …, 𝒪(-n)` of `D(𝒪_{ℙⁿ_k})`, placed in degree zero, up to
isomorphism. -/
def twistFamily :
    ObjectProperty (DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules) :=
  fun Z ↦ ∃ a : ℕ, a ≤ n ∧ Nonempty (Z ≅ twistSingle k n (-(a : ℤ)))

/-- Each twist on `ℙⁿ_k` is finite locally free. -/
theorem isFiniteLocallyFree_twistOver (d : ℤ) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := (projectiveSpaceOver n (Spec (.of k))).ringCatSheaf) (twistOver n (Spec (.of k)) d) :=
  have h := DCAG.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
    (projectiveSpaceOver n (Spec (.of k))) (twistOver n (Spec (.of k)) d)
  SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (r := 1) (hM := h)

/-- For a proper morphism `f : X ⟶ Spec k` there is a `t` such that, for `ℰ` finite locally free
and `ℱ` coherent, `H^i(Rf_*(ℰ ⊗ ℱ)) = 0` unless `0 ≤ i ≤ t`. -/
theorem exists_forall_isZero_homology_derivedPushforward_tensor {k : Type u} [Field k] {X :
    Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ t : ℕ, ∀ E F : X.Modules,
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E → F.IsCoherent →
      ∀ i : ℤ, i < 0 ∨ (t : ℤ) < i →
        IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
          ((derivedPushforward f).obj
            (((derivedTensor X).flip.obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj E)))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨N, hN⟩ := exists_isZero_homology_derivedPushforward f
  refine ⟨N.toNat, fun E F hE hF i hi ↦ ?_⟩
  let K := ((derivedTensor X).flip.obj ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj E)
  let e := derivedTensorSymmIso X.toRingedSpace.sheaf
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)
      ((DerivedCategory.singleFunctor X.Modules 0).obj F) ≪≫
    dtenSingleIsoOfIsFlat F E
      (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree E hE)
  have h₀ : K.IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso e.symm 0
  have h₁ : K.IsLE 0 := DerivedCategory.TStructure.t.isLE_of_iso e.symm 0
  rcases hi with hi | hi
  · have := DCAG.AlgebraicGeometry.ProperSupportCoherent.isGE_derivedPushforward f K 0 h₀
    exact (DerivedCategory.isGE_iff _ 0).1 this i hi
  · refine hN K (fun j ↦ ?_) 0 h₁ i (by lia)
    have := (bounded_and_isCoherent_homology_tensorSingle f E hE _
      ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
      (TorFormula.isCoherent_homology_singleFunctor_obj _ F hF)).2.2 j
    exact SheafOfModules.isQuasicoherent_of_isCoherent _

/-- A complex of modules in degrees `-n, …, 0` whose term in degree `-j` is isomorphic to `T_j` is,
in the derived category, a direct summand of an `n`-fold extension of finite direct sums of the
`T_j[i]` with `0 ≤ j ≤ n` and `0 ≤ i ≤ n`. -/
theorem retractClosure_Q_obj_of_nonempty_iso_X {Y : Scheme.{u}} {n : ℕ}
    (L : CochainComplex Y.Modules ℤ) [L.IsStrictlyGE (-(n : ℤ))] [L.IsStrictlyLE 0]
    (T : ℕ → Y.Modules) (hX : ∀ j ≤ n, Nonempty (L.X (-(j : ℤ)) ≅ T j)) :
    ((⨆ i ∈ Set.Icc (-(n : ℤ)) 0, (ObjectProperty.isoClosure fun M ↦
        ∃ j ≤ n, Nonempty (M ≅ (DerivedCategory.singleFunctor Y.Modules 0).obj (T j))).shift i
      ).binaryProductsClosure.extensionProductIter n).retractClosure (DerivedCategory.Q.obj L) := by
  let B : ObjectProperty Y.Modules := fun M ↦ ∃ j ≤ n, Nonempty (M ≅ T j)
  have h₁ :=
    (DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
    B (a := -(n : ℤ)) (b := 0) (by lia)).2 L fun i hi ↦ by
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by have := hi.2; lia⟩
      exact le_retractClosure _ _ (le_limitsClosure _ _ _ ⟨j, by have := hi.1; lia,
        hX j (by have := hi.1; lia)⟩)
  rw [show ((0 : ℤ) - -(n : ℤ)).toNat = n by lia] at h₁
  refine monotone_retractClosure (monotone_extensionProductIter
    (limitsClosure_monotone _ (iSup₂_le fun i hi ↦ le_trans ?_ (le_iSup₂_of_le i hi le_rfl))) _)
    _ h₁
  rintro Z ⟨M, ⟨j, hj, ⟨eM⟩⟩, ⟨eZ⟩⟩
  exact ⟨_, ⟨j, hj, ⟨Iso.refl _⟩⟩, ⟨(shiftFunctor (DerivedCategory Y.Modules) i).mapIso eZ.symm ≪≫
    ((DerivedCategory.singleFunctors Y.Modules).shiftIso i 0 i (by lia)).app M ≪≫
    (DerivedCategory.singleFunctor Y.Modules 0).mapIso eM⟩⟩

/-- Let `𝒢` be finite locally free and `ℱ` coherent on `ℙⁿ_k`, with `H^i(Rp_*(𝒢 ⊗ ℱ)) = 0` unless
`0 ≤ i ≤ t`. For `j ≤ n` the transform of `ℱ` by the kernel `𝒢 ⊠ 𝒪(-j)` is a direct summand of a
finite direct sum of the `𝒪(-a)[i]` with `0 ≤ a ≤ n` and `-t ≤ i ≤ 0`. -/
theorem kernelIntegralTransform_externalTensorProduct_twistOver_mem {j : ℕ} (hj : j ≤ n)
    {G F : (projectiveSpaceOver n (Spec (.of k))).Modules}
    (hG : SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := (projectiveSpaceOver n (Spec (.of k))).ringCatSheaf) G) (hF : F.IsCoherent) (t : ℕ)
    (ht : ∀ i : ℤ, i < 0 ∨ (t : ℤ) < i →
      IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
        ((derivedPushforward (projectiveSpaceStructure k n)).obj
          (((derivedTensor _).flip.obj ((DerivedCategory.singleFunctor _ 0).obj F)).obj
            ((DerivedCategory.singleFunctor _ 0).obj G))))) :
    ((⨆ i ∈ Set.Icc (0 : ℤ) (t : ℤ), (twistFamily k n).isoClosure.shift i
      ).binaryProductsClosure).retractClosure
        ((kernelIntegralTransform (projectiveSpaceStructure k n) (projectiveSpaceStructure k n)
          ((DerivedCategory.singleFunctor _ 0).obj F)).obj
            ((DerivedCategory.singleFunctor (projectiveSpaceSquare k n).Modules 0).obj
              (externalTensorProduct (projectiveSpaceStructure k n) (projectiveSpaceStructure k n) G
                (twistOver n (Spec (.of k)) (-(j : ℤ)))))) := by
  have : IsProper (projectiveSpaceStructure k n) := inferInstance
  have : Flat (projectiveSpaceStructure k n) := inferInstance
  refine monotone_retractClosure (limitsClosure_monotone _ (iSup₂_mono fun i _ W hW ↦ ?_)) _
    (kernelIntegralTransform_box_mem_shiftSums (projectiveSpaceStructure k n) G _ hG
      (isFiniteLocallyFree_twistOver k n _) ((DerivedCategory.singleFunctor _ 0).obj F)
      ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
      (TorFormula.isCoherent_homology_singleFunctor_obj _ F hF) 0 t (by lia) ht)
  obtain ⟨W', hW', ⟨e'⟩⟩ := hW
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hW'
  exact ⟨_, ⟨j, hj, ⟨Iso.refl _⟩⟩, ⟨e'⟩⟩

/-- Let `K ∈ D(ℙⁿ_k)`. If the transform of `K` by every kernel in `B` is a direct summand of a
finite direct sum of the `𝒪(-a)[i]` with `-t ≤ i ≤ 0`, then its transform by a direct summand of an
`n`-fold extension of finite direct sums of shifts by `0, …, n` of objects of `B` is a direct
summand of an `n`-fold extension of finite direct sums of the `𝒪(-a)[i]` with `-t ≤ i ≤ n`. -/
theorem retractClosure_extensionProductIter_kernelIntegralTransform_obj
    (K : DerivedCategory (projectiveSpaceOver n (Spec (.of k))).Modules) (t : ℕ)
    {B : ObjectProperty (DerivedCategory (projectiveSpaceSquare k n).Modules)}
    (hB : ∀ ⦃Z⦄, B Z → ((⨆ i ∈ Set.Icc (0 : ℤ) (t : ℤ), (twistFamily k n).isoClosure.shift
      i).binaryProductsClosure).retractClosure ((kernelIntegralTransform
        (projectiveSpaceStructure k n) (projectiveSpaceStructure k n) K).obj Z))
    {M : DerivedCategory (projectiveSpaceSquare k n).Modules}
    (hM : ((⨆ i ∈ Set.Icc (-(n : ℤ)) 0, B.isoClosure.shift
      i).binaryProductsClosure.extensionProductIter n).retractClosure M) :
    ((⨆ i ∈ Set.Icc (-(n : ℤ)) (t : ℤ), (twistFamily k n).isoClosure.shift i
      ).binaryProductsClosure.extensionProductIter n).retractClosure ((kernelIntegralTransform
        (projectiveSpaceStructure k n) (projectiveSpaceStructure k n) K).obj M) := by
  have h₁ :=
    DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le
    (kernelIntegralTransform (projectiveSpaceStructure k n) (projectiveSpaceStructure k n) K)
    hB (-(n : ℤ)) 0 n _ hM
  have h₂ :=
    DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_retractClosure_le
    (twistFamily k n) 0 t (-(n : ℤ)) 0 n _ h₁
  simpa only [zero_add, add_zero] using h₂

/-- Every coherent sheaf on `ℙⁿ_k` is, in the derived category, a direct summand of an `n`-fold
extension of finite direct sums of the `𝒪(-a)[i]` with `0 ≤ a ≤ n` and `-t ≤ i ≤ n`, where `t` does
not depend on the sheaf. -/
theorem exists_forall_coherent_mem_twistTower :
    ∃ t : ℕ, ∀ (F : (projectiveSpaceOverRing n (CommRingCat.of k)).Modules), F.IsCoherent →
      ((⨆ i ∈ Set.Icc (-(n : ℤ)) (t : ℤ), (twistFamily k n).isoClosure.shift i
        ).binaryProductsClosure.extensionProductIter n).retractClosure
          ((DerivedCategory.singleFunctor _ 0).obj F) := by
  let p := projectiveSpaceStructure k n
  have : IsProper p := inferInstance
  have : Flat p := inferInstance
  obtain ⟨t, ht⟩ := exists_forall_isZero_homology_derivedPushforward_tensor p
  obtain ⟨L, G, hge, hle, hG, hX, ⟨eL⟩⟩ := exists_beilinsonResolution k n
  refine ⟨t, fun F hF ↦ ?_⟩
  let F₀ := (DerivedCategory.singleFunctor (projectiveSpaceOver n (Spec (.of k))).Modules 0).obj F
  -- `𝒪_Δ` is an extension of shifts of the `𝒢_j ⊠ 𝒪(-j)`, whose transforms are sums of `𝒪(-j)[i]`.
  obtain ⟨W, hW, ⟨r⟩⟩ := retractClosure_extensionProductIter_kernelIntegralTransform_obj k n F₀ t
    (fun Z hZ ↦ by
      obtain ⟨j, hj, ⟨e⟩⟩ := hZ
      exact ObjectProperty.prop_of_iso _ ((kernelIntegralTransform p p F₀).mapIso e).symm
        (kernelIntegralTransform_externalTensorProduct_twistOver_mem k n hj (hG j) hF t
          (ht _ _ (hG j) hF)))
    (retractClosure_Q_obj_of_nonempty_iso_X L _ hX)
  exact ⟨W, hW, ⟨(Retract.ofIso ((kernelIntegralTransform p p F₀).mapIso eL ≪≫
    kernelIntegralTransformDiagonalIso p F₀).symm).trans r⟩⟩

end AlgebraicGeometry
