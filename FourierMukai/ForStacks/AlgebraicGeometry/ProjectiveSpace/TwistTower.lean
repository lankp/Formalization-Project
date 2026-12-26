/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.ProjectiveSpace.BeilinsonResolution
import FourierMukai.ForStacks.AlgebraicGeometry.RelativeAmple.TwistedPushforward
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.CaseIKernelVanishing
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.Orlov.ExternalTensorBox
import StacksFrontier.AlgebraicGeometry.Intersection.TorFormula.CoherentTorSheaves
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.FlatFinitePresentation
import StacksFrontier.CategoryTheory.Triangulated.BoundedWindows
import StacksFrontier.CategoryTheory.Triangulated.ExactFunctorBoundedOperations

/-!
# Coherent sheaves on projective space from finitely many twists

Let `k` be a field. Every coherent sheaf on `ℙⁿ_k`, placed in degree zero, is a direct summand of
an `n`-fold extension of finite direct sums of the objects `𝒪(-a)[i]` with `0 ≤ a ≤ n` and `i` in a
range that does not depend on the sheaf. This is Beilinson's resolution of the diagonal
`0 → 𝒪(-n) ⊠ Ωⁿ(n) → ⋯ → 𝒪 ⊠ 𝒪 → 𝒪_Δ → 0`, tensored with the pullback of the sheaf along one
projection and pushed forward along the other.

## Main definitions

* `AlgebraicGeometry.twistFamily`: the objects `𝒪, 𝒪(-1), …, 𝒪(-n)`.

## Main results

* `AlgebraicGeometry.exists_forall_coherent_mem_twistTower`: the statement above.

## References

* [Bal09, Section 6 and proof of Lemma 7.2]
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open Stacks.AlgebraicGeometry.BeilinsonCoherentCharacterization
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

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
  have h := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
    (projectiveSpaceOver n (Spec (.of k))) (twistOver n (Spec (.of k)) d)
  SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (r := 1) (hM := h)

/-- For a proper morphism `f : X ⟶ Spec k` there is a `t` such that, for `ℰ` finite locally free
and `ℱ` coherent, `H^i(Rf_*(ℰ ⊗ ℱ)) = 0` unless `0 ≤ i ≤ t`. -/
theorem exists_forall_isZero_homology_dpush_tensor {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ t : ℕ, ∀ E F : X.Modules,
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E → F.IsCoherent →
      ∀ i : ℤ, i < 0 ∨ (t : ℤ) < i →
        IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
          ((dpush f).obj ((dtenR X ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj E)))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨N, hN⟩ := exists_isZero_homology_derivedPushforward f
  refine ⟨N.toNat, fun E F hE hF i hi ↦ ?_⟩
  let K := (dtenR X ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj E)
  let e := derivedTensorSymmIso X.toRingedSpace.sheaf
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)
      ((DerivedCategory.singleFunctor X.Modules 0).obj F) ≪≫
    dtenSingleIsoOfIsFlat F E
      (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree E hE)
  have h₀ : K.IsGE 0 := DerivedCategory.TStructure.t.isGE_of_iso e.symm 0
  have h₁ : K.IsLE 0 := DerivedCategory.TStructure.t.isLE_of_iso e.symm 0
  rcases hi with hi | hi
  · have := Stacks.AlgebraicGeometry.ProperSupportCoherent.isGE_derivedPushforward f K 0 h₀
    exact (DerivedCategory.isGE_iff _ 0).1 this i hi
  · refine hN K (fun j ↦ ?_) 0 h₁ i (by lia)
    have := (bounded_and_isCoherent_homology_tensorSingle f E hE _
      ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
      (TorFormula.isCoherent_homology_singleFunctor_obj _ F hF)).2.2 j
    exact isQuasicoherent_of_isCoherent _

/-- Every coherent sheaf on `ℙⁿ_k` is, in the derived category, a direct summand of an `n`-fold
extension of finite direct sums of the `𝒪(-a)[i]` with `0 ≤ a ≤ n` and `-n ≤ i ≤ t`, where `t` does
not depend on the sheaf. -/
theorem exists_forall_coherent_mem_twistTower :
    ∃ t : ℕ, ∀ (F : (projectiveSpaceOverRing n (CommRingCat.of k)).Modules), F.IsCoherent →
      ((⨆ i ∈ Set.Icc (-(n : ℤ)) (t : ℤ), (twistFamily k n).isoClosure.shift i
        ).binaryProductsClosure.extensionProductIter n).retractClosure
          ((DerivedCategory.singleFunctor _ 0).obj F) := by
  let P := projectiveSpaceOver n (Spec (.of k))
  let p := projectiveSpaceStructure k n
  let Q := projectiveSpaceSquare k n
  have : IsProper p := inferInstance
  have : Flat p := inferInstance
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨t, ht⟩ := exists_forall_isZero_homology_dpush_tensor p
  obtain ⟨L, G, hge, hle, hG, hX, ⟨eL⟩⟩ := exists_beilinsonResolution k n
  let B : ObjectProperty Q.Modules := fun M ↦
    ∃ j ≤ n, Nonempty (M ≅ externalTensorProduct p p (G j) (twistOver n (Spec (.of k)) (-(j : ℤ))))
  let B' : ObjectProperty (DerivedCategory Q.Modules) := fun M ↦
    ∃ j ≤ n, Nonempty (M ≅ (DerivedCategory.singleFunctor Q.Modules 0).obj
      (externalTensorProduct p p (G j) (twistOver n (Spec (.of k)) (-(j : ℤ)))))
  -- `𝒪_Δ` is an `n`-fold extension of shifts of the terms of its resolution.
  have h₁ :=
    (DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
    B (a := -(n : ℤ)) (b := 0) (by lia)).2 L fun i hi ↦ by
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by have := hi.2; lia⟩
      exact le_retractClosure _ _ (le_limitsClosure _ _ _ ⟨j, by have := hi.1; lia,
        hX j (by have := hi.1; lia)⟩)
  rw [show ((0 : ℤ) - -(n : ℤ)).toNat = n by lia] at h₁
  have h₂ : ((⨆ i ∈ Set.Icc (-(n : ℤ)) 0, B'.isoClosure.shift i).binaryProductsClosure
      |>.extensionProductIter n).retractClosure (DerivedCategory.Q.obj L) := by
    refine monotone_retractClosure (monotone_extensionProductIter
      (limitsClosure_monotone _ (iSup₂_le fun i hi ↦ le_trans ?_ (le_iSup₂_of_le i hi le_rfl))) _)
      _ h₁
    rintro Z ⟨M, ⟨j, hj, ⟨eM⟩⟩, ⟨eZ⟩⟩
    exact ⟨_, ⟨j, hj, ⟨Iso.refl _⟩⟩, ⟨(shiftFunctor (DerivedCategory Q.Modules) i).mapIso eZ.symm ≪≫
      ((DerivedCategory.singleFunctors Q.Modules).shiftIso i 0 i (by lia)).app M ≪≫
      (DerivedCategory.singleFunctor Q.Modules 0).mapIso eM⟩⟩
  refine ⟨t, fun F hF ↦ ?_⟩
  let F₀ := (DerivedCategory.singleFunctor P.Modules 0).obj F
  let Φ := fourierMukaiKernelFunctor p p F₀
  let R := ((⨆ i ∈ Set.Icc (0 : ℤ) (t : ℤ), (twistFamily k n).isoClosure.shift i
    ).binaryProductsClosure).retractClosure
  -- The transform of each `ℰ ⊠ 𝒪(-j)` is a sum of shifts of `𝒪(-j)`.
  have hR ⦃Z⦄ (hZ : B' Z) : R (Φ.obj Z) := by
    obtain ⟨j, hj, ⟨e⟩⟩ := hZ
    refine R.prop_of_iso (Φ.mapIso e).symm (monotone_retractClosure (limitsClosure_monotone _
      (iSup₂_mono fun i _ W hW ↦ ?_)) _ (fourierMukaiKernelFunctor_box_mem_window p (G j) _ (hG j)
        (isFiniteLocallyFree_twistOver k n _) F₀ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩
        (TorFormula.isCoherent_homology_singleFunctor_obj _ F hF) 0 t (by lia) (ht _ _ (hG j) hF)))
    obtain ⟨W', hW', ⟨e'⟩⟩ := hW
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hW'
    exact ⟨_, ⟨j, hj, ⟨Iso.refl _⟩⟩, ⟨e'⟩⟩
  have h₃ :=
    Stacks.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le
    Φ hR (-(n : ℤ)) 0 n _ h₂
  have h₄ :=
    Stacks.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_retractClosure_le
    (twistFamily k n) 0 t (-(n : ℤ)) 0 n _ h₃
  simp only [zero_add, add_zero] at h₄
  obtain ⟨W, hW, ⟨r⟩⟩ := h₄
  exact ⟨W, hW, ⟨(Retract.ofIso (Φ.mapIso eL ≪≫ fourierMukaiKernelFunctorDiagonalIso p F₀).symm
    ).trans r⟩⟩

end AlgebraicGeometry
