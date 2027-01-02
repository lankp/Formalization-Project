/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.WeakSerreDegreeZero
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.PostnikovComparison

/-!
# The augmentation of the stages of the resolution of the diagonal

Let `X` be a proper scheme over a field `k`, `Mₘ` the objects of the Postnikov system of a
resolution of the diagonal, and `Ψ'_K : N ↦ R pr_{2,*}(L pr_1^*K ⊗ N)` for a perfect complex `K`
on `X`. The triangle `W ⟶ Mₘ[m] ⟶ 𝒪_Δ[0]`, with `W` a coherent sheaf in degree `-m`, and the
isomorphism `Ψ'_K(𝒪_Δ) ≅ K` give a morphism `Ψ'_K(Mₘ[m]) ⟶ K`, natural in `K`, whose fibre is
`Ψ'_K(W)`.

## Main results

* `AlgebraicGeometry.DiagonalResolution.exists_stageAugmentation`: this morphism and its fibre.

## References

* [Bal09, Lemma 7.7]
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

/-- For a triangulated functor `Ψ`, a distinguished triangle `W ⟶ M ⟶ N ⟶ W[1]` and an isomorphism
`Ψ(N) ≅ K`, the composite `Ψ(M) ⟶ Ψ(N) ≅ K` has fibre `Ψ(W)`. -/
theorem CategoryTheory.Pretriangulated.exists_distTriang_map_comp {C D : Type*} [Category C]
    [HasZeroObject C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Category D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (Ψ : C ⥤ D) [Ψ.CommShift ℤ]
    [Ψ.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C) {M N : C} (e : T.obj₂ ≅ M)
    (e' : T.obj₃ ≅ N) {K : D} (d : Ψ.obj N ≅ K) :
    ∃ (i : Ψ.obj T.obj₁ ⟶ Ψ.obj M) (δ : K ⟶ (Ψ.obj T.obj₁)⟦(1 : ℤ)⟧),
      Triangle.mk i (Ψ.map (e.inv ≫ T.mor₂ ≫ e'.hom) ≫ d.hom) δ ∈ distTriang D := by
  refine ⟨Ψ.map (T.mor₁ ≫ e.hom), d.inv ≫ Ψ.map e'.inv ≫ (Ψ.mapTriangle.obj T).mor₃,
    isomorphic_distinguished _ (Ψ.map_distinguished T hT) _
      (Triangle.isoMk _ _ (Iso.refl _) (Ψ.mapIso e.symm) (d.symm ≪≫ Ψ.mapIso e'.symm) ?_ ?_ ?_)⟩
  · simp [← Functor.map_comp]
  · simp [← Functor.map_comp]
  · simp

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The isomorphism `Ψ'_K(𝒪_Δ[0]) ≅ K` is natural in `K`. -/
theorem kernelIntegralTransformMap_app_diagonalIso_hom {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsSeparated f] {K K' : DerivedCategory X.Modules} (a : K ⟶ K') :
    (kernelIntegralTransformMap f f a).app _ ≫ (kernelIntegralTransformDiagonalIso f K').hom =
      (kernelIntegralTransformDiagonalIso f K).hom ≫ a := by
  have h₁ := (kernelIntegralTransformMap f f a).naturality (diagonalKernelIsoDiagonalModule f).inv
  have h₂ := (fourierMukaiDiagonalKernelIso f).hom.naturality a
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

namespace DiagonalResolution

variable {A : Over (Spec (.of k))} [IsProper A.hom] (R : DiagonalResolution A.hom)

/-- The structure sheaf of the diagonal, in degree zero, is in `D^b_coh(X ×_k X)`. -/
theorem boundedCoherentDerived_single_diagonalModule :
    boundedCoherentDerived (pullback A.hom A.hom)
      ((DerivedCategory.singleFunctor _ 0).obj (diagonalModule (A := A))) := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsLocallyNoetherian (pullback A.hom A.hom) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst A.hom A.hom)
  have hO := DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent A.left
  exact DerivedCategoryB.derivedCategoryBBounded_singleFunctor_obj _
    (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre _) _
    (ProperCoherentImage.isCoherent_pushforward_of_isProper_of_isAffineHom
      (pullback.diagonal A.hom) _ hO)

/-- Perfect complexes on the product `X ×_k X` of a proper `k`-scheme are in `D^b_coh`. -/
theorem boundedCoherentDerived_of_perfect (N : PerfectDerivedCategory (pullback A.hom A.hom)) :
    boundedCoherentDerived (pullback A.hom A.hom) N.obj := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsLocallyNoetherian (pullback A.hom A.hom) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst A.hom A.hom)
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace (pullback A.hom A.hom : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst A.hom A.hom)
  have : IsNoetherian (pullback A.hom A.hom) := ⟨⟩
  exact DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect
    (pullback A.hom A.hom) N.obj N.property

/-- **The augmentation of the `m`-th stage.** For `m ≥ 1` there are an object `W` of
`D^b_coh(X ×_k X)` with cohomology only in degree `-m` and morphisms `Ψ'_K(Mₘ[m]) ⟶ K`, natural in
the perfect complex `K`, with fibre `Ψ'_K(W)`. -/
theorem exists_stageAugmentation (m : ℕ) (hm : 1 ≤ m) :
    ∃ (W : DerivedCategory (pullback A.hom A.hom).Modules)
      (p : ∀ K : PerfectDerivedCategory A.left,
        (perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧) ⟶ K),
      boundedCoherentDerived _ W ∧ W.IsLE (-(m : ℤ)) ∧ W.IsGE (-(m : ℤ)) ∧
      (∀ {K K' : PerfectDerivedCategory A.left} (a : K ⟶ K'),
        (perfectKernelTransformMap a).app _ ≫ p K' = p K ≫ a) ∧
      ∀ K : PerfectDerivedCategory A.left, ∃ i δ,
        Triangle.mk (X := (kernelIntegralTransform A.hom A.hom K.obj).obj W) i (p K).hom δ ∈
          distTriang (DerivedCategory A.left.Modules) := by
  obtain ⟨T, hT, ⟨e₂⟩, h₁, h₁', ⟨e₃⟩⟩ := R.exists_distTriang_boxPostnikov m hm
  let e₂' : T.obj₂ ≅ ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧).obj :=
    e₂ ≪≫ (((ObjectProperty.ι _).commShiftIso (m : ℤ)).app (R.perfectBoxPostnikov.obj m)).symm
  let q := e₂'.inv ≫ T.mor₂ ≫ e₃.hom
  refine ⟨T.obj₁, fun K ↦ ObjectProperty.homMk ((kernelIntegralTransform A.hom A.hom K.obj).map q ≫
    (kernelIntegralTransformDiagonalIso A.hom K.obj).hom), ?_, h₁, h₁',
    fun {K K'} a ↦ ?_, fun K ↦ ?_⟩
  · have : (boundedCoherentDerived (pullback A.hom A.hom)).IsClosedUnderIsomorphisms :=
      DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
        (DCAG.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre _)
    have hP := boundedCoherentDerived_of_perfect
      ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧)
    exact (boundedCoherentDerived _).ext_of_isTriangulatedClosed₁ T hT
      ((boundedCoherentDerived _).prop_of_iso e₂'.symm hP)
      ((boundedCoherentDerived _).prop_of_iso e₃.symm boundedCoherentDerived_single_diagonalModule)
  · ext
    have h₁ := (kernelIntegralTransformMap A.hom A.hom a.hom).naturality q
    have h₂ := kernelIntegralTransformMap_app_diagonalIso_hom A.hom a.hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))
  · exact exists_distTriang_map_comp (kernelIntegralTransform A.hom A.hom K.obj) hT e₂' e₃
      (kernelIntegralTransformDiagonalIso A.hom K.obj)

end DiagonalResolution

end AlgebraicGeometry
