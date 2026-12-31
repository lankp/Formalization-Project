/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BeilinsonTwistProbes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreEulerCharacteristic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Equivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpen
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelVariableBox
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.ModulesOnSites.ExteriorPowerTwist
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.CoordinateCharts
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Descent.ZariskiModuleChartComparison
public import SchemeTheory.Divisors.Koszul.DiagonalKoszul
public import SchemeTheory.Divisors.Meromorphic.StalkBasisGenericPoint
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple

/-!
# Beilinson's resolution of the diagonal of projective space

Let `k` be a field and `Ω(1)` the kernel of the morphism `𝒪^{n+1} ⟶ 𝒪(1)` on `ℙⁿ_k` defined by the
coordinates. The structure sheaf of the diagonal of `ℙⁿ_k ×_k ℙⁿ_k` has the resolution

`0 ⟶ Ωⁿ(n) ⊠ 𝒪(-n) ⟶ ⋯ ⟶ Ω¹(1) ⊠ 𝒪(-1) ⟶ 𝒪 ⊠ 𝒪 ⟶ 𝒪_Δ ⟶ 0`,

the Koszul complex of the morphism `pr₁^*Ω(1) ⟶ 𝒪^{n+1} ⟶ pr₂^*𝒪(1)`, where `Ωⁱ(i)` is the `i`-th
exterior power of `Ω(1)`.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceSquare`: the product `ℙⁿ_k ×_k ℙⁿ_k`.
* `AlgebraicGeometry.projectiveSpaceDiagonalModule`: the structure sheaf of the diagonal.

## Main results

* `AlgebraicGeometry.exists_beilinsonResolution`: a resolution of this shape, with some finite
  locally free `G_i` in place of `Ωⁱ(i)`.

## References

* [Bal09, Section 6]
* [Stacks Project, Tag 0FZ5](https://stacks.math.columbia.edu/tag/0FZ5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.ProjectiveFromSections DCAG.ProjectiveSpaceModuli DCAG.RelativeProj

universe u

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

noncomputable section

namespace AlgebraicGeometry

/-! ### Exterior powers of a twist on a scheme -/

/-- On a scheme, `⋀ⁱ(F ⊗ M) ≅ ⋀ⁱ F ⊗ M^{⊗ i}` for an invertible module `M`. -/
theorem nonempty_exteriorPower_tensor_iso {X : Scheme.{u}} (F M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (i : ℕ) :
    Nonempty (Scheme.Modules.exteriorPower
        (((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj F).obj M) (i : ℤ) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj
        (Scheme.Modules.exteriorPower F (i : ℤ))).obj
          (SheafOfModules.tensorPower (Opens.grothendieckTopology X) (Osharp := X.sheaf) M i)) := by
  obtain ⟨e⟩ := SheafOfModules.nonempty_exteriorPower_sheafTensor_iso
    (J := Opens.grothendieckTopology X) (O := X.sheaf) (F := F) (L := M) (fun U ↦ ⟨
      { arrows := fun V _ ↦ Nonempty (DCAG.SheafDescent.Trivialization X.presheaf M.val V)
        downward_closed := fun ⟨t⟩ g ↦ ⟨t.comp g⟩ }, fun x hx ↦ by
        obtain ⟨V, -, hxV, hV, ht⟩ := DCAG.AmpleTheory.exists_affineOpen_trivialization M hx
        exact ⟨V, homOfLE hV, ht, hxV⟩,
      fun V _ ⟨t⟩ ↦ ⟨(t.θ V (𝟙 V)).symm⟩⟩) (SheafOfModules.algebras _ F)
        (SheafOfModules.algebras _ M)
      (SheafOfModules.algebras (Opens.grothendieckTopology X)
        (((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj F).obj M)) i
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    DCAG.RelativeVeryAmple.stacksIsInvertible X M
  exact ⟨e ≪≫ ((DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).obj _).mapIso
    (DCAG.SheafOfModules.symmetricPowerIsoTensorPowerOfIsInvertible X.sheaf M _ i)⟩

/-! ### The twists on the second factor -/

variable {Y : Scheme.{u}} {n : ℕ} {S : Scheme.{u}} (q : Y ⟶ projectiveSpaceOver n S)

/-- The tensor powers of a module isomorphic to `q^*𝒪(-1)` are the `q^*𝒪(-i)`. -/
theorem nonempty_tensorPower_iso_pullback_twistOver {M : Y.Modules}
    (e : M ≅ (Scheme.Modules.pullback q).obj (twistOver n S (-1))) (i : ℕ) :
    Nonempty (SheafOfModules.tensorPower (Opens.grothendieckTopology Y) (Osharp := Y.sheaf) M i ≅
      (Scheme.Modules.pullback q).obj (twistOver n S (-(i : ℤ)))) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => exact ⟨(Scheme.Modules.pullbackUnitIso q).symm ≪≫
        (Scheme.Modules.pullback q).mapIso ((twistZeroIsoUnit n S).symm ≪≫
          eqToIso (congrArg (twistOver n S) (by simp)))⟩
    | 1, _ => exact ⟨e ≪≫ eqToIso (congrArg (fun d ↦ (Scheme.Modules.pullback q).obj
        (twistOver n S d)) (by simp))⟩
    | i + 2, ih =>
      obtain ⟨e'⟩ := ih (i + 1) (by lia)
      exact ⟨((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).mapIso e).app _ ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf).obj _).mapIso e' ≪≫
        (DCAG.RelativeVeryAmple.pullbackTensorModulesIso q _ _).symm ≪≫
        (Scheme.Modules.pullback q).mapIso (twistOverMulIso n S (-1) (-((i + 1 : ℕ) : ℤ)) ≪≫
          eqToIso (congrArg (twistOver n S) (by push_cast; ring)))⟩

/-- The dual of `q^*𝒪(1)` is `q^*𝒪(-1)`. -/
theorem nonempty_dualSheaf_pullback_twistOver_iso :
    Nonempty (dualSheaf ((Scheme.Modules.pullback q).obj (twistOver n S 1)) ≅
      (Scheme.Modules.pullback q).obj (twistOver n S (-1))) := by
  exact ⟨(DCAG.SheafOfModules.Invertible.tensorInverseIsoDualSheaf Y.sheaf.obj
    Y.ringCatSheaf.property _ ((Scheme.Modules.pullback q).obj (twistOver n S (-1)))
      ((DCAG.RelativeVeryAmple.pullbackTensorModulesIso q _ _).symm ≪≫
        (Scheme.Modules.pullback q).mapIso (twistOverNegIsoUnit n S 1) ≪≫
          Scheme.Modules.pullbackUnitIso q)).symm⟩

/-! ### The kernel of the coordinates -/

/-- The kernel of the morphism `𝒪^{n+1} ⟶ L` defined by generating sections of an invertible module
is locally free of rank `n`. -/
theorem isFiniteLocallyFreeOfRank_coordinateKernel {X : Scheme.{u}} {L : X.Modules}
    [DCAG.Ample.IsInvertibleModule X L] {n : ℕ} (s : Fin (n + 1) → Γ(L, ⊤))
    (hs : GeneratesStalks s) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf)
      (coordinateKernel s) n := by
  have hepi : Epi (coordinateHom s) := by
    have h : coordinateHom s = L.freeHomEquiv.symm
        fun l ↦ (DCAG.NonvanishingSpelling.sectionsEquiv X L).symm (s l.down) := by
      refine (Equiv.eq_symm_apply _).2 (funext fun l ↦ ?_)
      refine (Equiv.eq_symm_apply _).2 ?_
      have h' : L.freeHomEquiv (coordinateHom s) l =
          L.unitHomEquiv (SheafOfModules.ιFree l ≫ coordinateHom s) :=
        (Equiv.symm_apply_eq _).1 (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply _ _)
      exact (congrArg (DCAG.NonvanishingSpelling.sectionsEquiv X L) h').trans
        (freeHomOfBasis_app_freeBasisSection L _ l)
    rw [h]
    refine DCAG.ProjectiveFromSections.epi_freeHomEquiv_symm_of_generatesStalks
      (fun l : ULift.{u} (Fin (n + 1)) ↦ s l.down) fun x w ↦ ?_
    obtain ⟨t, r, hw⟩ := hs x w
    exact ⟨t.map Equiv.ulift.symm.toEmbedding, fun l ↦ r l.down, by simpa using hw⟩
  have hfree : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (R := X.ringCatSheaf)
      (freeModule (T := X) (ULift.{u} (Fin (n + 1)))) (n + 1) :=
    SheafOfModules.isFiniteLocallyFreeOfRank_free (R := X.ringCatSheaf) (n + 1)
  have h :=
    DCAG.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
    (coordinateHom s) hepi inferInstance n hfree
  exact h.of_iso (DCAG.Algebraization.kernelSubmoduleIso (coordinateHom s)).symm

/-! ### The resolution -/

/-- The structure morphism `ℙⁿ_k ⟶ Spec k`. An abbreviation, so that instances on it apply. -/
abbrev projectiveSpaceStructure (k : Type u) [Field k] (n : ℕ) :
    projectiveSpaceOver n (Spec (.of k)) ⟶ Spec (.of k) :=
  projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)

/-- The self-product `ℙⁿ_k ×_k ℙⁿ_k`. An abbreviation, so that instances on fibre products apply. -/
abbrev projectiveSpaceSquare (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  pullback (projectiveSpaceStructure k n) (projectiveSpaceStructure k n)

/-- The structure sheaf of the diagonal of `ℙⁿ_k ×_k ℙⁿ_k`. An abbreviation, so that lemmas on
direct images apply. -/
abbrev projectiveSpaceDiagonalModule (k : Type u) [Field k] (n : ℕ) :
    (projectiveSpaceSquare k n).Modules :=
  (Scheme.Modules.pushforward (pullback.diagonal (projectiveSpaceStructure k n))).obj
    (SheafOfModules.unit (projectiveSpaceOver n (Spec (.of k))).ringCatSheaf)

/-- For a module `K` on `ℙⁿ_k`, `⋀ⁱ(pr₁^*K ⊗ (pr₂^*𝒪(1))^∨) ≅ ⋀ⁱK ⊠ 𝒪(-i)`. -/
theorem nonempty_exteriorPower_tensor_dualSheaf_iso (k : Type u) [Field k] (n : ℕ)
    (K : (projectiveSpaceOver n (Spec (.of k))).Modules) (i : ℕ) :
    Nonempty (Scheme.Modules.exteriorPower
        (((DCAG.SheafOfModules.Tensor.sheafTensor (projectiveSpaceSquare k n).sheaf).obj
          ((Scheme.Modules.pullback (pullback.fst (projectiveSpaceStructure k n)
            (projectiveSpaceStructure k n))).obj K)).obj
              (dualSheaf ((Scheme.Modules.pullback (pullback.snd (projectiveSpaceStructure k n)
                (projectiveSpaceStructure k n))).obj (twistOver n (Spec (.of k)) 1)))) (i : ℤ) ≅
      externalTensorProduct (projectiveSpaceStructure k n) (projectiveSpaceStructure k n)
        (Scheme.Modules.exteriorPower K (i : ℤ)) (twistOver n (Spec (.of k)) (-(i : ℤ)))) := by
  let p := projectiveSpaceStructure k n
  let T : (projectiveSpaceSquare k n).Modules ⥤ (projectiveSpaceSquare k n).Modules ⥤
      (projectiveSpaceSquare k n).Modules :=
    DCAG.SheafOfModules.Tensor.sheafTensor (projectiveSpaceSquare k n).sheaf
  have hinv : DCAG.Ample.IsInvertibleModule (projectiveSpaceSquare k n)
      ((Scheme.Modules.pullback (pullback.snd p p)).obj (twistOver n (Spec (.of k)) (-1))) :=
    inferInstance
  obtain ⟨e₁⟩ := nonempty_dualSheaf_pullback_twistOver_iso (pullback.snd p p)
  obtain ⟨e₂⟩ := nonempty_exteriorPower_tensor_iso
    ((Scheme.Modules.pullback (pullback.fst p p)).obj K)
    ((Scheme.Modules.pullback (pullback.snd p p)).obj (twistOver n (Spec (.of k)) (-1))) i
  obtain ⟨e₃⟩ := nonempty_tensorPower_iso_pullback_twistOver (pullback.snd p p) (Iso.refl _) i
  exact ⟨(Scheme.Modules.exteriorPowerFunctor _ (i : ℤ)).mapIso ((T.obj _).mapIso e₁) ≪≫ e₂ ≪≫
    (T.mapIso (Scheme.Modules.exteriorPowerPullbackIso (pullback.fst p p) K i).symm).app _ ≪≫
      (T.obj _).mapIso e₃⟩

/-- **Beilinson's resolution of the diagonal.** The structure sheaf of the diagonal of
`ℙⁿ_k ×_k ℙⁿ_k` is represented by a complex in degrees `-n, …, 0` whose term in degree `-i` is
`G_i ⊠ 𝒪(-i)` with `G_i` locally free of finite rank. -/
theorem exists_beilinsonResolution (k : Type u) [Field k] (n : ℕ) :
    ∃ (L : CochainComplex (projectiveSpaceSquare k n).Modules ℤ)
      (G : ℕ → (projectiveSpaceOver n (Spec (.of k))).Modules),
      L.IsStrictlyGE (-(n : ℤ)) ∧ L.IsStrictlyLE 0 ∧
      (∀ i, SheafOfModules.IsFiniteLocallyFree.{u, u, u}
        (R := (projectiveSpaceOver n (Spec (.of k))).ringCatSheaf) (G i)) ∧
      (∀ i : ℕ, i ≤ n → Nonempty (L.X (-(i : ℤ)) ≅
        externalTensorProduct (projectiveSpaceStructure k n) (projectiveSpaceStructure k n)
          (G i) (twistOver n (Spec (.of k)) (-(i : ℤ))))) ∧
      Nonempty (DerivedCategory.Q.obj L ≅
        (DerivedCategory.singleFunctor (projectiveSpaceSquare k n).Modules 0).obj
          (projectiveSpaceDiagonalModule k n)) := by
  let p := projectiveSpaceStructure k n
  let s := projectiveSpaceCoordSection n (Spec (.of k))
  have hs := generatesStalks_projectiveSpaceCoordSection n (Spec (.of k))
  choose e hC hX using exists_ringEquiv_ratio_projectiveSpaceCoordSection k n
  obtain ⟨R⟩ := nonempty_exteriorPowerResolution_diagonal p s
    (isAffineOpen_nvCover_projectiveSpaceCoordSection k n) e hC hX hs
  let K := coordinateKernel s
  have hK := isFiniteLocallyFreeOfRank_coordinateKernel s hs
  let G (i : ℕ) := Scheme.Modules.exteriorPower K (i : ℤ)
  have hG (i : ℕ) : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := (projectiveSpaceOver n (Spec (.of k))).ringCatSheaf) (G i) (n.choose i) :=
    Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower K n i
  let T : (projectiveSpaceSquare k n).Modules ⥤ (projectiveSpaceSquare k n).Modules ⥤
      (projectiveSpaceSquare k n).Modules :=
    DCAG.SheafOfModules.Tensor.sheafTensor (projectiveSpaceSquare k n).sheaf
  -- The terms: `⋀ⁱ(pr₁^*K ⊗ (pr₂^*𝒪(1))^∨) ≅ pr₁^*⋀ⁱK ⊗ pr₂^*𝒪(-i)`.
  have hterm (i : ℕ) : Nonempty (R.complex.X (-(i : ℤ)) ≅
      externalTensorProduct p p (G i) (twistOver n (Spec (.of k)) (-(i : ℤ)))) :=
    (nonempty_exteriorPower_tensor_dualSheaf_iso k n K i).map (R.termIso i ≪≫ ·)
  refine ⟨R.complex, G, (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj ↦ ?_,
    (CochainComplex.isStrictlyLE_iff _ _).2 fun j hj ↦ R.isZero_of_pos j hj,
    fun i ↦ (hG i).isFiniteLocallyFree, fun i _ ↦ hterm i, R.iso⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -(i : ℤ) := ⟨(-j).toNat, by lia⟩
  have h0 : IsZero (G i) := by
    refine DCAG.WeilCohomology.isZero_of_isFiniteLocallyFreeOfRank_zero (G i) ?_
    have h := hG i
    rwa [Nat.choose_eq_zero_of_lt (by lia)] at h
  have hT : T.Additive := DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive _
  exact ((T.map_isZero ((Scheme.Modules.pullback (pullback.fst p p)).map_isZero h0)).obj _).of_iso
    (hterm i).some

end AlgebraicGeometry
