/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/KernelVariableBox.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCategoryOverField.Decomposition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImageProperSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatTorIndependent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChangeTorAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseOpen
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectOpenLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorIndependentBaseChangeIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoxDisplay
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.FlatSingleTensorHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelVariable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PullbackTwistShiftSums
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.ExactFunctorBoundedOperations
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective

/-!
# The functor of the kernel at an external tensor product

Let `X` be a scheme over a field `k`, `ℰ` and `𝒢` finite locally free modules on `X`, and
`M ∈ D(𝒪_X)`. With `Θ(V) = L f^*V ⊗^𝐋 𝒢` for complexes `V` of vector spaces
(`AlgebraicGeometry.pullbackTwist`), `Ψ_M(ℰ ⊠ 𝒢) ≅ Θ(RΓ(X, ℰ ⊗^𝐋 M))`. If `X` is proper and
`M ∈ D^b_Coh(𝒪_X)`, then `RΓ(X, ℰ ⊗^𝐋 M)` is a finite sum of shifts of `k`, and `Ψ_M(ℰ ⊠ 𝒢)` is a
direct summand of a finite sum of shifts of `𝒢`
([Stacks, Tag 0FZ6], in the proof). Here `smd(add(𝒢[a, b]))` denotes the direct summands of finite
sums of the shifts `𝒢[-i]` with `i ∈ [a, b]`.

## Main definitions

* `AlgebraicGeometry.kernelIntegralTransformBoxIso`: `Ψ_M(ℰ ⊠ 𝒢) ≅ Θ(Rf_*(ℰ ⊗^𝐋 M))`.

## Main results

* `AlgebraicGeometry.derivedCategoryBBounded_derivedPushforward_tensorSingle`: `RΓ(X, ℰ ⊗^𝐋 M)` has
bounded and
  finite-dimensional cohomology.
* `AlgebraicGeometry.kernelIntegralTransform_box_mem_shiftSums`: `Ψ_M(ℰ ⊠ 𝒢) ∈ smd(add(𝒢[a, b]))` if
  `H^i(X, ℰ ⊗^𝐋 M) = 0` for `i ∉ [a, b]`.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 0FZ6](https://stacks.math.columbia.edu/tag/0FZ6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The computation `Ψ_M(ℰ ⊠ 𝒢) ≅ Θ(Rf_*(ℰ ⊗^𝐋 M))` -/

/-- The square of the two projections of `X ×_k X` over `Spec k`, on ringed spaces. -/
theorem fourierMukaiBox_sq :
    (pullback.fst f f).toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      (pullback.snd f f).toLRSHom.toShHom ≫ f.toLRSHom.toShHom :=
  shHom_comp_eq pullback.condition

/-- Derived base change for `X ×_k X` [Stacks, Tag 08IB]: `L f^* R f_* N ≅ R pr_{2,*} L pr_1^* N`
for `f` flat, quasi-compact and quasi-separated and `N` with quasi-coherent cohomology. -/
def fourierMukaiBoxBaseChangeIso [QuasiCompact f] [QuasiSeparated f] [Flat f]
    (N : DerivedCategory X.Modules) (hN : IsQCohAll N) :
    (derivedPullback f).obj ((derivedPushforward f).obj N) ≅
      (derivedPushforward (pullback.snd f f)).obj
      ((derivedPullback (pullback.fst f f)).obj N) :=
  have hiso := derivedBaseChangeIsIsoOnQuasicoherent (pullback.fst f f) (pullback.snd f f) f f
    (IsPullback.of_hasPullback f f) inferInstance inferInstance (torIndependent_of_flat f f)
    (fourierMukaiBox_sq f) N hN
  @asIso _ _ _ _ ((dbaseChange (pullback.fst f f) (pullback.snd f f) f f
    (fourierMukaiBox_sq f)).app N) hiso

/-- `Ψ_M(ℰ ⊠ 𝒢) ≅ Θ(Rf_*(ℰ ⊗^𝐋 M))` for `f` flat, quasi-compact and quasi-separated, `ℰ`
quasi-coherent, `𝒢` finite locally free and `M` with quasi-coherent cohomology. -/
def kernelIntegralTransformBoxIso [QuasiCompact f] [QuasiSeparated f] [Flat f]
    (E G : X.Modules) (hE : E.IsQuasicoherent)
    (hG : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) G)
    (M : DerivedCategory X.Modules) (hM : IsQCohAll M) :
    (kernelIntegralTransform f f M).obj
        ((DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
          (externalTensorProduct f f E G)) ≅
      (pullbackTwist f ((DerivedCategory.singleFunctor X.Modules 0).obj G)).obj
        ((derivedPushforward f).obj
          (((derivedTensor X).flip.obj M).obj ((DerivedCategory.singleFunctor X.Modules 0).obj E)))
            :=
  have hEM : IsQCohAll (((derivedTensor X).flip.obj M).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)) :=
    isQCohAll_derivedTensor (fun j ↦
      open DCAG.AlgebraicGeometry.AffinePushforwardTExactness in
      isQuasicoherent_homology_singleFunctor_obj (X := X) 0 E hE j) hM
  fourierMukaiDisplayIso k f f ((derivedPullback (pullback.fst f f)).obj M) E G hG ≪≫
    ((derivedTensor X).mapIso
      ((derivedPushforward (pullback.snd f f)).mapIso
          ((derivedPullbackTensorIso (pullback.fst f f) M).app
            ((DerivedCategory.singleFunctor X.Modules 0).obj E)).symm ≪≫
        (fourierMukaiBoxBaseChangeIso f _ hEM).symm)).app
      ((DerivedCategory.singleFunctor X.Modules 0).obj G)

/-! ### Finiteness of the cohomology -/

/-- Every closed subset of the source of a proper morphism is proper over the target. -/
theorem isProperOver_of_isProper {Z W : Scheme.{u}} (p : Z ⟶ W) [IsProper p] (T : Closeds Z) :
    IsProperOver p T := by
  infer_instance

/-- If `X` is of finite type over `k`, `ℰ` is finite locally free and `M ∈ D^b_Coh(𝒪_X)`, then
`ℰ ⊗^𝐋 M ∈ D^b_Coh(𝒪_X)`. -/
theorem bounded_and_isCoherent_homology_tensorSingle [LocallyOfFiniteType f] (E : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (M : DerivedCategory X.Modules) (hMb : DerivedCategory.TStructure.t.bounded M)
    (hMcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj M).IsCoherent) :
    (∃ m : ℤ, (((derivedTensor X).flip.obj M).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)).IsGE m) ∧
      (∃ n : ℤ, (((derivedTensor X).flip.obj M).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj E)).IsLE n) ∧
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj
        (((derivedTensor X).flip.obj M).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj E))).IsCoherent := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hE
  have hEcoh : E.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X E
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hMb
  have hMLE : M.IsLE n := hn
  have hMGE : M.IsGE m := hm
  have hMm : DerivedCategoryB.derivedCategoryBMinus (fun F : X.Modules ↦ F.IsCoherent) M :=
    ⟨⟨n, fun j hj ↦ DerivedCategory.isZero_of_isLE M n j hj⟩, hMcoh⟩
  have hEm : DerivedCategoryB.derivedCategoryBMinus (fun F : X.Modules ↦ F.IsCoherent)
      ((DerivedCategory.singleFunctor X.Modules 0).obj E) :=
    ⟨TorFormula.isBoundedAbove_singleFunctor_obj X E,
      TorFormula.isCoherent_homology_singleFunctor_obj X E hEcoh⟩
  obtain ⟨⟨b, hb⟩, hc⟩ := TorFormula.derivedCategoryBMinus_derivedTensor X _ _ hEm hMm
  have : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E :=
    (DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry E).2 hE
  have hflat := Scheme.Modules.isFlat_of_isFiniteLocallyFree E
  have : DerivedCategory.TStructure.t.IsGE
      (((derivedTensor X).flip.obj ((DerivedCategory.singleFunctor X.Modules 0).obj E)).obj M) m :=
    isGE_tensorSingleFlat X M E hflat m
  refine ⟨⟨m, ?_⟩, ⟨b, (DerivedCategory.isLE_iff _ b).2 fun j hj ↦ hb j hj⟩, hc⟩
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((derivedTensorSwapIso X ((DerivedCategory.singleFunctor X.Modules 0).obj E)).app M) m

/-- If `f` is proper, `ℰ` is finite locally free and `M ∈ D^b_Coh(𝒪_X)`, then
`Rf_*(ℰ ⊗^𝐋 M) ∈ D^b_Coh(𝒪_{Spec k})` [Stacks, Tag 08E2]. -/
theorem derivedCategoryBBounded_derivedPushforward_tensorSingle [IsProper f] (E : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (M : DerivedCategory X.Modules) (hMb : DerivedCategory.TStructure.t.bounded M)
    (hMcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj M).IsCoherent) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun N : (Spec (.of k)).Modules ↦ N.IsCoherent)
      ((derivedPushforward f).obj
        (((derivedTensor X).flip.obj M).obj ((DerivedCategory.singleFunctor X.Modules 0).obj E))) :=
          by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, hc⟩ := bounded_and_isCoherent_homology_tensorSingle f E hE M hMb hMcoh
  open DCAG.AlgebraicGeometry.ProperSupportCoherent in
  exact derivedCategoryBBounded_derivedPushforward_of_properSupp
    f _ hc (fun j ↦ isProperOver_of_isProper f _) m n hm hn

/-! ### The membership `Ψ_M(ℰ ⊠ 𝒢) ∈ smd(add(𝒢[a, b]))` -/

/-- Let `f : X ⟶ Spec k` be proper and flat, `ℰ` and `𝒢` finite locally free, and
`M ∈ D^b_Coh(𝒪_X)`. If `H^i(X, ℰ ⊗^𝐋 M) = 0` for `i ∉ [a, b]`, then `Ψ_M(ℰ ⊠ 𝒢)` lies in
`smd(add(𝒢[a, b]))` ([Stacks, Tag 0FZ6], in the proof). -/
theorem kernelIntegralTransform_box_mem_shiftSums [IsProper f] [Flat f] (E G : X.Modules)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) G)
    (M : DerivedCategory X.Modules) (hMb : DerivedCategory.TStructure.t.bounded M)
    (hMcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj M).IsCoherent)
    (a b : ℤ) (hle : a ≤ b)
    (hab : ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules i).obj
        ((derivedPushforward f).obj
          (((derivedTensor X).flip.obj M).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj E))))) :
    shiftSums ((DerivedCategory.singleFunctor X.Modules 0).obj G) a b
      ((kernelIntegralTransform f f M).obj
        ((DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
          (externalTensorProduct f f E G))) := by
  have := hE
  have hEq : E.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  have hMq : IsQCohAll M := fun j ↦
    have := hMcoh j
    _root_.SheafOfModules.isQuasicoherent_of_isCoherent _
  let V := (derivedPushforward f).obj
      (((derivedTensor X).flip.obj M).obj ((DerivedCategory.singleFunctor X.Modules 0).obj E))
  have : V.IsGE a := (DerivedCategory.isGE_iff V a).2 fun i hi ↦ hab i (.inl hi)
  have : V.IsLE b := (DerivedCategory.isLE_iff V b).2 fun i hi ↦ hab i (.inr hi)
  have hV := specFieldSums_of_isGE_of_isLE V a b hle
    (derivedCategoryBBounded_derivedPushforward_tensorSingle f E hE M hMb hMcoh).2
  exact ObjectProperty.prop_of_iso _ (kernelIntegralTransformBoxIso f E G hEq hG M hMq).symm
    (pullbackTwist_mem_shiftSums f _ hV)

end AlgebraicGeometry
