/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/QuasiCoherentDirectSumsLocallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QcqsRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectSums
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundRestrict
import Preliminaries.Tags.StacksAttribute

/-!
# `Rf_*` commutes with direct sums on `D_QCoh`

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes.  The derived direct
image `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)` commutes with direct sums indexed by types of the universe
of the schemes ([Stacks, Tag 08DZ]).  The derived categories are the locally small ones, whose
morphisms lie in this universe, so that Brown representability applies: `Rf_*` has a right adjoint
if `D_QCoh(𝒪_X)` is compactly generated.

## Main results

The names are in the namespace `DCAG.Duality.DerivedPushforward`.

* `LocallySmall.isIso_sigmaComparison_of_isQuasicoherent`: the
  morphism `⨁ᵢ Rf_*(Eᵢ) ⟶ Rf_*(⨁ᵢ Eᵢ)` is invertible for objects `Eᵢ` of `D(𝒪_X)` with
  quasi-coherent cohomology.
* `preservesColimitsOfShape_discrete_qcqsRestrictedDerivedPushforward`:
  `Rf_*` commutes with direct sums on `D_QCoh`.
* `isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_isCompactlyGenerated`:
  `Rf_*` has a right adjoint on `D_QCoh` if `D_QCoh(𝒪_X)` is compactly generated.

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

-- The locally small models of derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated Opposite TopologicalSpace

universe u

namespace DCAG.Duality.DerivedPushforward.LocallySmall

attribute [local instance] AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion

/-- The comparison morphism of a composite is invertible if those of both factors are. -/
private theorem isIso_sigmaComparison_comp_of_isIso {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {J : Type*} (R : C ⥤ D) (S : D ⥤ E) (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ R.obj (X j)] [HasCoproduct fun j ↦ S.obj (R.obj (X j))]
    [IsIso (sigmaComparison R X)] [IsIso (sigmaComparison S fun j ↦ R.obj (X j))] :
    IsIso (sigmaComparison (R ⋙ S) X) := by
  rw [sigmaComparison_comp]
  infer_instance

/-! ### Pullback to an open of the target -/

section Pullback

variable {S V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- Pullback along an open immersion preserves direct sums in the derived categories. -/
theorem preservesColimitsOfShape_discrete_derivedPullbackOpen (α : Type u) :
    PreservesColimitsOfShape (Discrete α) ((Scheme.Modules.pullback j).mapDerivedCategory) := by
  have h₁ : PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ)) := inferInstance
  have h₂ : PreservesColimitsOfShape (Discrete α) (DerivedCategory.Q (C := V.Modules)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts V.Modules α
  have h₃ : PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pullback j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) := comp_preservesColimitsOfShape _ _
  have h₄ : PreservesColimitsOfShape (Discrete α)
      (DerivedCategory.Q ⋙ (Scheme.Modules.pullback j).mapDerivedCategory) :=
    (preservesColimitsOfShape_iff_of_natIso
      (Scheme.Modules.pullback j).mapDerivedCategoryFactors).2 h₃
  have h₅ : PreservesColimitsOfShape (Discrete α) (DerivedCategory.Q (C := S.Modules)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts S.Modules α
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
    DerivedCategory.Q (Scheme.Modules.pullback j).mapDerivedCategory α

/-- Pullback along an open immersion preserves lower cohomological bounds. -/
theorem isGE_derivedPullbackOpen_obj (E : DerivedCategory S.Modules) (n : ℤ) (hE : E.IsGE n) :
    (((Scheme.Modules.pullback j).mapDerivedCategory).obj E).IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  have := hE
  exact ((Scheme.Modules.pullback j).map_isZero (E.isZero_of_isGE n i hi)).of_iso
    ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (Scheme.Modules.pullback j) i).app E)

/-- The comparison morphism for direct sums of pullback along an open immersion is invertible. -/
private theorem isIso_sigmaComparison_pullbackOpen {α : Type u}
    (F : α → DerivedCategory S.Modules) :
    IsIso (sigmaComparison ((Scheme.Modules.pullback j).mapDerivedCategory) F) :=
  isIso_sigmaComparison_of_preservesColimit _ _
    (preservesColimitsOfShape_discrete_derivedPullbackOpen j α).preservesColimit

end Pullback

/-! ### The derived direct image followed by pullback to an open of the target -/

section Local

variable {X S : Scheme.{u}} (f : X ⟶ S) {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- The derived direct image along `f`, followed by pullback to an open `V ⊆ S`. -/
abbrev derivedPushforwardRestrict : DerivedCategory X.Modules ⥤ DerivedCategory V.Modules :=
  DCAG.Duality.derivedPushforward f ⋙ (Scheme.Modules.pullback j).mapDerivedCategory

/-- `Rf_*` followed by pullback to an open of the target preserves lower cohomological bounds. -/
theorem isGE_derivedPushforwardRestrict_obj (E : DerivedCategory X.Modules) (n : ℤ)
    (hE : E.IsGE n) : ((derivedPushforwardRestrict f j).obj E).IsGE n := by
  have := hE
  exact isGE_derivedPullbackOpen_obj j _ n
    (DCAG.DerivedFunctor.isGE_totalRightDerived_obj (Scheme.Modules.pushforward f) E n)

end Local

/-! ### Quasi-coherence of a direct sum -/

/-- A direct sum of objects of `D(𝒪_X)` with quasi-coherent cohomology has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_sigmaObj {X : Scheme.{u}} {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ k (i : ℤ), ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent)
    (i : ℤ) : ((DerivedCategory.homologyFunctor X.Modules i).obj (∐ E)).IsQuasicoherent := by
  have hpres : PreservesColimit (Discrete.functor E)
      (DerivedCategory.homologyFunctor X.Modules i) :=
    (DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor X.Modules i).preservesColimit
  refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (PreservesCoproduct.iso (DerivedCategory.homologyFunctor X.Modules i) E).symm ?_
  exact DCAG.Duality.DerivedPushforward.isQuasicoherent_sigmaObj X _ fun k ↦ hqc k i

/-! ### The direct image followed by pullback to an open of the target -/

variable {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f]

section Open

variable {V : Scheme.{u}} (j : V ⟶ S) [IsOpenImmersion j]

/-- For a family in degrees `≥ a`, the comparison morphism for direct sums of `Rf_*` followed by
pullback to an open of the target is invertible on the truncations `τ_{≤ q}`. -/
private theorem isIso_sigmaComparison_truncLE_of_isGE {α : Type u}
    (Z : α → DerivedCategory X.Modules) (a : ℤ) (hge : ∀ k, (Z k).IsGE a) (q : ℤ) :
    IsIso (sigmaComparison (derivedPushforwardRestrict f j)
      fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k)) := by
  have : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
      (fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k))) := by
    refine DCAG.Duality.DerivedPushforward.isIso_sigmaComparison_of_isGE_isLE
      f a q _ (fun k ↦ ?_) (fun _ ↦ ?_)
    · have := hge k
      infer_instance
    · infer_instance
  have := isIso_sigmaComparison_pullbackOpen j
    (fun k ↦ (DCAG.Duality.derivedPushforward f).obj
      ((DerivedCategory.TStructure.t.truncLE q).obj (Z k)))
  exact isIso_sigmaComparison_comp_of_isIso (DCAG.Duality.derivedPushforward f)
    ((Scheme.Modules.pullback j).mapDerivedCategory)
    (fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k))

/-- For a family of objects in degrees `≥ a`, the comparison morphism for direct sums of `Rf_*`
followed by pullback to an open of the target is invertible on every cohomology sheaf. -/
theorem isIso_homologyMap_sigmaComparison_of_isGE {α : Type u}
    (Z : α → DerivedCategory X.Modules) (a : ℤ)
    (hge : ∀ k, (Z k).IsGE a) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardRestrict f j) Z)) := by
  have hvan : ∀ (k : α) (m : ℤ), m < q + 1 →
      IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
        ((derivedPushforwardRestrict f j).obj
          ((DerivedCategory.TStructure.t.truncGT q).obj (Z k)))) := fun k m hm ↦
    DerivedCategory.isZero_of_isGE _ (q + 1) m hm
      (hX := isGE_derivedPushforwardRestrict_obj f j _ (q + 1) inferInstance)
  have hsum : ∀ m : ℤ, m < q + 1 → IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
      ((derivedPushforwardRestrict f j).obj
        (∐ fun k ↦ (DerivedCategory.TStructure.t.truncGT q).obj (Z k)))) := fun m hm ↦
    DerivedCategory.isZero_of_isGE _ (q + 1) m hm
      (hX := isGE_derivedPushforwardRestrict_obj f j _ (q + 1)
        (DCAG.Duality.isGE_sigmaObj X.Modules _ (q + 1) fun _ ↦ inferInstance))
  have hbase : IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardRestrict f j)
        fun k ↦ (DerivedCategory.TStructure.t.truncLE q).obj (Z k))) := by
    have := isIso_sigmaComparison_truncLE_of_isGE f j Z a hge q
    infer_instance
  exact DCAG.Duality.DerivedPushforward.isIso_homologyMap_sigmaComparison_of_isIso_obj₁
    (derivedPushforwardRestrict f j)
    (fun k ↦ Triangle.mk
      ((DerivedCategory.TStructure.t.truncLEι q).app (Z k))
      ((DerivedCategory.TStructure.t.truncGTπ q).app (Z k))
      ((DerivedCategory.TStructure.t.truncGTδLE q).app (Z k)))
    (fun k ↦ DerivedCategory.TStructure.t.triangleLEGT_distinguished q (Z k)) q
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ q fun k ↦ hvan k q (by lia))
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ (q - 1)
      fun k ↦ hvan k (q - 1) (by lia))
    (hsum q (by lia)) (hsum (q - 1) (by lia)) hbase

variable [CompactSpace V]

/-- For a family of objects of `D(𝒪_X)` with quasi-coherent cohomology, the comparison morphism
for direct sums of `Rf_*` followed by pullback to a quasi-compact open of the target is invertible
on every cohomology sheaf. -/
theorem isIso_homologyMap_sigmaComparison_pullback {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ (k : α) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor V.Modules q).map
      (sigmaComparison (derivedPushforwardRestrict f j) E)) := by
  obtain ⟨N, hN⟩ := DCAG.Duality.exists_isLE_derivedPushforwardPullback_obj_locallySmall f j
  have hqcW : ∀ (k : α) (i : ℤ), ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k))).IsQuasicoherent := fun k i ↦
    DCAG.Duality.isQuasicoherent_homology_truncLE (E k) (hqc k) (q - N) i
  have hvan : ∀ (k : α) (m : ℤ), q - 1 < m →
      IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
        ((derivedPushforwardRestrict f j).obj
          ((DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k)))) := fun k m hm ↦
    DerivedCategory.isZero_of_isLE _ (q - N + N - 1) m (by lia)
      (hX := hN _ (q - N) (hqcW k) inferInstance)
  have hsum : ∀ m : ℤ, q - 1 < m → IsZero ((DerivedCategory.homologyFunctor V.Modules m).obj
      ((derivedPushforwardRestrict f j).obj
        (∐ fun k ↦ (DerivedCategory.TStructure.t.truncLE (q - N)).obj (E k)))) := fun m hm ↦
    DerivedCategory.isZero_of_isLE _ (q - N + N - 1) m (by lia)
      (hX := hN _ (q - N) (fun i ↦ isQuasicoherent_homology_sigmaObj _ hqcW i)
        (DCAG.Duality.isLE_sigmaObj X.Modules _ (q - N) fun _ ↦ inferInstance))
  exact DCAG.Duality.DerivedPushforward.isIso_homologyMap_sigmaComparison_of_isIso_obj₃
    (derivedPushforwardRestrict f j)
    (fun k ↦ Triangle.mk
      ((DerivedCategory.TStructure.t.truncLEι (q - N)).app (E k))
      ((DerivedCategory.TStructure.t.truncGTπ (q - N)).app (E k))
      ((DerivedCategory.TStructure.t.truncGTδLE (q - N)).app (E k)))
    (fun k ↦ DerivedCategory.TStructure.t.triangleLEGT_distinguished (q - N) (E k)) q
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ q fun k ↦ hvan k q (by lia))
    (DCAG.Duality.isZero_homologyFunctor_sigmaObj V.Modules _ (q + 1)
      fun k ↦ hvan k (q + 1) (by lia))
    (hsum q (by lia)) (hsum (q + 1) (by lia))
    (isIso_homologyMap_sigmaComparison_of_isGE f j
      (fun k ↦ (DerivedCategory.TStructure.t.truncGT (q - N)).obj (E k)) (q - N + 1)
      (fun _ ↦ inferInstance) q)

end Open

/-- **`Rf_*` commutes with direct sums of objects with quasi-coherent cohomology.**  Let
`f : X ⟶ S` be quasi-compact and quasi-separated and `E` a family of objects of `D(𝒪_X)` with
quasi-coherent cohomology.  The canonical morphism `⨁ₖ Rf_*(Eₖ) ⟶ Rf_*(⨁ₖ Eₖ)` is an
isomorphism. -/
theorem isIso_sigmaComparison_of_isQuasicoherent {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hqc : ∀ (k : α) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj (E k)).IsQuasicoherent) :
    IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f) E) := by
  rw [DerivedCategory.isIso_iff]
  intro q
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _
    (fun U : S.affineOpens ↦ (U : S.Opens)) (IsOpenCover.mk (iSup_affineOpens_eq_top S))
    fun U ↦ ?_
  have hA : IsAffine (U : S.Opens).toScheme := U.2
  have hC : CompactSpace (U : S.Opens).toScheme :=
    Scheme.compactSpace_of_isAffine (U : S.Opens).toScheme
  have hloc := isIso_homologyMap_sigmaComparison_pullback f (U : S.Opens).ι E hqc q
  have := isIso_sigmaComparison_pullbackOpen (U : S.Opens).ι
    (fun k ↦ (DCAG.Duality.derivedPushforward f).obj (E k))
  have hstep : IsIso ((DerivedCategory.homologyFunctor (U : S.Opens).toScheme.Modules q).map
      ((Scheme.Modules.pullback (U : S.Opens).ι).mapDerivedCategory.map
        (sigmaComparison (DCAG.Duality.derivedPushforward f) E))) := by
    rw [sigmaComparison_comp, Functor.map_comp] at hloc
    exact IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor (U : S.Opens).toScheme.Modules q).map
        (sigmaComparison ((Scheme.Modules.pullback (U : S.Opens).ι).mapDerivedCategory)
          (fun k ↦ (DCAG.Duality.derivedPushforward f).obj (E k)))) _
  have hpb := (NatIso.isIso_map_iff
    (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
      (Scheme.Modules.pullback (U : S.Opens).ι) q)
    (sigmaComparison (DCAG.Duality.derivedPushforward f) E)).1 hstep
  exact (NatIso.isIso_map_iff
    (Scheme.Modules.restrictFunctorIsoPullback (U : S.Opens).ι) _).2 hpb

/-! ### The functor on `D_QCoh` -/

/-- **`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_S)` commutes with direct sums** ([Stacks, Tag 08DZ]), if
`Rf_*` preserves quasi-coherence of the cohomology. -/
theorem preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward
    (hpush : ∀ (K : DCAG.Duality.quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor S.Modules i).obj
        ((DCAG.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (α : Type u) :
    PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward f hpush) := by
  have hclX := DCAG.Duality.DerivedPushforward.derivedQuasicoherent_isClosedUnderCoproducts X α
  have hclS := DCAG.Duality.DerivedPushforward.derivedQuasicoherent_isClosedUnderCoproducts S α
  refine preservesColimitsOfShape_discrete_of_isIso_sigmaComparison _ fun Ê ↦ ?_
  have hiX : PreservesColimitsOfShape (Discrete α)
      (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))) := inferInstance
  have hiS : PreservesColimitsOfShape (Discrete α)
      (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := S.Modules)
        (SheafOfModules.isQuasicoherent S.ringCatSheaf))) := inferInstance
  have hRf : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
      (fun k ↦ (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))).obj (Ê k))) :=
    isIso_sigmaComparison_of_isQuasicoherent f _ fun k i ↦ (Ê k).2 i
  have hiXc : IsIso (sigmaComparison (ObjectProperty.ι
      (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))) Ê) :=
    isIso_sigmaComparison_of_preservesColimit _ Ê hiX.preservesColimit
  have hcomp := isIso_sigmaComparison_comp_of_isIso (ObjectProperty.ι
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf))) (DCAG.Duality.derivedPushforward f) Ê
  have hiSc : IsIso (sigmaComparison (ObjectProperty.ι
      (DerivedCategoryB.derivedCategoryB (A := S.Modules)
        (SheafOfModules.isQuasicoherent S.ringCatSheaf)))
      (fun k ↦ (DCAG.Duality.quasiCoherentDerivedPushforward f hpush).obj (Ê k))) :=
    isIso_sigmaComparison_of_preservesColimit _ _ hiS.preservesColimit
  exact isIso_sigmaComparison_of_isIso_comp
    (DCAG.Duality.quasiCoherentDerivedPushforward f hpush)
    (ObjectProperty.ι (DerivedCategoryB.derivedCategoryB (A := S.Modules)
      (SheafOfModules.isQuasicoherent S.ringCatSheaf))) Ê inferInstance hcomp hiSc

end DCAG.Duality.DerivedPushforward.LocallySmall

namespace DCAG.Duality.DerivedPushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f] [CompactSpace Y]

/-- **`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct sums** ([Stacks, Tag 08DZ]), for
`f : X ⟶ Y` quasi-compact and quasi-separated with `Y` quasi-compact. -/
@[stacks 08DZ]
instance preservesColimitsOfShape_discrete_qcqsRestrictedDerivedPushforward (α : Type u) :
    PreservesColimitsOfShape (Discrete α) (qcqsRestrictedDerivedPushforward f) :=
  LocallySmall.preservesColimitsOfShape_discrete_quasiCoherentDerivedPushforward f _ α

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated with `Y` quasi-compact.  If
`D_QCoh(𝒪_X)` is compactly generated, then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint.
See also [Stacks, Tag 0A9E]. -/
theorem isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_isCompactlyGenerated
    (hX : IsCompactlyGenerated.{u} (DCAG.Duality.quasiCoherentDerivedCategory X)) :
    (qcqsRestrictedDerivedPushforward f).IsLeftAdjoint :=
  isLeftAdjoint_qcqsRestrictedDerivedPushforward f hX

end DCAG.Duality.DerivedPushforward

end
