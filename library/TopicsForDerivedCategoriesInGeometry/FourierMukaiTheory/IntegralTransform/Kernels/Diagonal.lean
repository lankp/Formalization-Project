/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.MoreOnAlgebra.HomComplex.TargetShift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatExactPairing
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationOfSubsingleton
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowCoreflection
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.Categories.Adjunction.CounitMatesComposition
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
public import TriangulatedCategories.Mates.Section
public import AlgebraicSpaceTheory.FormalAlgebraicSpaces.PresheafPullbacks

/-!
# GL26 Lemma 2.25 (`lem:funct_on_kernel`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.5,
`sec:funct_on_kernel`, **Lemma 2.25**: for a proper morphism `f : Y → S` of algebraic spaces, with
diagonal `Δ : Y → Y ×_S Y`,

`Φ_{RΔ_* 𝒪_Y} ≅ id_{D_qc(Y)}`.

## Main definitions

* `DCAG.IntegralTransform.sectionPullIso`: `Lp^* ⋙ LΔ^* ≅ 𝟭`, from `L(Δ ≫ p)^* ≅ LΔ^*Lp^*`
  (Stacks 0D6D), `Δ ≫ p = 𝟙` and `L(𝟙)^* ≅ 𝟭`.
* `DCAG.IntegralTransform.sectionPushIso`: `RΔ_* ⋙ Rq_* ≅ 𝟭`, from `R(Δ ≫ q)_* ≅ Rq_*RΔ_*`
  (Stacks 0D6E), `Δ ≫ q = 𝟙` and `R(𝟙)_* ≅ 𝟭`.
* `DCAG.IntegralTransform.pullPushTensorStructureIso`: third step: the unit law and
  pseudofunctoriality, `Rq_*RΔ_*(𝒪_Y ⊗ LΔ^*Lp^*(-)) ≅ R(qΔ)_*L(pΔ)^* = 𝟭`.
* `DCAG.IntegralTransform.sectionTrans`: the transform with kernel `RΔ_*𝒪_Y`, for a
  section `Δ : Y ⟶ W` of `p, q : W ⟶ Y`: the comparison `Rq_*(Lp^*(-) ⊗^L RΔ_*𝒪_Y) ⟶ 𝟭` on
  `D(𝒪_Y)`.
* `DCAG.IntegralTransform.diagTrans`: the comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` on `D(𝒪_Y)` ([GL26,
  Lemma 2.25]): `sectionTrans` for the diagonal.

## Main results

* `DCAG.IntegralTransform.isPullback_diagonal_hom`: the diagonal of `AlgebraicSpaces` is
  the presheaf diagonal: up to the identification of `Y ×_{S'} Y` with the presheaf fibre product
  (Stacks 02X2): the square with `𝟙`, the diagonal of `f` in `AlgebraicSpaces B S hS`, the
  diagonal of the underlying morphism of presheaves `f.hom` and the comparison isomorphism is
  cartesian.
* `DCAG.IntegralTransform.isQuasiCompact_diagonal`: the diagonal `Δ : Y ⟶ Y ×_{S'} Y` of a
  proper morphism is quasi-compact: up to the identification of `Y ×_{S'} Y` with the presheaf
  fibre product (`isPullback_diagonal_hom`), it is the presheaf diagonal, a closed immersion,
  hence quasi-compact (Stacks 04CG).
* `DCAG.IntegralTransform.isQuasiSeparated_diagonal`: the diagonal is quasi-separated: it
  is a monomorphism (`Δ ≫ p₁ = 𝟙`), and monomorphisms are quasi-separated (AxiomMath's
  `isQuasiSeparated_of_mono`).
* `DCAG.IntegralTransform.conjugateEquiv_sectionPullIso_hom`: `Lq^* ⋙ LΔ^* ≅ 𝟭` and `RΔ_*
  ⋙ Rq_* ≅ 𝟭` are conjugate.

## Implementation notes

The proof uses AxiomMath's `isIso_smallEtaleProjectionFormulaMap` (Stacks 08IN) and
`derivedQuasicoherent_smallEtaleDerivedModulePullback` (Stacks 08F4).

### Formal statements

* "`Φ ≅ id_{D_qc(Y)}`" is rendered as an isomorphism of functors `D_qc(Y) ⥤ D(𝒪_Y)`,
  `(Dqc Y).ι ⋙ Φ_{RΔ_*𝒪_Y} ≅ (Dqc Y).ι` (`diagKernelTransformIso`); since `(Dqc Y).ι` is fully
  faithful, this is the same as an isomorphism of the induced functor `D_qc(Y) ⥤ D_qc(Y)` with the
  identity (`diagKernelTransformIsoQc`).
* The base `S` of GL26 is an object `S'` of `AlgebraicSpaces B S hS`
  (`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Statements.lean`, common
  conventions); `Y ×_{S'} Y` is `pullback f f` and `Δ`
  is Mathlib's `pullback.diagonal f`.

## References

* [GL26] Lemma 2.25.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 04CG, 08F4, 08IN, 0D6D, 0D6E.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.CategoricalPreliminaries

open DCAG.AlgebraicSpace DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-! ### The diagonal is quasi-compact and quasi-separated -/

/-- **The diagonal of `AlgebraicSpaces` is the presheaf diagonal** up to the identification of
`Y ×_{S'} Y` with the presheaf fibre product (Stacks 02X2): the square with `𝟙`, the diagonal of
`f` in `AlgebraicSpaces B S hS`, the diagonal of the underlying morphism of presheaves `f.hom` and
the comparison isomorphism is cartesian.  Used to transport properties of the presheaf diagonal
(a closed immersion for `f` separated) to `pullback.diagonal f`. -/
theorem isPullback_diagonal_hom :
    IsPullback (𝟙 Y.obj) (pullback.diagonal f).hom (pullback.diagonal f.hom)
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f)).isoPullback.hom := by
  have hP := AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f)
  have hw : (pullback.diagonal f).hom ≫ hP.isoPullback.hom = pullback.diagonal f.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.diagonal_fst,
        ← ObjectProperty.FullSubcategory.comp_hom, pullback.diagonal_fst,
        ObjectProperty.FullSubcategory.id_hom]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.diagonal_snd,
        ← ObjectProperty.FullSubcategory.comp_hom, pullback.diagonal_snd,
        ObjectProperty.FullSubcategory.id_hom]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hw]⟩

/-- The diagonal `Δ : Y ⟶ Y ×_{S'} Y` of a proper morphism is quasi-compact: up to the
identification of `Y ×_{S'} Y` with the presheaf fibre product (`isPullback_diagonal_hom`), it is
the presheaf diagonal, a closed immersion, hence quasi-compact (Stacks 04CG). -/
theorem isQuasiCompact_diagonal (hf : IsProperHom f) :
    IsQuasiCompact B S hS (pullback.diagonal f).hom :=
  isQuasiCompact_of_isPullback B S hS (isPullback_diagonal_hom f)
    (isQuasiCompact_of_isClosedImmersion' B S hS hf.1)

/-- The diagonal is quasi-separated: it is a monomorphism (`Δ ≫ p₁ = 𝟙`), and monomorphisms are
quasi-separated (AxiomMath's `isQuasiSeparated_of_mono`). -/
theorem isQuasiSeparated_diagonal :
    IsQuasiSeparated B S hS (pullback.diagonal f).hom := by
  have h : (pullback.diagonal f).hom ≫ (pullback.fst f f).hom = 𝟙 Y.obj := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, pullback.diagonal_fst,
      ObjectProperty.FullSubcategory.id_hom]
  exact isQuasiSeparated_of_mono B S hS _ (mono_of_mono_fac h)

/-! ### The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭` -/

section Section

variable {W : AlgebraicSpaces B S hS} (Δ : Y ⟶ W) (p q : W ⟶ Y) (hp : Δ ≫ p = 𝟙 Y)
  (hq : Δ ≫ q = 𝟙 Y)

/-- `Lp^* ⋙ LΔ^* ≅ 𝟭`, from `L(Δ ≫ p)^* ≅ LΔ^*Lp^*` (Stacks 0D6D), `Δ ≫ p = 𝟙` and
`L(𝟙)^* ≅ 𝟭`. -/
def sectionPullIso : pull p ⋙ pull Δ ≅ 𝟭 (D B S hS Y) :=
  (pullPushData B S hS).sectionPullIso Δ p hp

/-- The identification `Lp^* ⋙ LΔ^* ≅ 𝟭` is the one of AxiomMath's canonical datum. -/
theorem sectionPullIso_eq : sectionPullIso Δ p hp = pullCompPullIso Δ p hp := by
  have h : sectionPullIso Δ p hp = (pullComp B S hS Δ p).symm ≪≫ eqToIso (by rw [hp]) ≪≫
      (DerivedPullbackComposition.canonical B S hS).idIso Y :=
    PullPushData.sectionPullIso_eq _ Δ p hp
  have h' : pullCompPullIso Δ p hp =
      (DerivedPullbackComposition.canonical B S hS).iso Δ p (𝟙 Y) hp ≪≫
        (DerivedPullbackComposition.canonical B S hS).idIso Y :=
    pullCompPullIso_eq Δ p hp
  rw [h, h', canonical_iso_eq Δ p (𝟙 Y) hp, pullComp_symm, Iso.trans_assoc]

/-- `Lp^* ⋙ LΔ^* ≅ 𝟭` is that of the pullback data of algebraic spaces. -/
theorem sectionPullIso_eq_pullPushData :
    sectionPullIso Δ p hp = (pullPushData B S hS).sectionPullIso Δ p hp :=
  rfl

/-- `RΔ_* ⋙ Rq_* ≅ 𝟭`, from `R(Δ ≫ q)_* ≅ Rq_*RΔ_*` (Stacks 0D6E), `Δ ≫ q = 𝟙` and
`R(𝟙)_* ≅ 𝟭`. -/
def sectionPushIso : push Δ ⋙ push q ≅ 𝟭 (D B S hS Y) :=
  (pullPushData B S hS).sectionPushIso Δ q hq

/-- `RΔ_* ⋙ Rq_* ≅ 𝟭` is that of the pullback data of algebraic spaces. -/
theorem sectionPushIso_eq :
    sectionPushIso Δ q hq = (pullPushData B S hS).sectionPushIso Δ q hq :=
  rfl

/-- `Lq^* ⋙ LΔ^* ≅ 𝟭` and `RΔ_* ⋙ Rq_* ≅ 𝟭` are conjugate. -/
theorem conjugateEquiv_sectionPullIso_hom :
    conjugateEquiv Adjunction.id ((pullPushAdj q).comp (pullPushAdj Δ))
      (sectionPullIso Δ q hq).hom = (sectionPushIso Δ q hq).inv :=
  (pullPushData B S hS).conjugateEquiv_sectionPullIso_hom Δ q hq

/-- First step: `Rq_*(Lp^*(-) ⊗ K) ≅ Rq_*(K ⊗ Lp^*(-))` for `K = RΔ_*𝒪_Y` (symmetry of `⊗^L`). -/
def spanTransformPushIso :
    spanTransform p q ((push Δ).obj (structureObj Y)) ≅
      pull p ⋙ (tensor W).obj ((push Δ).obj (structureObj Y)) ⋙ push q :=
  Functor.isoWhiskerLeft (pull p) (Functor.isoWhiskerRight
    ((tensorBraiding W).app ((push Δ).obj (structureObj Y))).symm (push q))

/-- Second step: the projection map for `Δ` at `𝒪_Y`,
`Rq_*(RΔ_*𝒪_Y ⊗ A) ⟶ Rq_*RΔ_*(𝒪_Y ⊗ LΔ^*A)` at `A = Lp^*E` (Stacks 08IN). -/
def pullTensorPushToPushTensor :
    pull p ⋙ (tensor W).obj ((push Δ).obj (structureObj Y)) ⋙ push q ⟶
      pull p ⋙ (pull Δ ⋙ (tensor Y).obj (structureObj Y) ⋙ push Δ) ⋙ push q :=
  Functor.whiskerLeft (pull p)
    (Functor.whiskerRight (projNatRight Δ (structureObj Y)) (push q))

/-- Third step: the unit law and pseudofunctoriality,
`Rq_*RΔ_*(𝒪_Y ⊗ LΔ^*Lp^*(-)) ≅ R(qΔ)_*L(pΔ)^* = 𝟭`. -/
def pullPushTensorStructureIso :
    pull p ⋙ (pull Δ ⋙ (tensor Y).obj (structureObj Y) ⋙ push Δ) ⋙ push q ≅ 𝟭 (D B S hS Y) :=
  sectionCompIso (tensorLeftUnitor Y) (sectionPushIso Δ q hq) (sectionPullIso Δ p hp)

/-- The components of `pullPushTensorStructureIso`. -/
theorem sectionStep₃_hom_app (E : D B S hS Y) :
    (pullPushTensorStructureIso Δ p q hp hq).hom.app E =
      (push q).map ((push Δ).map ((tensorLeftUnitor Y).hom.app ((pull Δ).obj ((pull p).obj E)))) ≫
        (sectionPushIso Δ q hq).hom.app ((pull Δ).obj ((pull p).obj E)) ≫
          (sectionPullIso Δ p hp).hom.app E :=
  rfl

/-- **The transform with kernel `RΔ_*𝒪_Y`**, for a section `Δ : Y ⟶ W` of `p, q : W ⟶ Y`: the
comparison `Rq_*(Lp^*(-) ⊗^L RΔ_*𝒪_Y) ⟶ 𝟭` on `D(𝒪_Y)`. -/
def sectionTrans : spanTransform p q ((push Δ).obj (structureObj Y)) ⟶ 𝟭 (D B S hS Y) :=
  (spanTransformPushIso Δ p q).hom ≫ pullTensorPushToPushTensor Δ p q ≫
    (pullPushTensorStructureIso Δ p q hp hq).hom

/-- The comparison for a section as the composite of its three steps. -/
theorem sectionTrans_eq : sectionTrans Δ p q hp hq =
    (spanTransformPushIso Δ p q).hom ≫ pullTensorPushToPushTensor Δ p q ≫
    (pullPushTensorStructureIso Δ p q hp hq).hom :=
  rfl

/-- The components of `sectionTrans`: the symmetry, the projection map and
`pullPushTensorStructureIso`. -/
theorem sectionTrans_app (E : D B S hS Y) :
    (sectionTrans Δ p q hp hq).app E =
      (push q).map (((tensorBraiding W).inv.app ((push Δ).obj (structureObj Y))).app
          ((pull p).obj E)) ≫
        (push q).map (smallEtaleProjectionFormulaMap B S hS Δ (structureObj Y)
          ((pull p).obj E)) ≫ (pullPushTensorStructureIso Δ p q hp hq).hom.app E :=
  rfl

/-- The comparison `sectionTrans` is invertible at every `E ∈ D_qc(Y)`, for `Δ` quasi-compact and
quasi-separated: its only non-invertible constituent, the projection map for `Δ` at
`(𝒪_Y, Lp^*E)`, is invertible by Stacks 08IN, since `𝒪_Y ∈ D_qc` and `Lp^*E ∈ D_qc`
(Stacks 08F4). -/
theorem isIso_sectionTrans_app (hqc : IsQuasiCompact B S hS Δ.hom)
    (hqs : IsQuasiSeparated B S hS Δ.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    IsIso ((sectionTrans Δ p q hp hq).app E) := by
  have : IsIso (smallEtaleProjectionFormulaMap B S hS Δ (structureObj Y) ((pull p).obj E)) :=
    isIso_smallEtaleProjectionFormulaMap B S hS _ hqc hqs _ (dqc_structureObj Y) _
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ E hE)
  have : IsIso ((pullTensorPushToPushTensor Δ p q).app E) :=
    inferInstanceAs (IsIso ((push q).map
      (smallEtaleProjectionFormulaMap B S hS Δ (structureObj Y) ((pull p).obj E))))
  rw [sectionTrans, NatTrans.comp_app, NatTrans.comp_app]
  infer_instance

end Section

/-- **The comparison `Φ_{RΔ_*𝒪_Y} ⟶ 𝟭`** on `D(𝒪_Y)` ([GL26, Lemma 2.25]): `sectionTrans` for the
diagonal. -/
def diagTrans : transformOver f f (diagKernel f) ⟶ 𝟭 (D B S hS Y) :=
  sectionTrans (W := pullback f f) (pullback.diagonal f) (pullback.fst f f) (pullback.snd f f)
    (pullback.diagonal_fst f) (pullback.diagonal_snd f)

/-- The comparison for the diagonal is `sectionTrans` of the two projections. -/
theorem diagTrans_eq : diagTrans f = sectionTrans (W := pullback f f) (pullback.diagonal f)
    (pullback.fst f f) (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f) :=
  rfl

/-- The comparison is invertible at every `E ∈ D_qc(Y)`, for `f` proper. -/
theorem isIso_diagTrans_app
    (hf : IsProperHom f) {E : D B S hS Y} (hE : Dqc Y E) : IsIso ((diagTrans f).app E) :=
  isIso_sectionTrans_app (W := pullback f f) (pullback.diagonal f) (pullback.fst f f)
    (pullback.snd f f) (pullback.diagonal_fst f) (pullback.diagonal_snd f)
    (isQuasiCompact_diagonal f hf) (isQuasiSeparated_diagonal f) hE

/-- **Lemma 2.25** (`lem:funct_on_kernel`), as an isomorphism: `Φ_{RΔ_*𝒪_Y} ≅ id` on `D_qc(Y)`,
rendered as `(Dqc Y).ι ⋙ Φ_{RΔ_*𝒪_Y} ≅ (Dqc Y).ι`, for a proper `f : Y ⟶ S'`.  The proof uses Stacks
08F4, 08IN. -/
def diagKernelTransformIso (hf : IsProperHom f) :
    (Dqc Y).ι ⋙ transformOver f f (diagKernel f) ≅ (Dqc Y).ι :=
  haveI : ∀ E, IsIso ((Functor.whiskerLeft (Dqc Y).ι (diagTrans f)).app E) :=
    fun E ↦ isIso_diagTrans_app f hf E.property
  haveI : IsIso (Functor.whiskerLeft (Dqc Y).ι (diagTrans f)) := NatIso.isIso_of_isIso_app _
  asIso (Functor.whiskerLeft (Dqc Y).ι (diagTrans f)) ≪≫ Functor.rightUnitor _

/-- `Φ_{RΔ_*𝒪_Y}` maps `D_qc(Y)` into `D_qc(Y)` (it is isomorphic to the identity there). -/
theorem transform_diagKernel_mem
    (hf : IsProperHom f) (E : D B S hS Y) (hE : Dqc Y E) :
    Dqc Y ((transformOver f f (diagKernel f)).obj E) :=
  dqc_of_iso ((diagKernelTransformIso f hf).app ⟨E, hE⟩).symm hE

/-- **Lemma 2.25** (`lem:funct_on_kernel`), for the induced functor `D_qc(Y) ⥤ D_qc(Y)`:
`Φ_{RΔ_*𝒪_Y}|_{D_qc} ≅ 𝟭`. -/
def diagKernelTransformIsoQc (hf : IsProperHom f) :
    (Dqc Y).lift ((Dqc Y).ι ⋙ transformOver f f (diagKernel f))
        (fun E ↦ transform_diagKernel_mem f hf E.obj E.property) ≅ 𝟭 _ :=
  ((Functor.FullyFaithful.whiskeringRight (Dqc Y).fullyFaithfulι _).preimageIso
    ((Dqc Y).liftCompιIso _ _ ≪≫ diagKernelTransformIso f hf ≪≫ (Functor.leftUnitor _).symm))

/-- **Lemma 2.25** (`lem:funct_on_kernel`), as stated: for a proper morphism `f : Y ⟶ S'` of
algebraic spaces, with diagonal `Δ : Y ⟶ Y ×_{S'} Y`, `Φ_{RΔ_*𝒪_Y} ≅ id_{D_qc(Y)}`, as an
isomorphism `(Dqc Y).ι ⋙ Φ_{RΔ_*𝒪_Y} ≅ (Dqc Y).ι` of functors on `D_qc(Y)` (equivalently,
`diagKernelTransformIsoQc`).  The proof uses AxiomMath's theorems, Stacks 08F4 and 08IN. -/
theorem nonempty_transformOver_diagKernel_iso_of_isProper
    (hf : IsProperHom f) :
    Nonempty ((Dqc Y).ι ⋙ transformOver f f (diagKernel f) ≅ (Dqc Y).ι) :=
  ⟨diagKernelTransformIso f hf⟩

end DCAG.IntegralTransform
