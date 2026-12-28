/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.RelativelyQuasiPerfect.SmallCoproducts
public import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullbackPerfect
public import FourierMukai.RelativelyQuasiPerfect.PushforwardInternalHom
public import FourierMukai.Mates.Monoidal
public import FourierMukai.Mates.PullPush.Defs
public import FourierMukai.CategoricalPreliminaries.StacksBridges
public import StacksFrontier.Homology.Devissage.CompactGeneratedNatTransLocallySmall
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import FourierMukai.Perfectness.Affine

/-!
# GL26 Proposition 5.12

Guisado Villalgordo–Lank (GL26), §5, **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): let `f : Y ⟶ X` be a
morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` `f`-quasi-perfect.  For
all `G, B ∈ D_qc(X)` the canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`,
natural in `G` and `B`, is an isomorphism
(`isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom`).

## Main definitions

* `FourierMukai.RelativelyQuasiPerfect.rhomUpper`: `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)`.
* `FourierMukai.RelativelyQuasiPerfect.rhomUpperCommShift`: `𝐑𝓗om(E, f^×(-))` commutes with the
  shifts: the structure induced, as a right adjoint, from that of `Rf_*(- ⊗^L E)` (Mathlib's
  `Adjunction.rightAdjointCommShift`).

## Main results

* `FourierMukai.RelativelyQuasiPerfect.preservesCoproducts_tensorQc`: `M ⊗^L -` preserves small
  coproducts of `D_qc(X)`: up to the symmetry of `⊗^L`, it is the left adjoint `- ⊗^L M` of the
  internal Hom.
* `FourierMukai.RelativelyQuasiPerfect.rhomUpper_isTriangulated`: `𝐑𝓗om(E, f^×(-))` is
  triangulated, as the right adjoint of the triangulated `Rf_*(- ⊗^L E)` (Mathlib's
  `Adjunction.isTriangulated_rightAdjoint`).
* `FourierMukai.RelativelyQuasiPerfect.isIso_tensorComparisonQcNatTrans_of_generator`: the
  dévissage step of Proposition 5.12 (AxiomMath's
  `isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN for the
  `LocallySmall` category `D_qc(X)`): if both sides of `tensorComparisonQcNatTrans` preserve small
  coproducts and it is invertible at every shift of a compact weak generator `P` of `D_qc(X)`, it
  is invertible.
* `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom`:
  Proposition 5.12 (`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`):
  let `f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom`,
  `X` quasi-compact) and `E ∈ D_qc(Y)` `f`-quasi-perfect; then for all `G, B ∈ D_qc(X)` the
  canonical morphism `𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))`
  (`tensorComparisonQcNatTrans`, natural in `B`) is an isomorphism.

## Implementation notes

### Formal statements

`𝐑𝓗om(E, -) = qcHom adjY E` for a coherator `adjY` of `Y` (Lemma 2.11); `f^×` is
`Duality.upperTimes`; `f` satisfies `IsQcqsHom` and `X` is quasi-compact, as in Lemma 5.11.  A
coherator `adjX` of `X` is also an argument (it exists, `coheratorAdj`; it is used only to see
that `G ⊗^L -` preserves coproducts).

The proofs use the AxiomMath theorems of Lemma 5.11
(`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`,
`AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`) and of
`isIso_tensorComparisonQc_of_perf`
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`,
`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`).

### Non-vacuity

The hypotheses of `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom` hold for `f = 𝟙`
on an affine space and `E = 0`
(`FourierMukai.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`FourierMukai.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`:
`IsQcqsHom`, quasi-compactness, coherators, `IsQuasiPerfect 𝟙 0`).

## References

* [GL26] Proposition 5.12, Lemma 2.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 09IY, 09M8, 09SN.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Shifts

variable {X : AlgebraicSpaces B S hS}

/-- `M ⊗^L -` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_right`). -/
instance instCommShiftTensorObj (M : D B S hS X) : ((AlgebraicSpace.tensor X).obj M).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_right M

/-- `M ⊗^L -` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_right`). -/
instance tensorObj_isTriangulated
    (M : D B S hS X) : ((AlgebraicSpace.tensor X).obj M).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_right M

/-- `M ⊗^L -` on `D_qc(X)` commutes with the shifts. -/
instance instCommShiftTensorQc (M : (Dqc X).FullSubcategory) : (tensorQc M).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).obj M.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X M.obj F.obj M.property
      F.property

/-- `M ⊗^L -` on `D_qc(X)` is triangulated. -/
instance tensorQc_isTriangulated (M : (Dqc X).FullSubcategory) :
    (tensorQc M).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).obj M.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X M.obj F.obj M.property
      F.property

/-- `- ⊗^L E` on `D(𝒪_X)` commutes with the shifts (AxiomMath's `commShift_left`). -/
instance instCommShiftTensorFlipObj
    (E : D B S hS X) : ((AlgebraicSpace.tensor X).flip.obj E).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_left E

/-- `- ⊗^L E` on `D(𝒪_X)` is triangulated (AxiomMath's `exact_left`). -/
instance tensorFlipObj_isTriangulated (E : D B S hS X) :
    ((AlgebraicSpace.tensor X).flip.obj E).IsTriangulated :=
  (smallEtaleDerivedTensorProduct B S hS X).exact_left E

/-- `- ⊗^L E` on `D_qc(X)` commutes with the shifts. -/
instance instCommShiftTensorQcRight (E : (Dqc X).FullSubcategory) :
    (tensorQcRight E).CommShift ℤ :=
  ObjectProperty.commShiftLift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).flip.obj E.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property
      E.property

/-- `- ⊗^L E` on `D_qc(X)` is triangulated. -/
instance tensorQcRight_isTriangulated (E : (Dqc X).FullSubcategory) :
    (tensorQcRight E).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc X).ι ⋙ (AlgebraicSpace.tensor X).flip.obj E.obj)
    fun F ↦ AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X F.obj E.obj F.property
      E.property

variable {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- `Lf^*` on `D_qc` is triangulated. -/
instance pullQc_isTriangulated : (pullQc f).IsTriangulated :=
  haveI : (pull f).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  ObjectProperty.isTriangulated_lift (Dqc Y) ((Dqc X).ι ⋙ pull f) fun E ↦
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E.obj
    E.property

/-- `Rf_*` on `D_qc` is triangulated, for `f` quasi-compact and quasi-separated. -/
instance pushQc_isTriangulated (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) : (pushQc f hfqc hfqs).IsTriangulated :=
  ObjectProperty.isTriangulated_lift (Dqc X) ((Dqc Y).ι ⋙ push f)
    fun E ↦ AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs
      E.obj E.property

end Shifts

/-! ### Natural isomorphisms of `⊗^L` on `D_qc` -/

section TensorQc

variable {X : AlgebraicSpaces B S hS}

/-- `M ⊗^L -` preserves small coproducts of `D_qc(X)`: up to the symmetry of `⊗^L`, it is the left
adjoint `- ⊗^L M` of the internal Hom.  `Duality.preservesCoproducts_tensorQcBi_obj` is the same
statement for the bifunctor `quasicoherentDerivedTensor` of AxiomMath. -/
theorem preservesCoproducts_tensorQc {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}
    (adjX : (Dqc X).ι ⊣ Q) (M : (Dqc X).FullSubcategory) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (tensorQc M) :=
  have : PreservesColimitsOfSize.{u, u} (tensorQcRight M) :=
    (tensorQcRightQcHomAdj adjX M).leftAdjoint_preservesColimits
  preservesColimitsOfShape_of_natIso (braidQc M).symm

end TensorQc

/-! ### The two sides of Proposition 5.12 as triangulated functors -/

section Canonical

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
  {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ Q) (E : (Dqc Y).FullSubcategory)

/-- `𝐑𝓗om(E, f^×(-)) : D_qc(X) ⥤ D_qc(Y)`.  An abbreviation, so that its shift structure
`rhomUpperCommShift` is found for the composite `upperTimes f hf ⋙ qcHom adjY E`. -/
abbrev rhomUpper : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  upperTimes f hf ⋙ qcHom adjY E

section Structure

/-- `𝐑𝓗om(E, f^×(-))` commutes with the shifts: the structure induced, as a right adjoint, from
that of `Rf_*(- ⊗^L E)` (Mathlib's `Adjunction.rightAdjointCommShift`). -/
@[instance_reducible]
def rhomUpperCommShift : (rhomUpper f hf adjY E).CommShift ℤ :=
  (pushTensorQcHomAdj f hf adjY E).rightAdjointCommShift ℤ

/-- `𝐑𝓗om(E, f^×(-))` is triangulated, as the right adjoint of the triangulated `Rf_*(- ⊗^L E)`
(Mathlib's `Adjunction.isTriangulated_rightAdjoint`). -/
theorem rhomUpper_isTriangulated :
    letI := rhomUpperCommShift f hf adjY E
    (rhomUpper f hf adjY E).IsTriangulated := by
  let := rhomUpperCommShift f hf adjY E
  have := (pushTensorQcHomAdj f hf adjY E).commShift_of_leftAdjoint ℤ
  exact (pushTensorQcHomAdj f hf adjY E).isTriangulated_rightAdjoint

end Structure

section Devissage

variable [HasCoproducts.{u} (Dqc X).FullSubcategory]

/-- The dévissage step of Proposition 5.12 (AxiomMath's
`isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall`, Stacks 09SN for the
`LocallySmall` category `D_qc(X)`): if both sides of `tensorComparisonQcNatTrans` preserve small
coproducts and it is invertible at every shift of a compact weak generator `P` of `D_qc(X)`, it is
invertible. -/
theorem isIso_tensorComparisonQcNatTrans_of_generator (G : (Dqc X).FullSubcategory)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (pullQc f ⋙ tensorQc ((qcHom adjY E).obj ((upperTimes f hf).obj G)))]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (tensorQc G ⋙ upperTimes f hf ⋙ qcHom adjY E)]
    (P : (Dqc X).FullSubcategory) (hPc : IsCompactObject.{u} P)
    (hgen : (ObjectProperty.singleton P).IsWeakTriangulatedGenerator)
    (hτ : ∀ n : ℤ, IsIso ((tensorComparisonQcNatTrans f
      hf adjY E G).app (P⟦n⟧))) :
    IsIso (tensorComparisonQcNatTrans f hf adjY E
      G) := by
  let := rhomUpperCommShift f hf adjY E
  have := rhomUpper_isTriangulated f hf adjY E
  have heq : ObjectProperty.ofObj (fun _ : PUnit.{u + 1} ↦ P) = ObjectProperty.singleton P := by
    ext K
    simp [ObjectProperty.ofObj_iff]
  have hgen' : ∀ K : (Dqc X).FullSubcategory,
      ((ObjectProperty.ofObj (fun _ : PUnit.{u + 1} ↦ P)).shiftClosure ℤ).rightOrthogonal K →
        IsZero K := by
    rw [heq]
    exact hgen
  have : ∀ K, IsIso ((tensorComparisonQcNatTrans f
      hf adjY E G).app K) := fun K ↦
    StacksDraft.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift_of_locallySmall
      (tensorComparisonQcNatTrans f hf adjY E G)
      (fun _ : PUnit.{u + 1} ↦ P) (fun _ ↦ hPc) hgen' (fun _ n ↦ hτ n) K
  exact NatIso.isIso_of_isIso_app _

end Devissage

end Canonical

/-! ### Proposition 5.12 -/

section Main

open FourierMukai.WeakApproximability

/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`).  Let `f : Y ⟶ X` be
a morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom`, `X` quasi-compact) and
`E ∈ D_qc(Y)` `f`-quasi-perfect.  Then for all `G, B ∈ D_qc(X)` the canonical morphism
`𝐑𝓗om(E, f^×G) ⊗^L Lf^*B ⟶ 𝐑𝓗om(E, f^×(G ⊗^L B))` (`tensorComparisonQcNatTrans`, natural in `B`) is
an isomorphism.  `𝐑𝓗om(E, -) = qcHom adjY E` for a coherator `adjY` of `Y`; a coherator `adjX` of
`X` is also an argument.  Naturality in `G` is `tensorComparisonQc_naturality_left`.

The source statement is quoted at `isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`. -/
@[paper GL26
  "prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor"
  "(isomorphism, natural in B)"]
theorem isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶
    X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory}
    (adjY : (Dqc Y).ι ⊣ Q) {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj) (G : (Dqc X).FullSubcategory) :
    IsIso (tensorComparisonQcNatTrans f hf adjY E
      G) := by
  have : HasCoproducts.{u} (Dqc X).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) X.1 X.2
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y.1 Y.2
  -- small coproducts
  have hR := (isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom
    f hf adjY E hXqc).1 hE
  have : PreservesColimitsOfSize.{u, u} (pullQc f) :=
    (pullQcPushQcAdj f hf.qc hf.qs).leftAdjoint_preservesColimits
  have hS : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (pullQc f ⋙
        tensorQc ((qcHom adjY E).obj ((upperTimes f hf).obj G))) := fun J ↦
    have := preservesCoproducts_tensorQc adjY ((qcHom adjY E).obj ((upperTimes f hf).obj G)) J
    inferInstance
  have hT' : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (tensorQc G ⋙ upperTimes f hf ⋙ qcHom adjY E) := fun J ↦
    have := preservesCoproducts_tensorQc adjX G J
    have := hR J
    inferInstance
  -- a compact generator of `D_qc(X)` (Stacks 09IY), perfect with its shifts (Stacks 09M8)
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hf.tgtQs
  have hτ : ∀ n : ℤ, IsIso ((tensorComparisonQcNatTrans f
      hf adjY E G).app (P⟦n⟧)) := by
    intro n
    have hc : IsCompactAb.{u} (P⟦n⟧) := isCompactAb_shift _ n
      ((CategoricalPreliminaries.isCompactObject_iff_isCompactAb P).1 hP.isCompactObject)
    have hp : Perf X (P⟦n⟧).obj := (isCompactAb_iff_perf hXqc hf.tgtQs (P⟦n⟧)).1 hc
    rw [tensorComparisonQcNatTrans_app]
    exact isIso_tensorComparisonQc_of_perf f hf
        adjY E G
      (P⟦n⟧) hp
  exact isIso_tensorComparisonQcNatTrans_of_generator
    f hf adjY E G P hP.isCompactObject
      ((CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff P).2
      (isZeroDetecting_of_isCompactGeneratorQc hP)) hτ

end Main

end FourierMukai.RelativelyQuasiPerfect
