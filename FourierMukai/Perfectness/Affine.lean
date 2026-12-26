/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.PushforwardShift
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.DerivedCategoryOverField
public import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.BoxProduct
public import FourierMukai.Statements.Notions
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
public import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.HomologyDirectSums
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatQuotient.FieldObjectDivision
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardQuasicoherentCohomology
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardUpperBound
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GenericFibreResidueFieldSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.DescendingFiniteTypeLimitImage
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.AffineArtinian
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackBounded
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# GL26 Lemmas 3.1 and 3.3 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3
(`sec:perfectness`), for a representative `i : Spec k ⟶ X` of a point of a quasi-separated
algebraic space `X` (`AlgebraicSpace.Representative`):

* **Lemma 3.1** (`lem:23`): `Ri_*E ∈ D^b_qc(X)` for every `E ∈ D^b_qc(Spec k)`
  (`dbqc_push_representative`); in particular `Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
  (`dbqc_push_representative_structureDerived`).
* **Lemma 3.3** (`lem:34`): if `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` then `Li^*E ∈ D^b_qc(Spec k)`
  (`dbqc_pull_representative_of_dbqc_tensorObj_push`).

## Main results

* `FourierMukai.Perfectness.dbqc_iff`: `E ∈ D^b_qc(X)` iff `E ∈ D_qc(X)` and `E ∈ D^{≥ a} ∩ D^{≤
  b}` for some `a, b`.
* `FourierMukai.Perfectness.dqc_of_iso`: `D_qc(X)` is closed under isomorphisms.
* `FourierMukai.Perfectness.dbqc_of_iso`: `D^b_qc(X)` is closed under isomorphisms.
* `FourierMukai.Perfectness.isQuasiCompact_of_isAffineHom`: an affine morphism of algebraic spaces
  is quasi-compact (AxiomMath's `isQuasiCompact_of_isAffineHom'`).
* `FourierMukai.Perfectness.isQuasiSeparated_of_isAffineHom`: an affine morphism of algebraic
  spaces is quasi-separated (it is separated, AxiomMath's `isSeparated_of_isAffineHom`).
* `FourierMukai.Perfectness.dqc_push_of_isAffineHom`: `Rf_*` maps `D_qc(X)` into `D_qc(Y)` for `f`
  affine (Stacks 08FA).
* `FourierMukai.Perfectness.isLE_push_of_isAffineHom`: `Rf_*` preserves upper bounds on `D_qc(X)`
  for `f` affine (Stacks 08D5 (2), 073H).
* `FourierMukai.Perfectness.dbqc_push_representative`: Lemma 3.1 (`lem:23`): let `X` be a
  quasi-separated algebraic space and `i : Spec k ⟶ X` a representative of a point of `X`; then
  `Ri_*E ∈ D^b_qc(X)` for every `E ∈ D^b_qc(Spec k)`.
* `FourierMukai.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push`: Lemma 3.3
  (`lem:34`): let `X` be a quasi-separated algebraic space and `i : Spec k ⟶ X` a representative
  of a point of `X`; if `E ∈ D_qc(X)` and `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`, then `Li^*E ∈
  D^b_qc(Spec k)`.

## Implementation notes

### Proofs

`i` is affine because `X` is quasi-separated (Stacks 09TF, AxiomMath's
`isAffineHom_of_isArtinianRing`, imported).  For an affine `f`, `Rf_*` maps `D_qc` into `D_qc`
(Stacks 08FA, an affine morphism being quasi-compact and separated), preserves upper bounds on
`D_qc` (Stacks 08D5 (2), 073H:
`AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`) and lower bounds
(`AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward`); so
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`.  Lemma 3.1 follows, because an object of `D^b_qc(Spec k)` is a finite
direct sum of shifts of direct sums of copies of `𝒪_{Spec k}`
(`FourierMukai/ForStacks/AlgebraicGeometry/Spaces/DerivedCategoryOverField.lean`), and `Ri_*`
commutes with direct sums on `D_qc` (Stacks 08FB).

Lemma 3.3 combines the projection formula `Ri_*Li^*E ≅ E ⊗^L Ri_*𝒪_{Spec k}` (Stacks 08IN,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`) with the fact that `Ri_*` *reflects*
boundedness on `D_qc`.  The reflection is `isLE_of_isLE_push` / `isGE_of_isGE_push`: for `F ∈ D_qc`
and `Rf_*F ∈ D^{≤ b}`, the truncation triangle `τ^{≤ b}F → F → τ^{≥ b+1}F →` is sent by the exact
functor `Rf_*` to a triangle whose third term lies in `D^{≤ b} ∩ D^{≥ b+1}`, hence vanishes, so
`τ^{≥ b+1}F = 0` by the conservativity of `Rf_*` on `D_qc` for affine `f`
(`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`, which is GL26
Lemma 3.2 for an affine morphism); dually for lower bounds.

### Formal statements

* The field `k` of a representative is one whose spectrum lies in the site (AxiomMath's model of
  `|X|`, see `FourierMukai/Statements/Notions.lean`).

The proofs use AxiomMath's
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`,
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`, and
`AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`,
`AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward`.

## References

* [GL26] Lemmas 3.1, 3.2 and 3.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 08D5, 08FA, 08FB, 08IN, 09TF.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

open FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Bounded objects -/

section Bounded

variable {X : AlgebraicSpaces B S hS}

/-- `E ∈ D^b_qc(X)` iff `E ∈ D_qc(X)` and `E ∈ D^{≥ a} ∩ D^{≤ b}` for some `a, b`. -/
theorem dbqc_iff (E : D B S hS X) :
    Dbqc X E ↔ (∃ a b : ℤ, E.IsGE a ∧ E.IsLE b) ∧ Dqc X E := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩
    exact ⟨⟨a, b, (DerivedCategory.isGE_iff E a).2 ha, (DerivedCategory.isLE_iff E b).2 hb⟩, hq⟩
  · rintro ⟨⟨a, b, ha, hb⟩, hq⟩
    exact ⟨⟨⟨a, fun n hn ↦ DerivedCategory.isZero_of_isGE E a n hn⟩,
      ⟨b, fun n hn ↦ DerivedCategory.isZero_of_isLE E b n hn⟩⟩, hq⟩

/-- `D_qc(X)` is closed under isomorphisms. -/
theorem dqc_of_iso {E F : D B S hS X} (e : E ≅ F) (hE : Dqc X E) : Dqc X F := fun n ↦
  (SheafOfModules.isQuasicoherentOnSite _).prop_of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso e) (hE n)

/-- `D^b_qc(X)` is closed under isomorphisms. -/
theorem dbqc_of_iso {E F : D B S hS X} (e : E ≅ F) (hE : Dbqc X E) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  exact (dbqc_iff F).2 ⟨⟨a, b, DerivedCategory.TStructure.t.isGE_of_iso e a,
    DerivedCategory.TStructure.t.isLE_of_iso e b⟩, dqc_of_iso e hq⟩

/-- The truncation `τ^{≤ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncLE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncLE n).obj E) := fun i ↦
  Stacks.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

/-- The truncation `τ^{≥ n}E` of `E ∈ D_qc(X)` lies in `D_qc(X)`. -/
theorem dqc_truncGE {E : D B S hS X} (hE : Dqc X E) (n : ℤ) :
    Dqc X ((DerivedCategory.TStructure.t.truncGE n).obj E) := fun i ↦
  Stacks.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj
    (SheafOfModules.isQuasicoherentOnSite _) E hE n i

end Bounded

/-! ### The derived direct image along an affine morphism -/

section Affine

variable {X Y : AlgebraicSpaces B S hS}

/-- An affine morphism of algebraic spaces is quasi-compact (AxiomMath's
`isQuasiCompact_of_isAffineHom'`). -/
theorem isQuasiCompact_of_isAffineHom (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) :
    IsQuasiCompact B S hS f.hom :=
  isQuasiCompact_of_isAffineHom' B S hS f.hom X.2 Y.2 hf

/-- An affine morphism of algebraic spaces is quasi-separated (it is separated, AxiomMath's
`isSeparated_of_isAffineHom`). -/
theorem isQuasiSeparated_of_isAffineHom (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) :
    IsQuasiSeparated B S hS f.hom :=
  isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f.hom X.2 Y.2 hf)

/-- `Rf_*` maps `D_qc(X)` into `D_qc(Y)` for `f` affine (Stacks 08FA). -/
theorem dqc_push_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) :
    Dqc Y ((push f).obj E) :=
  AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f
    (isQuasiCompact_of_isAffineHom f hf) (isQuasiSeparated_of_isAffineHom f hf) E hE

/-- `Rf_*` preserves upper bounds on `D_qc(X)` for `f` affine (Stacks 08D5 (2), 073H). -/
theorem isLE_push_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) (b : ℤ)
    (hb : E.IsLE b) : ((push f).obj E).IsLE b := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf
    (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E (fun i ↦ hE i) b hb
  rw [DerivedCategory.isLE_iff] at h ⊢
  exact fun q hq ↦ (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- `Rf_*` preserves lower bounds, for every `f`. -/
theorem isGE_push (f : X ⟶ Y) (E : D B S hS X) (a : ℤ)
    (ha : E.IsGE a) : ((push f).obj E).IsGE a := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward B S hS f
    (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E a ha
  rw [DerivedCategory.isGE_iff] at h ⊢
  exact fun q hq ↦ (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- **`Rf_*𝒪_X ∈ D^b_qc(Y)` for `f` affine**: `R^jf_*𝒪_X = 0` for `j ≠ 0`. -/
theorem dbqc_push_structureDerived_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) :
    Dbqc Y ((push f).obj (structureDerived X)) := by
  have hq : Dqc X (structureDerived X) :=
    Space.qcohDerived_singleFunctor_structureModule (X := X.1) (hX := X.2)
  exact (dbqc_iff _).2 ⟨⟨0, 0, isGE_push f _ 0 inferInstance,
    isLE_push_of_isAffineHom f hf hq 0 inferInstance⟩, dqc_push_of_isAffineHom f hf hq⟩

/-- `A ∈ D^{≤ b}` gives `A[1] ∈ D^{≤ b}`. -/
theorem isLE_shift_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ) (h : A.IsLE b) :
    (A⟦(1 : ℤ)⟧).IsLE b := by
  have : (A⟦(1 : ℤ)⟧).IsLE (b - 1) := DerivedCategory.TStructure.t.isLE_shift A b 1 (b - 1)
  exact DerivedCategory.TStructure.t.isLE_of_le _ (b - 1) b

/-- `A ∈ D^{≥ a}` gives `A[-1] ∈ D^{≥ a}`. -/
theorem isGE_shift_neg_one {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (a : ℤ)
    (h : A.IsGE a) : (A⟦(-1 : ℤ)⟧).IsGE a := by
  have : (A⟦(-1 : ℤ)⟧).IsGE (a + 1) := DerivedCategory.TStructure.t.isGE_shift A a (-1) (a + 1)
  exact DerivedCategory.TStructure.t.isGE_of_ge _ a (a + 1)

/-- An object of `D^{≤ b} ∩ D^{≥ b + 1}` is zero. -/
theorem isZero_of_isLE_of_isGE {Z : AlgebraicSpaces B S hS} (A : D B S hS Z) (b : ℤ)
    (h₁ : A.IsLE b) (h₂ : A.IsGE (b + 1)) : IsZero A :=
  DerivedCategory.TStructure.t.isZero A b (b + 1)

/-- **`Rf_*` reflects upper bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≤ b}` then `F ∈ D^{≤ b}`. -/
theorem isLE_of_isLE_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (b : ℤ)
    (h : ((push f).obj F).IsLE b) : F.IsLE b := by
  set F₁ := (DerivedCategory.TStructure.t.truncLE b).obj F
  set F₃ := (DerivedCategory.TStructure.t.truncGE (b + 1)).obj F
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished b (b + 1) rfl F
  have hT' := rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₁ : ((push f).obj F₁).IsLE b :=
    isLE_push_of_isAffineHom f hf (dqc_truncLE hF b) b inferInstance
  have hle : ((push f).obj F₃).IsLE b :=
    DerivedCategory.TStructure.t.isLE₂ _ hT' b h (isLE_shift_one _ b h₁)
  have hz : IsZero ((push f).obj F₃) :=
    isZero_of_isLE_of_isGE _ b hle (isGE_push f F₃ (b + 1) inferInstance)
  exact (DerivedCategory.TStructure.t.isLE_iff_isZero_truncGE_obj b (b + 1) rfl F).2
    (AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS f hf F₃
      (dqc_truncGE hF (b + 1)) hz)

/-- Step of `isGE_of_isGE_push`: if `Rf_*F ∈ D^{≥ c + 1}` then `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}`
(the triangle `(Rf_*τ^{≥ c+1}F)[-1] → Rf_*τ^{≤ c}F → Rf_*F →`). -/
theorem isGE_push_truncLE (f : X ⟶ Y) {F : D B S hS X}
    (c : ℤ) (h : ((push f).obj F).IsGE (c + 1)) :
    ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1) := by
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished c (c + 1) rfl F
  have hT' := inv_rot_of_distTriang _ ((push f).map_distinguished _ hT)
  have h₃ : ((push f).obj ((DerivedCategory.TStructure.t.truncGE (c + 1)).obj F)).IsGE (c + 1) :=
    isGE_push f _ (c + 1) inferInstance
  exact DerivedCategory.TStructure.t.isGE₂ _ hT' (c + 1) (isGE_shift_neg_one _ (c + 1) h₃) h

/-- Step of `isGE_of_isGE_push`: if `Rf_*τ^{≤ c}F ∈ D^{≥ c + 1}` then `τ^{≤ c}F = 0`, so
`F ∈ D^{≥ c + 1}`. -/
theorem isGE_succ_of_truncLE (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom)
    {F : D B S hS X} (hF : Dqc X F) (c : ℤ)
    (hge : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsGE (c + 1)) :
    F.IsGE (c + 1) := by
  have hle : ((push f).obj ((DerivedCategory.TStructure.t.truncLE c).obj F)).IsLE c :=
    isLE_push_of_isAffineHom f hf (dqc_truncLE hF c) c inferInstance
  have hz0 := isZero_of_isLE_of_isGE _ c hle hge
  have hz : IsZero ((DerivedCategory.TStructure.t.truncLE c).obj F) :=
    AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom B S hS f hf _
      (dqc_truncLE hF c) hz0
  exact (DerivedCategory.TStructure.t.isGE_iff_isZero_truncLE_obj c (c + 1) rfl F).2 hz

/-- **`Rf_*` reflects lower bounds on `D_qc` for `f` affine**: if `F ∈ D_qc(X)` and
`Rf_*F ∈ D^{≥ a}` then `F ∈ D^{≥ a}`. -/
theorem isGE_of_isGE_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F) (a : ℤ)
    (h : ((push f).obj F).IsGE a) : F.IsGE a := by
  have e : a - 1 + 1 = a := by lia
  rw [← e] at h ⊢
  exact isGE_succ_of_truncLE f hf hF (a - 1) (isGE_push_truncLE f (a - 1) h)

/-- **`Rf_*` reflects `D^b_qc` for `f` affine**: if `F ∈ D_qc(X)` and `Rf_*F ∈ D^b_qc(Y)` then
`F ∈ D^b_qc(X)`. -/
theorem dbqc_of_dbqc_push (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {F : D B S hS X} (hF : Dqc X F)
    (h : Dbqc Y ((push f).obj F)) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (dbqc_iff _).1 h
  exact (dbqc_iff F).2 ⟨⟨a, b, isGE_of_isGE_push f hf hF a ha,
    isLE_of_isLE_push f hf hF b hb⟩, hF⟩

end Affine

/-! ### Direct sums of copies of an object -/

section DirectSums

variable {X Y : AlgebraicSpaces B S hS}

attribute [local instance 20000] isGrothendieckAbelian_modules_ringUniverse
attribute [local instance] Stacks.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- If `Hⁿ(E) = 0`, then `Hⁿ` vanishes on every direct sum of copies of `E`. -/
theorem isZero_homology_sigma {E : D B S hS X} {n : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E))
    (I : Type u) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
      (∐ fun _ : I ↦ E)) := by
  have hF : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) :=
    Stacks.Duality.preservesColimitsOfShape_derivedHomologyFunctor _ n
  obtain ⟨hc⟩ := hF.preservesColimit.preserves (coproductIsCoproduct fun _ : I ↦ E)
  exact (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun _ ↦ h.eq_of_src _ _)

/-- `D^b_qc(X)` contains the direct sums of copies of each of its objects: cohomology commutes
with direct sums, and direct sums of quasi-coherent modules are quasi-coherent. -/
theorem dbqc_sigma {E : D B S hS X} (hE : Dbqc X E) (I : Type u) : Dbqc X (∐ fun _ : I ↦ E) := by
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X I
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := hE
  exact ⟨⟨⟨a, fun n hn ↦ isZero_homology_sigma (ha n hn) I⟩,
    ⟨b, fun n hn ↦ isZero_homology_sigma (hb n hn) I⟩⟩,
    (QcohDerived B S hS X).prop_colimit (Discrete.functor fun _ : I ↦ E) fun _ ↦ hq⟩

/-- `Rf_*` maps a direct sum of copies of `E ∈ D_qc(X)` into `D^b_qc(Y)` if it does so with `E`,
for `f` affine: `Rf_*` commutes with direct sums on `D_qc(X)` (Stacks 08FB). -/
theorem dbqc_push_sigma (f : X ⟶ Y) (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X}
    (hE : Dqc X E) (h : Dbqc Y ((push f).obj E)) (I : Type u) :
    Dbqc Y ((push f).obj (∐ fun _ : I ↦ E)) := by
  have : PreservesColimit (Discrete.functor fun _ : I ↦ E) (push f) :=
    preservesColimit_derivedModulePushforward B S hS f
      (isQuasiCompact_of_isAffineHom f hf) (isQuasiSeparated_of_isAffineHom f hf)
      (fun _ : I ↦ E) fun _ ↦ hE
  exact dbqc_of_iso (PreservesCoproduct.iso (push f) fun _ : I ↦ E).symm (dbqc_sigma h I)

/-- A direct sum of modules placed in degree `n` is the direct sum of the modules placed in degree
`n`. -/
theorem preservesCoproducts_singleFunctor (X : AlgebraicSpaces B S hS) (I : Type u) (n : ℤ) :
    PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) := by
  have := Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts
    (Space.Modules.{u, u} B S hS X.1 X.2) I
  have : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.single _ (ComplexShape.up ℤ) n))
  exact preservesColimitsOfShape_of_natIso
    (DerivedCategory.singleFunctorIsoCompQ (Space.Modules.{u, u} B S hS X.1 X.2) n).symm

/-- `Rf_*(𝒪_X^{(I)}[-n]) ∈ D^b_qc(Y)` for `f` affine: `𝒪_X^{(I)}[-n]` is a shift of a direct sum of
copies of `𝒪_X`, and `Rf_*𝒪_X ∈ D^b_qc(Y)`. -/
theorem dbqc_push_single_sigma_structureModule (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) (I : Type u) (n : ℤ) :
    Dbqc Y ((push f).obj ((DerivedCategory.singleFunctor _ n).obj
      (∐ fun _ : I ↦ structureModule X))) := by
  have := preservesCoproducts_singleFunctor X I 0
  have : (Dbqc Y).IsTriangulated :=
    DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite Y)
  let e : (DerivedCategory.singleFunctor _ n).obj (∐ fun _ : I ↦ structureModule X) ≅
      (∐ fun _ : I ↦ structureDerived X)⟦-n⟧ :=
    ((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by lia)).symm.app _ ≪≫
      (shiftFunctor _ (-n)).mapIso
        (PreservesCoproduct.iso (DerivedCategory.singleFunctor _ 0) fun _ : I ↦ structureModule X)
  exact dbqc_of_iso ((push f).mapIso e ≪≫ ((push f).commShiftIso (-n)).app _).symm
    ((Dbqc Y).le_shift (-n) _ (dbqc_push_sigma f hf
      (Space.qcohDerived_singleFunctor_structureModule (X := X.1) (hX := X.2))
      (dbqc_push_structureDerived_of_isAffineHom f hf) I))

end DirectSums

/-! ### Representatives of points are affine -/

section Representatives

variable {X : AlgebraicSpaces B S hS}

/-- **A representative `Spec k ⟶ X` of a point of a quasi-separated algebraic space is
affine** (Stacks 09TF, AxiomMath's `isAffineHom_of_isArtinianRing`; GL26 uses it in the proofs of
Lemmas 3.1, 3.3 and 3.6). -/
theorem isAffineHom_representative
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) :
    Space.IsAffineHom B S hS x.hom.hom :=
  isAffineHom_of_isArtinianRing B S hS B.contains_terminal X.1 X.2 hXqs (CommRingCat.of x.carrier)
    x.contained
    ⟨x.toBase⟩ (yonedaEquiv.symm x.value)

end Representatives

/-! ### Lemma 3.1 -/

section Lemma31

variable {X : AlgebraicSpaces B S hS}

/-- **Lemma 3.1** (`lem:23`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  Then `Ri_*E ∈ D^b_qc(X)` for every
`E ∈ D^b_qc(Spec k)`.

The morphism `i` is affine (Stacks 09TF), so `R^ji_*𝒪_{Spec k} = 0` for `j ≠ 0` and
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` (`dbqc_push_structureDerived_of_isAffineHom`).  Every
`E ∈ D^b_qc(Spec k)` is a finite direct sum of shifts of direct sums of copies of `𝒪_{Spec k}`
(`AlgebraicGeometry.Space.exists_iso_biproduct_single_sigma_structureModule_of_isField`), `Ri_*`
maps each summand into `D^b_qc(X)` (`dbqc_push_single_sigma_structureModule`), and `D^b_qc(X)` is
closed under finite direct sums.

Source statement: Let $X$ be a quasi-separated algebraic space. Then $\mathbf{R}i_\ast E\in
D^b_{\operatorname{qc}}(X)$ for all $E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ where
$i\colon \operatorname{Spec}(k) \to X$ represents some $p\in |X|$. -/
@[paper GL26 "lem:23"]
theorem dbqc_push_representative
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X)
    {E : D B S hS x.space} (hE : Dbqc x.space E) : Dbqc X ((push x.hom).obj E) := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  have hk : IsField Γ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1), ⊤) :=
    AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (x.siteObject B S hS X.1)) :=
    isAffine_toScheme_obj_siteObject B S hS x
  have : (Dbqc X).IsTriangulated :=
    DerivedCategoryB.derivedCategoryBBounded_isTriangulated _ (isWeakSerre_isQuasicoherentOnSite X)
  have : (Dbqc X).IsClosedUnderIsomorphisms := ⟨dbqc_of_iso⟩
  have := push_isTriangulated x.hom
  have hadd : (push x.hom).Additive := Functor.IsTriangulated.instAdditive _
  exact prop_obj_of_forall_prop_obj_single_sigma_structureModule_of_isField
    (x.siteObject B S hS X.1) hk (Dbqc X) (push x.hom) hadd
    (fun I n ↦ dbqc_push_single_sigma_structureModule x.hom (isAffineHom_representative hXqs x)
      I n)
    E hq a b ha hb

/-- `𝒪_X[0] ∈ D^b_qc(X)` (Stacks 03DL(6) for `𝒪_X`,
`AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`). -/
theorem dbqc_structureDerived (Y : AlgebraicSpaces B S hS) : Dbqc Y (structureDerived Y) :=
  (dbqc_iff _).2 ⟨⟨0, 0, inferInstance, inferInstance⟩,
    Space.qcohDerived_singleFunctor_structureModule (X := Y.1) (hX := Y.2)⟩

/-- **Lemma 3.1** (`lem:23`) for `E = 𝒪_{Spec k}`, the case GL26 uses afterwards:
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`. -/
theorem dbqc_push_representative_structureDerived
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) :
    Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
  dbqc_push_structureDerived_of_isAffineHom x.hom (isAffineHom_representative hXqs x)

end Lemma31

/-! ### Lemma 3.3 -/

section Lemma33

variable {X : AlgebraicSpaces B S hS}

/-- The projection formula for a representative: `E ⊗^L Ri_*𝒪_{Spec k} ≅ Ri_*Li^*E` for
`E ∈ D_qc(X)` (Stacks 08IN for the affine, hence quasi-compact and quasi-separated, `i`; the
braiding of `⊗^L`; `𝒪 ⊗^L K ≅ K`). -/
def projectionIso
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) (E : D B S hS X)
    (hE : Dqc X E) :
    tensorObj E ((push x.hom).obj (structureDerived x.space)) ≅
      (push x.hom).obj ((pull x.hom).obj E) :=
  have hi := isAffineHom_representative hXqs x
  haveI := isIso_smallEtaleProjectionFormulaMap B S hS x.hom
    (isQuasiCompact_of_isAffineHom x.hom hi)
    (isQuasiSeparated_of_isAffineHom x.hom hi) (structureDerived x.space)
      (Space.qcohDerived_singleFunctor_structureModule (X := x.space.1)
      (hX := x.space.2)) E hE
  ((tensorBraiding X).app E).app _ ≪≫
    asIso (smallEtaleProjectionFormulaMap B S hS x.hom (structureDerived x.space) E) ≪≫
    (push x.hom).mapIso (leftUnitIso _)

/-- **Lemma 3.3** (`lem:34`): let `X` be a quasi-separated algebraic space and
`i : Spec k ⟶ X` a representative of a point of `X`.  If `E ∈ D_qc(X)` and
`E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`, then `Li^*E ∈ D^b_qc(Spec k)`.

The proof is GL26's: the
projection formula gives `Ri_*Li^*E ∈ D^b_qc(X)`, and `Ri_*` reflects boundedness on `D_qc` since
`i` is affine.

Source statement: Let $X$ be a quasi-separated algebraic space. Suppose $i\colon
\operatorname{Spec}(k) \to X$ represents some $p\in |X|$. If $E\in D_{\operatorname{qc}}(X)$
satisfies $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)} \in
D^b_{\operatorname{qc}}(X)$, then $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$. -/
@[paper GL26 "lem:34"]
theorem dbqc_pull_representative_of_dbqc_tensorObj_push
    (hXqs : IsQuasiSeparatedSpace X) (x : Representative X) {E : D B S hS X}
    (hE : Dqc X E) (h : Dbqc X (tensorObj E ((push x.hom).obj (structureDerived x.space)))) :
    Dbqc x.space ((pull x.hom).obj E) :=
  dbqc_of_dbqc_push x.hom (isAffineHom_representative hXqs x)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E hE)
      (dbqc_of_iso (projectionIso hXqs x E hE) h)

end Lemma33

end FourierMukai.Perfectness
