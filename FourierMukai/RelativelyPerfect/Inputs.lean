/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
import FourierMukai.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineComposition
import FourierMukai.RelativelyQuasiPerfect.Inputs
import StacksFrontier.AlgebraicGeometry.Spaces.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.Separated

/-!
# Tagged AxiomMath inputs of GL26 §4 (relatively perfect complexes over algebraic spaces)

Guisado Villalgordo–Lank (GL26), §4 (`sec:relative_perfect`): the AxiomMath theorems outside the
`FourierMukaiSpaces` import list that `FourierMukai/RelativelyPerfect/` uses and that are not
already tagged elsewhere in the tree, each stated verbatim (conventions of
`results/STACKS_POLICY.md`, CLAUDE.md rule 2, `results/STACKS_POLICY.md`) and
discharged in `FourierMukaiFull` by the declaration it names.

* `AffinePushIsLEInput` — Stacks: 08F7, 073H; AxiomMath declaration:
  `AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom`; AxiomMath file:
  `Spaces/QuasicoherentDerivedPushforwardAffine.lean`
* `Tag08GBFourInput` — Stacks: 08GB (4); AxiomMath declaration:
  `AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated`; AxiomMath
  file: `Spaces/ChowLemma/SelfProdAffine.lean`
* `AffineSeparatedInput` — Stacks: 03BS (1) for affine spaces; AxiomMath declaration:
  `AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace`; AxiomMath file:
  `Spaces/DescendingProperties/Affine.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)  The first
and the third module have `StacksFrontier.RingTheory.MilnorPatching.Relative` in their import
closure, so they cannot be imported into `FourierMukaiSpaces`; the second is 566 modules beyond the
closure. `AffineSeparatedInput` is used only for non-vacuity
(`FourierMukai/RelativelyPerfect/NonVacuity.lean`).

The other inputs used by `FourierMukai/RelativelyPerfect/` are already in the tree:
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` (`results/STACKS_POLICY.md`);
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source`,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact`;
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`
(`FourierMukai/AlgebraicSpace/Supported/Basic.lean`); the AxiomMath theorems
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.isZero_of_isZero_derivedModulePushforward_of_isAffineHom`;
`QuasiPerfect.QcohTruncLEInput`, `QuasiPerfect.StructureSheafQcohInput`
(`FourierMukai/RelativelyQuasiPerfect/Inputs.lean`); `BaseChange.FlatBaseChangeInput`,
`BaseChange.Tag08INInput` (`FourierMukai/BaseChange/Inputs.lean`).

## Spelling

* Left `t`-exactness of `Rf_*` (AxiomMath's `isGE_derivedModulePushforward_obj_of_isGE`,
  `Spaces/DerivedModulePushforwardLeftTExact.lean`, outside the closure) is **not** an input: it is
  proved in `FourierMukai/RelativelyPerfect/Bounded.lean` (`isGE_push`) from AxiomMath's
  `Stacks.DerivedFunctor.isGE_totalRightDerived_obj` and `smallEtaleDerivedModulePushforwardIso`,
  both in the import closure, as AxiomMath does.
* `AffinePushIsLEInput` is AxiomMath's statement for an *arbitrary* right derived functor `RF`
  (with comparison `α`) of the direct image of modules `modulePushforward B S hS g`
  (in the import closure).  The section variables `g`, `RF`, `α` and the instance of the AxiomMath
  file are bound in AxiomMath's order.  `FourierMukai/RelativelyPerfect/QuasiAffine.lean` applies it
  to `Rg_* = Spaces.push g`, which is such a right derived functor (`pushUnit`, from AxiomMath's
  `smallEtaleDerivedModulePushforwardIso`, in the import closure).  AxiomMath's own instance for
  `derivedModulePushforward` (`isRightDerivedFunctor_derivedModulePushforward`,
  `Spaces/QuasicoherentDerivedDirectImage.lean`) is outside the closure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **`Rg_*` is right `t`-exact on `D_QCoh` for an affine morphism `g`** (Stacks 08F7, 073H): for
`g : W ⟶ Y` affine, every right derived functor `RF` of the direct image of modules, and `E` with
quasi-coherent cohomology sheaves, `E ∈ D^{≤ c}` implies `RF E ∈ D^{≤ c}`.  AxiomMath:
`AlgebraicGeometry.Space.isLE_rightDerived_modulePushforward_of_isAffineHom B S hS g RF α hg E hqc
c hE` (`Spaces/QuasicoherentDerivedPushforwardAffine.lean`), verbatim. -/
def AffinePushIsLEInput : Prop :=
  ∀ {W Y : AlgebraicSpaces B S hS} (g : W ⟶ Y)
    (RF : DerivedCategory (Space.Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Space.Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))]
    (_hg : IsAffineHom B S hS g.hom)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS W.1 W.2))
    (_hqc : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS W.1 W.2) q).obj E).IsQuasicoherentOnSite)
    (c : ℤ) (_hE : E.IsLE c), (RF.obj E).IsLE c

/-- **Stacks 08GB (4)**: a morphism from an affine algebraic space to a separated algebraic
space is affine.  AxiomMath:
`AlgebraicGeometry.Space.isAffineHom_of_isAffineSpace_source_of_isAbsolutelySeparated B S hS hZ f
hF hG` (`Spaces/ChowLemma/SelfProdAffine.lean`), verbatim (`IsAffineSpace` and
`IsAbsolutelySeparated` are in the import closure). -/
def Tag08GBFourInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (_hF : IsAffineSpace B S hS F) (_hG : IsAbsolutelySeparated B S hS hZ G),
    IsAffineHom B S hS f

/-- **An affine algebraic space is separated** (in the absolute sense of Stacks 03BS (1)).
AxiomMath: `AlgebraicGeometry.Space.isAbsolutelySeparated_of_isAffineSpace B S hS hZ hF`
(`Spaces/DescendingProperties/Affine.lean`), verbatim.  Used only for non-vacuity. -/
def AffineSeparatedInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (_hF : IsAffineSpace B S hS F), IsAbsolutelySeparated B S hS hZ F

end RelativeFM.Spaces.RelPerfect
