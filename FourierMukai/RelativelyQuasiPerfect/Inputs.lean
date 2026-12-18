/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.DqcFunctors
import StacksFrontier.CategoryTheory.Triangulated.CompactObjects.ThickSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedTensorPowersPerfect

/-!
# Tagged AxiomMath inputs of GL26 §5 (quasi-perfect objects over algebraic spaces)

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`): the AxiomMath theorems outside the
`FourierMukaiSpaces` import list that `FourierMukai/RelativelyQuasiPerfect/` uses and that are not
already tagged elsewhere in the tree, each stated verbatim (conventions of
`results/STACKS_POLICY.md`) and discharged in `FourierMukaiFull` by the declaration
it names.

* `Tag0GFIInput` — Stacks: 0GFI, (7) ⇒ (1); AxiomMath declaration:
  `AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact`; AxiomMath file:
  `Spaces/Perfect/DetectingBoundedBelow.lean`

(paths relative to `StacksFrontier/AlgebraicGeometry/`, AxiomMath commit `f56a316`.)

The other inputs used by `FourierMukai/RelativelyQuasiPerfect/` are already in the tree:
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj` (`results/STACKS_POLICY.md`),
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward` (AxiomMath),
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom`
(`FourierMukai/AlgebraicSpace/DqcFunctors.lean`),
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap` (the projection formula,
`FourierMukai/BaseChange/ComparisonMaps.lean`) and,,
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`,
`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`,
`AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`.

**Spelling.**  As, AxiomMath's
`B.contains_terminal` is bound as `hZ`, and the bodies of AxiomMath definitions of modules outside
the import list are written out: `LowHomVanishingOnCompact X hX E` is
`∀ P : QuasicoherentDerivedCategory B S hS X hX, IsCompactObject.{u} P → lowHomVanishing E P.obj`
with `lowHomVanishing M P = ∃ N, ∀ i, i ≤ N → Subsingleton (P⟦-i⟧ ⟶ M)`.
`Stacks.SheafOfModules.derivedTensorProductFunctor (smallEtaleRingedSite B S hS F hF)` is, by
`abbrev`, `(Stacks.SheafOfModules.canonicalDerivedTensorProduct _).tensor`, the body of AxiomMath's
`smallEtaleDerivedTensor B S hS ⟨F, hF⟩` (= `Spaces.tensor`); `tensorObj_eq` below checks this by
`rfl`, and `perf_tensorObj` states AxiomMath's
`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` (Stacks 09JB) with it.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.QuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 0GFI, (7) ⇒ (1)**, for algebraic spaces: on a quasi-compact quasi-separated `X`, an
object `E` of `D_qc(X)` such that `Hom(P[-i], E) = 0` for `i ≪ 0` for every compact `P` of
`D_qc(X)` is bounded below.  AxiomMath:
`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact X hqc hqs E hE`
(`Spaces/Perfect/DetectingBoundedBelow.lean`), verbatim, with `LowHomVanishingOnCompact` and
`lowHomVanishing` written out by their bodies and `B.contains_terminal` bound as `hZ`. -/
def Tag0GFIInput : Prop :=
  ∀ (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (_hqc : IsQuasiCompactSpace B S hS X.1) (_hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (_hE : ∀ P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} P →
      ∃ N : ℤ, ∀ i : ℤ, i ≤ N → Subsingleton (P.obj⟦-i⟧ ⟶ E.obj)),
    ∃ a : ℤ, E.obj.IsGE a

variable {B S hS}

/-- The tensor product of `AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj` is
`Spaces.tensorObj`. -/
theorem tensorObj_eq (X : AlgebraicSpaces B S hS) (E E' : D B S hS X) :
    (((Stacks.SheafOfModules.derivedTensorProductFunctor
        (smallEtaleRingedSite B S hS X.1 X.2)).obj E).obj E') = tensorObj E E' :=
  rfl

/-- Perfect objects are closed under `⊗^L`, from Stacks 09JB
(`AlgebraicGeometry.Space.isPerfect_derivedTensorProductFunctor_obj_obj`). -/
theorem perf_tensorObj {X : AlgebraicSpaces B S hS} {E E' : D B S hS X}
    (hE : Perf X E) (hE' : Perf X E') : Perf X (tensorObj E E') :=
  Space.isPerfect_derivedTensorProductFunctor_obj_obj E E' hE hE'

end RelativeFM.Spaces.QuasiPerfect
