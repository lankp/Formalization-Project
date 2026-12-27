/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.BoundedCoherent.Coherent
public import FourierMukai.BaseChange.BoundedCoherent.Triangulated
public import FourierMukai.Examples.EllipticFibration.IdealSheafRelativelyPerfect
public import FourierMukai.RelativelyQuasiPerfect.Adjoint
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.DiagonalProper
public import StacksFrontier.AlgebraicGeometry.Spaces.ImmersionBaseChange
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.TriangulatedSubcategory

/-!
# `C_f` and `𝓘_{Δ_f}` are bounded with coherent cohomology

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §11, proof
of Theorem 1.7 (`thm:elliptic_fibration_autoequivalence`): Theorem 10.13 is applied to the kernel
`𝓘_{Δ_f}`, which must be pseudo-coherent and lie in `D_qc` (it is `C_f[-1]`, for `C_f`
the cone of the unit; its cohomology is the coherent ideal sheaf).

## Main results

* `isClosedImmersion_diagonal`, `isProperHom_diagonal`: for `f` proper, the
  diagonal `Δ_f : Y ⟶ Y ×_X Y` of `AlgebraicSpaces` is a closed immersion and proper (Stacks
  04XZ; transported from the presheaf diagonal by `IntegralTransform.isPullback_diagonal_hom`).
* `dbCoh_structureObj`: `𝒪_X ∈ D^b_coh(X)` (perfect, hence pseudo-coherent: Stacks 08G8).
* `dbCoh_diagCone`, `dbCoh_diagIdeal`: for `f : Y ⟶ X` proper with `X` Noetherian, `C_f` and
  `𝓘_{Δ_f} = C_f[-1]` lie in `D^b_coh(Y ×_X Y)`.

## Implementation notes

### Proof

`𝒪_{Y ×_X Y}` and `R(Δ_f)_*𝒪_Y` lie in `D^b_coh`: the first is perfect, and the second by Stacks
08GK (`BaseChange.dbCoh_push_of_isProper`; `Δ_f` is proper and `Y ×_X Y` is Noetherian). Then
`D^b_coh` is closed under cones and shifts.  Pseudo-coherence: AxiomMath's
`RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV) and
`RingedSite.isPseudoCoherentObject_shift`.  Boundedness: `BaseChange.dbqc_obj₃` and the
`t`-structure.

The proofs use `BaseChange.dbCoh_push_of_isProper` (Stacks 08IK, 08GK) and AxiomMath's theorems for
Stacks 06UQ, `isProper_diagonal_of_isSeparated` (Stacks 04Y0), `isClosedImmersion_of_isPullback`
(Stacks 02YW), `RingedSite.isPseudoCoherent_of_isPerfect_general` (Stacks 08G8),
`RingedSite.isPseudoCoherent_of_distinguished_general` (Stacks 08FV),
`RingedSite.isPseudoCoherentObject_shift` and `isProper_isStableUnderBaseChange` (Stacks 04WP).

## References

* [GL26] Theorems 1.7 and 10.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 02X2, 02YW, 03HL, 04WP, 04XZ, 04Y0,
  06UQ, 08FV, 08G8, 08GK, 08IK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Examples.Elliptic

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The diagonal -/

section Diagonal

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- The square of `IntegralTransform.isPullback_diagonal_hom`, as a cartesian square of
`AlgebraicSpaces` (the presheaf fibre product `Y ×_X Y` is an algebraic space, Stacks 02X2). -/
theorem isPullback_diagonal_spaces :
    IsPullback (𝟙 Y) (pullback.diagonal f)
      (ObjectProperty.homMk (pullback.diagonal f.hom) :
        Y ⟶ (⟨pullback f.hom f.hom, isAlgebraicSpace_pullback B S hS f.hom f.hom Y.2 Y.2 X.2⟩ :
          AlgebraicSpaces B S hS))
      (ObjectProperty.homMk
        (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f f)).isoPullback.hom) :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) (isPullback_diagonal_hom f)

/-- **The diagonal of a proper morphism is a closed immersion** (Stacks 03HL: `f` is
separated if its diagonal, as a morphism of presheaves, is a closed immersion; base change, Stacks
02YW). -/
theorem isClosedImmersion_diagonal (hf : IsProperHom f) :
    IsClosedImmersion B S hS (pullback.diagonal f).hom :=
  isClosedImmersion_of_isPullback B S hS (isPullback_diagonal_spaces f)
    (show IsClosedImmersion B S hS (pullback.diagonal f.hom) from hf.1)

/-- **The diagonal of a proper morphism is proper** (Stacks 04Y0, 04XZ). -/
theorem isProperHom_diagonal (hf : IsProperHom f) : IsProperHom (pullback.diagonal f) := by
  have h := (isProper_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_diagonal_spaces f)
  exact h (isProper_diagonal_of_isSeparated B S hS Y.2 X.2 f.hom hf.1)

end Diagonal

/-! ### `D^b_coh` -/

section DbCoh

/-- **`𝒪_X ∈ D^b_coh(X)`**: in degree zero, quasi-coherent, and perfect hence pseudo-coherent
(Stacks 08G8). -/
theorem dbCoh_structureObj (X : AlgebraicSpaces B S hS) : DbCoh X (structureObj X) :=
  dbCoh_iff.2 ⟨(Perfectness.dbqc_iff _).2
      ⟨⟨0, 0, inferInstanceAs (DerivedCategory.IsGE (structureDerived X) 0),
        inferInstanceAs (DerivedCategory.IsLE (structureDerived X) 0)⟩,
          Dqc_structureObj X⟩,
    RingedSite.isPseudoCoherent_of_isPerfect_general _ (RelativelyQuasiPerfect.perf_structureObj X)⟩

end DbCoh

/-! ### The kernel -/

section Kernel

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
  (hX : IsNoetherianSpace X) (hf : IsProperHom f)

include hX hf in
/-- **`C_f ∈ D^b_coh(Y ×_X Y)`** for `f : Y ⟶ X` proper with `X` Noetherian. -/
theorem dbCoh_diagCone : DbCoh (pullback f f) (diagCone f) := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hP := BaseChange.isNoetherianSpace_of_isProperHom (pullback.fst f f) hY
    (BaseChange.isProperHom_fst hf)
  exact BaseChange.dbCoh_obj₃ (mk_structureUnit_distinguished (pullback.diagonal f))
    (dbCoh_structureObj _)
    (BaseChange.dbCoh_push_of_isProper (pullback.diagonal f) hP
      (isProperHom_diagonal f hf) (dbCoh_structureObj Y))

include hX hf in
/-- **`𝓘_{Δ_f} ∈ D^b_coh(Y ×_X Y)`** (bounded, quasi-coherent and pseudo-coherent) for
`f : Y ⟶ X` proper with `X` Noetherian. -/
theorem dbCoh_diagIdeal : DbCoh (pullback f f) (diagIdeal f) := by
  rw [diagIdeal_eq]
  exact BaseChange.dbCoh_shift (dbCoh_diagCone f hX hf) (-1)

end Kernel

end FourierMukai.Examples.Elliptic
