/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Mates.Monoidal
import FourierMukai.BaseChange.ComparisonMaps
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
import StacksFrontier.CategoryTheory.Monoidal.ExactPairingOfTensorHomDiagonal
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing

/-!
# Perfect objects are dualizable (Stacks 0FPV), over an algebraic space

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26): the
coherence input of **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), whose proof uses,
for `B` perfect, the isomorphisms `R𝓗om(B^∨, -) ≅ - ⊗^L B` and `R𝓗om(B, -) ≅ B^∨ ⊗^L -` of
Stacks 08JJ *together with their compatibility with the tensor–Hom adjunctions*, i.e. the fact
that `B^∨ = R𝓗om(B, 𝒪_X)` is a dual of `B` in the symmetric monoidal category `D_qc(X)`
(Stacks 0FPV).

## What is proved

For an algebraic space `X` and a perfect object `E` of `D(𝒪_X)`, with `E^∨ = R𝓗om(E, 𝒪_X)`
(`Spaces.dual`, AxiomMath's `smallEtaleDerivedDual`):

* `exactPairingD`: an exact pairing `(E, E^∨)` in the monoidal category `D(𝒪_X)` of
  `FourierMukai/Mates/Monoidal.lean` (`monoidalD`): a coevaluation `𝒪_X ⟶ E ⊗^L E^∨` and an
  evaluation `E^∨ ⊗^L E ⟶ 𝒪_X`, the counit of `- ⊗^L E ⊣ R𝓗om(E, -)` at `𝒪_X`
  (`exactPairingD_evaluation`), satisfying the two zigzag identities;
* `dualQc`, `exactPairingDqc`: the same in `D_qc(X)` (`monoidalDqc`), for `E ∈ D_qc(X)` perfect;
  `E^∨` has quasi-coherent cohomology by Stacks 0A8A.

The pairing `(E^∨, E)` follows by the symmetry of `⊗^L` (Mathlib's
`BraidedCategory.exactPairing_swap` for `symmetricD`, `symmetricDqc`).

## Proof

Stacks 0FPV, in AxiomMath's form: the tensor–Hom diagonal `E ⊗^L R𝓗om(E, 𝒪) ⟶ R𝓗om(E, E ⊗^L 𝒪)`
is invertible for `E` perfect (Stacks 0E4Q (1),
`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`), and an invertible
diagonal makes `R𝓗om(E, 𝒪)` a left dual of `E`
(`CategoryTheory.PullbackInternalHom.exactPairingOfIsIsoLeftTensorHomDiagonal`, AxiomMath, a
statement about monoidal categories in the `FourierMukaiSpaces` import closure).  A fully faithful
monoidal functor reflects exact pairings (Mathlib's `ExactPairing.ofFullyFaithful`), which gives the
pairing in `D_qc(X) ⊆ D(𝒪_X)`.

AxiomMath has these pairings as `smallEtaleDerivedDualExactPairing` and
`quasicoherentDerivedDualExactPairing`
(`Spaces/Perfect/SmallEtaleDerivedDualExactPairing.lean`), in a module whose import closure
contains `MilnorPatching.Relative`; its monoidal structure `smallEtaleDerivedMonoidal X` is
`monoidalD X` (the same body), and the construction here is the same.

## Inputs

`AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect` (Stacks 0E4Q (1)); for
`D_qc`: `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` (Stacks 08F5) and
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom` (Stacks 0A8A). All are AxiomMath
theorems.

## Non-vacuity

The zero object is perfect (`Spaces.Perf_of_isZero`) and lies in `D_qc(X)`
(`Spaces.Dqc_of_isZero`); `FourierMukai/RelativelyQuasiPerfect/UpperShriekPullbackNonVacuity.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Mates

open RelativeFM.Spaces.Kernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X : AlgebraicSpaces B S hS}

/-! ### `D(𝒪_X)` -/

section D

/-- **A perfect object of `D(𝒪_X)` is dualizable, with dual `E^∨ = R𝓗om(E, 𝒪_X)`**
(Stacks 0FPV): the exact pairing `(E, E^∨)` in the monoidal category `D(𝒪_X)` (`monoidalD`).
The evaluation `E^∨ ⊗^L E ⟶ 𝒪_X` is the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`
(`exactPairingD_evaluation`); the coevaluation `𝒪_X ⟶ E ⊗^L E^∨` is the section of `R𝓗om(E, E)`
adjoint to the left unitor of `E`, read through the inverse of the tensor–Hom diagonal
(Stacks 0E4Q (1), `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`). -/
@[instance_reducible]
def exactPairingD (E : D B S hS X) (hE : Perf X E) :
    @ExactPairing (D B S hS X) _ (monoidalD X) E (dual E) :=
  letI := monoidalD X
  haveI : IsIso (CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
      (curriedTensor (D B S hS X)) (sheafHom X) (fun P => tensorSheafHomAdj P)
      (fun A A' A'' => α_ A A' A'') E E (𝟙_ (D B S hS X))) :=
        AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect X E E
          (structureObj X) hE
  CategoryTheory.PullbackInternalHom.exactPairingOfIsIsoLeftTensorHomDiagonal (sheafHom X)
    (fun P => tensorSheafHomAdj P) E

/-- The evaluation of `exactPairingD` is the counit `R𝓗om(E, 𝒪_X) ⊗^L E ⟶ 𝒪_X` of the adjunction
`- ⊗^L E ⊣ R𝓗om(E, -)` (Stacks 08J8), at the unit `𝒪_X` of `monoidalD X`. -/
theorem exactPairingD_evaluation (E : D B S hS X) (hE : Perf X E) :
    letI := monoidalD X
    @ExactPairing.evaluation (D B S hS X) _ _ E (dual E) (exactPairingD E hE) =
      (tensorSheafHomAdj E).counit.app (𝟙_ (D B S hS X)) :=
  rfl

end D

/-! ### `D_qc(X)` -/

section Dqc

/-- **The dual `E^∨ = R𝓗om(E, 𝒪_X)` of a perfect object of `D_qc(X)`**, as an object of
`D_qc(X)` (Stacks 0A8A). -/
def dualQc (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj) : (Dqc X).FullSubcategory :=
  ⟨dual E.obj, sheafHomObj_mem_Dqc_of_perfect hE (Dqc_structureObj X)⟩

/-- **A perfect object of `D_qc(X)` is dualizable, with dual `E^∨ = R𝓗om(E, 𝒪_X)`**
(Stacks 0FPV): the exact pairing `(E, E^∨)` in the monoidal category `D_qc(X)` (`monoidalDqc`),
reflected from `exactPairingD` along the fully faithful monoidal inclusion `D_qc(X) ⥤ D(𝒪_X)`. -/
@[instance_reducible]
def exactPairingDqc (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj) :
    @ExactPairing (Dqc X).FullSubcategory _ (monoidalDqc X) E (dualQc E hE) :=
  letI := monoidalD X
  letI := monoidalDqc X
  letI := ιMonoidalDqc X
  letI : ExactPairing ((Dqc X).ι.obj E) ((Dqc X).ι.obj (dualQc E hE)) :=
    exactPairingD E.obj hE
  ExactPairing.ofFullyFaithful (Dqc X).ι E (dualQc E hE)

end Dqc

end RelativeFM.Spaces.Mates
