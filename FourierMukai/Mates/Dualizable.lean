/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.AlgebraicSpace.InternalHom.Characterizations
public import FourierMukai.AlgebraicSpace.InternalHom.TensorHom
public import FourierMukai.Mates.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
public import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
public import StacksFrontier.CategoryTheory.Monoidal.ExactPairingOfTensorHomDiagonal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral

/-!
# Perfect objects are dualizable (Stacks 0FPU), over an algebraic space

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26): the coherence
statement used in **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`), whose proof uses,
for `B` perfect, the isomorphisms `R𝓗om(B^∨, -) ≅ - ⊗^L B` and `R𝓗om(B, -) ≅ B^∨ ⊗^L -` of
Stacks 08JJ *together with their compatibility with the tensor–Hom adjunctions*, i.e. the fact
that `B^∨ = R𝓗om(B, 𝒪_X)` is a dual of `B` in the symmetric monoidal category `D_qc(X)`
(Stacks 0FPU).

## Main definitions

For an algebraic space `X` and a perfect object `E` of `D(𝒪_X)`, with `E^∨ = R𝓗om(E, 𝒪_X)`
(`AlgebraicSpace.dual`, AxiomMath's `smallEtaleDerivedDual`):

* `exactPairingD`: an exact pairing `(E, E^∨)` in the monoidal category `D(𝒪_X)` of
  `FourierMukai/Mates/Monoidal.lean` (`monoidalD`): a coevaluation `𝒪_X ⟶ E ⊗^L E^∨` and an
  evaluation `E^∨ ⊗^L E ⟶ 𝒪_X`, the counit of `- ⊗^L E ⊣ R𝓗om(E, -)` at `𝒪_X`
  (`exactPairingD_evaluation`), satisfying the two zigzag identities;
* `dualQc`, `exactPairingDqc`: the same in `D_qc(X)` (`monoidalDqc`), for `E ∈ D_qc(X)` perfect;
  `E^∨` has quasi-coherent cohomology by Stacks 0A8A.

The pairing `(E^∨, E)` follows by the symmetry of `⊗^L` (Mathlib's
`BraidedCategory.exactPairing_swap` for `symmetricD`, `symmetricDqc`).

## Implementation notes

### Proof

The pairing in `D(𝒪_X)` is AxiomMath's `smallEtaleDerivedDualExactPairing` (Stacks 0FPU): the
tensor–Hom diagonal `E ⊗^L R𝓗om(E, 𝒪) ⟶ R𝓗om(E, E ⊗^L 𝒪)` is invertible for `E` perfect (Stacks
0E4Q (1)).  A fully faithful monoidal functor reflects exact pairings (Mathlib's
`ExactPairing.ofFullyFaithful`), which gives the pairing in `D_qc(X) ⊆ D(𝒪_X)`, for the monoidal
structure `monoidalDqc`.

The proofs use AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedDualExactPairing` (Stacks
0FPU) and, for `D_qc`, `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor` (Stacks 08F5)
and `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom` (Stacks 0A8A).

### Non-vacuity

The zero object is perfect (`AlgebraicSpace.Perf_of_isZero`) and lies in `D_qc(X)`
(`AlgebraicSpace.Dqc_of_isZero`);
`FourierMukaiExamples/RelativelyQuasiPerfect/UpperShriekPullback.lean`.

## References

* [GL26] Proposition 5.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F5, 08J8, 08JJ, 0A8A, 0E4Q, 0FPU.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform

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
(Stacks 0FPU): the exact pairing `(E, E^∨)` in the monoidal category `D(𝒪_X)` (`monoidalD`),
AxiomMath's `smallEtaleDerivedDualExactPairing`.
The evaluation `E^∨ ⊗^L E ⟶ 𝒪_X` is the counit of `- ⊗^L E ⊣ R𝓗om(E, -)`
(`exactPairingD_evaluation`); the coevaluation `𝒪_X ⟶ E ⊗^L E^∨` is the section of `R𝓗om(E, E)`
adjoint to the left unitor of `E`, read through the inverse of the tensor–Hom diagonal
(Stacks 0E4Q (1)). -/
@[instance_reducible]
def exactPairingD (E : D B S hS X) (hE : Perf X E) :
    @ExactPairing (D B S hS X) _ (monoidalD X) E (dual E) :=
  smallEtaleDerivedDualExactPairing X E hE

/-- The evaluation of `exactPairingD` is the counit `R𝓗om(E, 𝒪_X) ⊗^L E ⟶ 𝒪_X` of the adjunction
`- ⊗^L E ⊣ R𝓗om(E, -)` (Stacks 08J8), at the unit `𝒪_X` of `monoidalD X`. -/
theorem exactPairingD_evaluation (E : D B S hS X) (hE : Perf X E) :
    letI := monoidalD X
    @ExactPairing.evaluation (D B S hS X) _ _ E (dual E) (exactPairingD E hE) =
      (tensorSheafHomAdj E).counit.app (𝟙_ (D B S hS X)) := by
  rw [tensorSheafHomAdj_eq]
  exact @CategoryTheory.PullbackInternalHom.exactPairingOfIsIsoLeftTensorHomDiagonal_evaluation _ _
    (monoidalD X) (AlgebraicSpace.sheafHom X) (smallEtaleDerivedTensorSheafHomAdjunction B S hS X) E
    (isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect X E E _ hE)

end D

/-! ### `D_qc(X)` -/

section Dqc

/-- **The dual `E^∨ = R𝓗om(E, 𝒪_X)` of a perfect object of `D_qc(X)`**, as an object of
`D_qc(X)` (Stacks 0A8A).  An abbreviation, so that its underlying object is `dual E.obj`. -/
abbrev dualQc (E : (Dqc X).FullSubcategory) (hE : Perf X E.obj) : (Dqc X).FullSubcategory :=
  ⟨dual E.obj, sheafHomObj_mem_Dqc_of_perfect hE (Dqc_structureObj X)⟩

/-- **A perfect object of `D_qc(X)` is dualizable, with dual `E^∨ = R𝓗om(E, 𝒪_X)`**
(Stacks 0FPU): the exact pairing `(E, E^∨)` in the monoidal category `D_qc(X)` (`monoidalDqc`),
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

end FourierMukai.Mates
