/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Pullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.PullbackFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity

/-!
# Internal Homs of algebraic spaces: affine spaces and the zero object

Every hypothesis-carrying notion of the statements on the internal Hom of
algebraic spaces ([GL26, Lemmas 2.10, 2.11 and 2.16]) is satisfiable.

* **Coherators** (`adj : i ⊣ Q`, a right adjoint of the inclusion `i : D_qc(X) ⥤ D(X)`): one exists
  on every quasi-compact
  quasi-separated space (`coheratorAdj`), for instance on the affine space
  `h_{T₀}` (`exists_coherator_affine`, through `AlgebraicSpace.nonVacuity_affine_univ`).
* **Right adjoints of `- ⊗^L E` on `D_qc(X)`**: `qcHom adj E` is one
  (`tensorQcRightQcHomAdj`).
* **`Perf`, `IsPseudoCoherent`, `D_qc`, `D^+_qc`**: the zero object has all four
  (`perf_of_isZero`, `isPseudoCoherent_of_isZero`, `dqc_of_isZero`, `DplusQc_of_isZero`).
* **Invertibility of the pullback–Hom map `Lf^*R𝓗om(E, G) ⟶ R𝓗om(Lf^*E, Lf^*G)`** (hypothesis of
  `isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso`): it holds at a perfect, for instance zero,
  first argument
  (`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect`).

The theorems below exhibit every hypothesis of
`tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`, `tensorSheafHomIso`,
`isIso_qcHomPullbackMap_coheratorAdj_of_perf` and
`isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso` at once.  The affine witness uses Stacks 03JX
(affine schemes are quasi-separated,
`AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_yoneda_of_isAffine`).

## Main definitions

* `DCAG.Examples.zeroQc`: the zero object of `D_qc(X)`.

## Main results

* `DCAG.Examples.DplusQc_of_isZero`: the zero object of `D(X)` lies in `D^+_qc(X)`.
* `DCAG.Examples.exists_coherator_affine`: a coherator exists on the affine space `h_{T₀}`
  (quasi-compact and quasi-separated), from Stacks 0CR4
  (`AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`).
* `DCAG.Examples.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity`:
  non-vacuity of Lemma 2.11 (`lem:internal_hom`) with its last sentence: on every space `X` with a
  coherator, `E = L = 0` meets every hypothesis of
  `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`, with `R = qcHom adj E`.
* `DCAG.Examples.tensorSheafHomIso_nonVacuity`: non-vacuity of Lemma 2.10
  (`lem:rhom_tensor_morphism`): the zero object is perfect, so `tensorSheafHomIso` applies on
  every algebraic space.
* `DCAG.Examples.isIso_qcHomPullbackMap_coheratorAdj_of_perf_nonVacuity`: non-vacuity of
  Lemma 2.16 (1) (`lem:gortz_wedhorn_internal_hom1`) in GL26's setting: on the affine
  (quasi-compact, quasi-separated) space `X = h_{T₀}`, with `f = 𝟙`, `E = 0` perfect and `G = 0`,
  every hypothesis of `isIso_qcHomPullbackMap_coheratorAdj_of_perf` holds and the canonical
  morphism is an isomorphism.
* `DCAG.Examples.isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso_nonVacuity`:
  non-vacuity of the conditional case (2) (`isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso`).
* `DCAG.Examples.nonVacuity_isIso_qcHomPullbackMap_of_isPseudoCoherent`: non-vacuity of
  Lemma 2.16 (2).

## References

* [GL26] Lemmas 2.10, 2.11 and 2.16.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03JX, 0CR4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open ZeroObject

namespace DCAG.Examples

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- The zero object of `D(X)` lies in `D^+_qc(X)`. -/
theorem DplusQc_of_isZero {E : D B S hS X} (hE : IsZero E) : DplusQc X E :=
  ⟨DerivedCategoryB.isBoundedBelow_of_isZero hE, dqc_of_isZero hE⟩

/-- The zero object of `D_qc(X)`. -/
def zeroQc (X : AlgebraicSpaces B S hS) : (Dqc X).FullSubcategory :=
  ⟨0, dqc_of_isZero (isZero_zero _)⟩

/-- **A coherator exists on the affine space `h_{T₀}`** (quasi-compact and quasi-separated),
from Stacks 0CR4 (`AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived`). -/
theorem exists_coherator_affine
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ Q : D B S hS (Space.representedSpace T₀) ⥤
        (Dqc (Space.representedSpace T₀)).FullSubcategory,
      Nonempty ((Dqc (Space.representedSpace T₀)).ι ⊣ Q) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  exact ⟨_, ⟨coheratorAdj _ hqc hqs'⟩⟩

/-- **Non-vacuity of Lemma 2.11** (`lem:internal_hom`) with its last sentence: on every space `X`
with a coherator, `E = L = 0` meets every hypothesis of
`tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`, with `R = qcHom adj E`. -/
theorem tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity
    {Q : D B S hS X ⥤ (Dqc X).FullSubcategory} (adj : (Dqc X).ι ⊣ Q) :
    Nonempty (tensorQcRight (zeroQc X) ⊣ qcHom adj (zeroQc X)) ∧
      IsPseudoCoherent X (zeroQc X).obj ∧ DplusQc X (zeroQc X).obj ∧
      Nonempty ((Dqc X).ι.obj ((qcHom adj (zeroQc X)).obj (zeroQc X)) ≅
        sheafHomObj (zeroQc X).obj (zeroQc X).obj) :=
  ⟨⟨tensorQcRightQcHomAdj adj _⟩, isPseudoCoherent_of_isZero (isZero_zero _),
    DplusQc_of_isZero (isZero_zero _),
    ⟨tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adj _ (tensorQcRightQcHomAdj
        adj _)
      (isPseudoCoherent_of_isZero (isZero_zero _)) _ (DplusQc_of_isZero (isZero_zero _))⟩⟩

/-- **Non-vacuity of Lemma 2.10** (`lem:rhom_tensor_morphism`): the zero object is perfect, so
`tensorSheafHomIso` applies on every algebraic space. -/
theorem tensorSheafHomIso_nonVacuity (X : AlgebraicSpaces B S hS) (M : D B S hS X) :
    Perf X (0 : D B S hS X) ∧
      Nonempty ((sheafHom X).obj (op M) ⋙ (tensor X).obj 0 ≅
        (sheafHom X).obj (op (sheafHomObj 0 M))) :=
  ⟨perf_of_isZero (isZero_zero _), ⟨tensorSheafHomIso 0 M (perf_of_isZero (isZero_zero _))⟩⟩

/-- **Non-vacuity of Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom1`) in GL26's setting: on the
affine (quasi-compact, quasi-separated) space `X = h_{T₀}`, with `f = 𝟙`, `E = 0` perfect and
`G = 0`, every hypothesis of `isIso_qcHomPullbackMap_coheratorAdj_of_perf` holds and the canonical
morphism is an isomorphism. -/
theorem isIso_qcHomPullbackMap_coheratorAdj_of_perf_nonVacuity
    (T₀ : BigFppfOver B S hS) (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ (hqc : IsQuasiCompactSpace B S hS (Space.representedSpace T₀).1)
      (hqs' : IsQuasiSeparatedSpace (Space.representedSpace T₀)),
      Perf (Space.representedSpace T₀) (zeroQc _).obj ∧
        IsIso (qcHomPullbackMap (𝟙 _) (coheratorAdj _ hqc hqs')
          (coheratorAdj _ hqc hqs') (zeroQc _) (zeroQc _)) := by
  obtain ⟨hqc, hqs', -, -⟩ := nonVacuity_affine_univ T₀ hT₀
  exact ⟨hqc, hqs', perf_of_isZero (isZero_zero _),
    isIso_qcHomPullbackMap_coheratorAdj_of_perf _ hqc hqs' hqc hqs' _ _
      (perf_of_isZero (isZero_zero _))⟩

/-- **Non-vacuity of the conditional case (2)**
(`isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso`): for every `f` and coherators, `E = G = 0`
is pseudo-coherent, resp. in `D^+_qc`, and `ρ_f` is invertible at `(0, 0)` (`0` is perfect,
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect`). -/
theorem isIso_qcHomPullbackMap_of_isPseudoCoherent_of_isIso_nonVacuity (f : Y ⟶ X) :
    IsPseudoCoherent X (zeroQc X).obj ∧ DplusQc X (zeroQc X).obj ∧
      IsIso (sheafHomPullbackMap f (zeroQc X).obj (zeroQc X).obj) :=
  ⟨isPseudoCoherent_of_isZero (isZero_zero _), DplusQc_of_isZero (isZero_zero _),
    AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect f _
      (perf_of_isZero (isZero_zero _)) _⟩

/-- **Non-vacuity of Lemma 2.16 (2)**: on every algebraic space `X`, the identity is of finite Tor
dimension (it is flat, AxiomMath's `HasFiniteTorDimension.of_isFlat`) and the zero object is
pseudo-coherent and lies in `D^+_qc(X)`; coherators exist on affine spaces
(`exists_coherator_affine`). -/
theorem nonVacuity_isIso_qcHomPullbackMap_of_isPseudoCoherent (X : AlgebraicSpaces B S
    hS) :
    HasFiniteTorDimension (𝟙 X) ∧ IsPseudoCoherent X (zeroQc X).obj ∧ DplusQc X (zeroQc X).obj :=
  ⟨HasFiniteTorDimension.of_isFlat (isFlat_id B S hS X.2),
    isPseudoCoherent_of_isZero (isZero_zero _), DplusQc_of_isZero (isZero_zero _)⟩

end DCAG.Examples
