/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.AlgebraicSpace.InternalHom.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMap
import FourierMukai.AlgebraicSpace.InternalHom.NonVacuity
import FourierMukai.AlgebraicSpace.InternalHom.Pullback
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukaiSpaces
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsDerivedCoherator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedSheafHomQuasicoherent
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedPullbackSheafHomMapPerfect

/-!
# The internal Hom over algebraic spaces, unconditional: GL26 Lemmas 2.11 and 2.16 (1)

Guisado Villalgordo–Lank (GL26), §2.2 (`sec:prelim_stacks_internal_homs`).  The three tagged
inputs of `FourierMukai/AlgebraicSpace/DqcFunctors.lean` are proved here by the
AxiomMath/Stacks declarations they name (commit `f56a316`):

| input | Stacks | proved by (`AlgebraicGeometry.Space.`) |
|---|---|---|
| `AlgebraicGeometry.Space.isLeftAdjoint_ι_qcohDerived` | 0CR4 | `isLeftAdjoint_ι_qcohDerived` |
| `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedSheafHom` | 0A8A |
`qcohDerived_smallEtaleDerivedSheafHom` |
| `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` | 08I3 / 08JP,
perfect source |
`isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect` |

Then, with every input proved:

* the coherator `Q` of a qcqs space and the internal Hom `𝐑𝓗om(E, -) = Q ∘ R𝓗om(i E, i -)` of
  `D_qc(X)`, right adjoint to `- ⊗^L E` (`internalHomAdj_unconditional`);
* **Lemma 2.11** (`lem:internal_hom`) for qcqs `X`: `tensorQcRightAdjointIsoQcHomUnconditional`, and
  with its last
  sentence (Stacks 0A8A) `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherentUnconditional`;
* **Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom1`) for `f` a morphism of qcqs spaces:
  `isIso_qcHomPullbackMap_coheratorAdj_of_perf_unconditional`.

**Lemma 2.10** (`lem:rhom_tensor_morphism`, `Spaces.tensorSheafHomIso`) uses no tagged input, so it
is
already unconditional in `FourierMukaiSpaces`.  **Lemma 2.16 (2)**
(`lem:gortz_wedhorn_internal_hom2`) is
`isIso_qcHomPullbackMap_coheratorAdj_of_isPseudoCoherent_unconditional`
(`FourierMukai/AlgebraicSpace/InternalHom/PullbackDischarge.lean`).

The statements are those of `FourierMukai/AlgebraicSpace/InternalHom/` with the inputs filled in.
As in GL26, Lemma 2.11 is stated (`Spaces.tensorQcRightAdjointIsoQcHom`) for every algebraic space
`X` with a right adjoint `Q` of
`i : D_qc(X) ⟶ D(X)`; here `Q` is the coherator of a qcqs `X` (Stacks 0CR4).  Non-vacuity:
`exists_coherator_affine_unconditional`,
`Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity`.

## Main results

* `tag0CR4`: Stacks 0CR4.
* `tag0A8A`: Stacks 0A8A.
* `tag08I3Perfect`: Stacks 08I3 / 08JP out of a perfect object.
* `internalHomAdj_unconditional`: The internal Hom of `D_qc(X)`.
* `qcHomIso`: Lemma 2.11 (`lem:internal_hom`).
* `qcHomIsoSheafHomObj`: Lemma 2.11 (`lem:internal_hom`).
* `qcHomIsoSheafHomObjOfIsPseudoCoherent`: Lemma 2.11 (`lem:internal_hom`).
* `tensorQcRightAdjointIsoQcHomUnconditional`: Lemma 2.11 (`lem:internal_hom`).
* `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherentUnconditional`: Lemma 2.11
  (`lem:internal_hom`).
* `isIso_qcHomPullbackMap_coheratorAdj_of_perf_unconditional`: Lemma 2.16 (1)
  (`lem:gortz_wedhorn_internal_hom1`).
* `exists_coherator_affine_unconditional`: A coherator exists on every affine space.
* `Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent_nonVacuity`: Non-vacuity of
  Lemma 2.11.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `FourierMukai/AlgebraicSpace/DqcFunctors.lean` -/

variable {B S hS}

/-! ### The internal Hom of `D_qc(X)` and Lemma 2.11 -/

/-- **The internal Hom of `D_qc(X)`** for a quasi-compact quasi-separated algebraic space `X`
(GL26 `sec:prelim_stacks_internal_homs`), unconditional: `- ⊗^L E ⊣ Q ∘ R𝓗om(i E, i -)` on
`D_qc(X)`, with `Q` the coherator of Stacks 0CR4 (`Spaces.tensorQcRightQcHomAdj` with 08F5 and
0CR4 proved). -/
def internalHomAdj_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : (Spaces.Dqc X).FullSubcategory) :
    tensorQcRight E ⊣ qcHom (coheratorAdj hZ X hqc hqs) E :=
  tensorQcRightQcHomAdj _ E

/-- **Lemma 2.11** (`lem:internal_hom`), main claim, unconditional, as stated: for an algebraic
space `X` such that `i : D_qc(X) ⟶ D(X)` has a right adjoint `Q` (`adj : i ⊣ Q`) and
`E ∈ D_qc(X)`, every right adjoint `R` of `- ⊗^L E` on `D_qc(X)` (GL26's `𝐑𝓗om(E, -)`) satisfies
`R ≅ Q(R𝓗om(i E, i -))` (`Spaces.tensorQcRightAdjointIsoQcHom` with Stacks 08F5 proved). -/
@[paper GL26 "lem:internal_hom" "(main claim)"]
def qcHomIso {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory}
    (adj : (Spaces.Dqc X).ι ⊣ Q) (E : (Spaces.Dqc X).FullSubcategory)
    {R : (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) : R ≅ qcHom adj E :=
  tensorQcRightAdjointIsoQcHom adj E adjR

/-- **Lemma 2.11** (`lem:internal_hom`), "in particular", unconditional, as stated: in the
situation of `qcHomIso`, if `R𝓗om(i E, i L)` has quasi-coherent cohomology, then
`i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)` (`Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfDqc` with Stacks
08F5 proved). -/
@[paper GL26 "lem:internal_hom" "(in particular)"]
def qcHomIsoSheafHomObj {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adj : (Spaces.Dqc X).ι ⊣ Q)
    (E : (Spaces.Dqc X).FullSubcategory)
    {R : (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (L : (Spaces.Dqc X).FullSubcategory)
    (hEL : Spaces.Dqc X (sheafHomObj E.obj L.obj)) :
    (Spaces.Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfDqc adj E adjR L hEL

/-- **Lemma 2.11** (`lem:internal_hom`), last sentence, unconditional, as stated: in the
situation of `qcHomIso`, for `E` pseudo-coherent and `L ∈ D^+_qc(X)`,
`i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)` (`Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`
with Stacks 08F5 and
0A8A proved). -/
@[paper GL26 "lem:internal_hom" "(last sentence)"]
def qcHomIsoSheafHomObjOfIsPseudoCoherent {X : AlgebraicSpaces B S hS}
    {Q : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adj : (Spaces.Dqc X).ι ⊣ Q)
    (E : (Spaces.Dqc X).FullSubcategory)
    {R : (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (hE : IsPseudoCoherent X E.obj)
    (L : (Spaces.Dqc X).FullSubcategory) (hL : DplusQc X L.obj) :
    (Spaces.Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent adj E
      adjR hE L hL

/-- **Lemma 2.11** (`lem:internal_hom`), unconditional, for `X` quasi-compact and
quasi-separated: for every right adjoint `R` of `- ⊗^L E` on `D_qc(X)` (GL26's `𝐑𝓗om(E, -)`),
`R ≅ Q(R𝓗om(i E, i -))` for the coherator `Q` (`Spaces.tensorQcRightAdjointIsoQcHom` with 08F5 and
0CR4
proved). -/
@[paper GL26 "lem:internal_hom" "for X qcqs, Q the coherator"]
def tensorQcRightAdjointIsoQcHomUnconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces
    B S hS}
    (hqc : IsQuasiCompactSpace B S hS X.1) (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : (Spaces.Dqc X).FullSubcategory)
    {R : (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) :
    R ≅ qcHom (coheratorAdj hZ X hqc hqs) E :=
  tensorQcRightAdjointIsoQcHom _ E adjR

/-- **Lemma 2.11** (`lem:internal_hom`) with its last sentence, unconditional, for `X`
quasi-compact and quasi-separated: for `E` pseudo-coherent and `L ∈ D^+_qc(X)`,
`i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)` (`Spaces.tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`
with 08F5, 0CR4 and
0A8A proved). -/
@[paper GL26 "lem:internal_hom" "last sentence, for X qcqs, Q the coherator"]
def tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherentUnconditional (hZ : B.Contains (⊤_
    Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : (Spaces.Dqc X).FullSubcategory)
    {R : (Spaces.Dqc X).FullSubcategory ⥤ (Spaces.Dqc X).FullSubcategory}
    (adjR : tensorQcRight E ⊣ R) (hE : IsPseudoCoherent X E.obj)
    (L : (Spaces.Dqc X).FullSubcategory) (hL : DplusQc X L.obj) :
    (Spaces.Dqc X).ι.obj (R.obj L) ≅ sheafHomObj E.obj L.obj :=
  tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent
    (coheratorAdj hZ X hqc hqs) E adjR hE L hL

/-! ### Lemma 2.16 (1) -/

/-- **Lemma 2.16 (1)** (`lem:gortz_wedhorn_internal_hom1`), unconditional: for `f : Y ⟶ X` a
morphism of quasi-compact quasi-separated algebraic spaces, with the coherators of Stacks 0CR4,
`E ∈ Perf(X)` and `G ∈ D_qc(X)`, the canonical morphism `Lf^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^*E, Lf^*G)` is
an isomorphism (`Spaces.isIso_qcHomPullbackMap_coheratorAdj_of_perf` with 08F4, 0A8A, 08I3 and 0CR4
proved). -/
@[paper GL26 "lem:gortz_wedhorn_internal_hom" "(1)"]
theorem isIso_qcHomPullbackMap_coheratorAdj_of_perf_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (E G : (Spaces.Dqc X).FullSubcategory) (hE : Spaces.Perf X E.obj) :
    IsIso (qcHomPullbackMap f (coheratorAdj hZ X hXqc hXqs)
      (coheratorAdj hZ Y hYqc hYqs) E G) :=
  isIso_qcHomPullbackMap_coheratorAdj_of_perf
    hZ f hXqc hXqs hYqc hYqs E G hE

/-! ### Non-vacuity -/

/-- **A coherator exists on every affine space**, unconditional (`Spaces.exists_coherator_affine`
with 0CR4 and the quasi-separatedness of affine spaces proved): the spaces of
`tensorQcRightAdjointIsoQcHomUnconditional` and
`isIso_qcHomPullbackMap_coheratorAdj_of_perf_unconditional` exist. -/
theorem exists_coherator_affine_unconditional (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    ∃ Q : D B S hS (Supported.representedSpace T₀) ⥤
        (Spaces.Dqc (Supported.representedSpace T₀)).FullSubcategory,
      Nonempty ((Spaces.Dqc (Supported.representedSpace T₀)).ι ⊣ Q) :=
  exists_coherator_affine
    B.contains_terminal T₀ hT₀

end RelativeFM.SpacesVerified
