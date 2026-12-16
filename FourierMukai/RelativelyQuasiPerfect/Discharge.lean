/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Duality.Basic
import FourierMukai.Mates.Qcqs
import FourierMukai.RelativelyQuasiPerfect.Bounded
import FourierMukai.RelativelyQuasiPerfect.PushforwardInternalHom
import FourierMukaiSpaces
import FourierMukai.BaseChange.Discharge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.Duality.Discharge
import FourierMukai.AlgebraicSpace.InternalHom.Discharge
import FourierMukai.AlgebraicSpace.InternalHom.Coherence
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.AlgebraicSpace.Supported.Discharge
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedTensorPowersPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedAbove
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow

/-!
# Quasi-perfect objects over algebraic spaces, unconditional: GL26 Lemmas 5.3 and 5.9

Guisado Villalgordo–Lank (GL26), §5.  The tagged input `Tag0GFIInput` of
`FourierMukai/RelativelyQuasiPerfect/Inputs.lean` is proved here by the AxiomMath/Stacks
declaration it names (commit `f56a316`).  Then, with every input proved (the other inputs from
`FourierMukai/AlgebraicSpace/DqcFunctors.lean`, `BaseChange.lean`, `LP26Inputs.lean`,
`Duality.lean`,
`InternalHom.lean`), Lemmas 5.9 and 5.3 hold.

## Main definitions

* **Lemma 5.9** (`lem:neeman23lem5_3`): `pushQcQcHomUpperTimesIso_unconditional`,
  `pushQcQcHomUpperTimesIsoApp_unconditional`: the isomorphism
  `Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)`, natural in `P ∈ D_qc(X)`, and at one `P`.

## Main results

* `tag0GFIQuasiPerfect`: the tagged input, proved.
* **Lemma 5.3** (`lem:quasi-perfect_bounded`), claim (1):
  `Spaces.QuasiPerfect.isQuasiPerfect_tensorObj_of_perf`;
  claim (2): `dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE_unconditional` (GL26's statement, any
  `P ∈ D^b_qc(X)`) and `dbqc_sheafHomObj_upperTimes_structureSheafQc_unconditional` (the case
  `P = 𝒪_X`);
* **Lemma 5.3**, claim (3): `isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc` (for `Y`
  Noetherian and `f^× 𝒪_X` with coherent cohomology, `ℝ𝓗om(E, f^× 𝒪_X)` is pseudo-coherent) and
  `dbCoh_sheafHomObj_upperTimes_structureSheafQc` (hence in `D^b_coh(Y)`), through Stacks 0D0S
  for `ℝ𝓗om` (`FourierMukai/AlgebraicSpace/InternalHom/Coherence.lean`).

## Implementation notes

The input `Tag0GFIInput` (Stacks 0GFI) is proved by
`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact`; it binds `hZ` where AxiomMath
writes `B.contains_terminal`, and the two proofs are equal by proof irrelevance.

The statements are those of `FourierMukai/RelativelyQuasiPerfect/` with the inputs filled in.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §5 (Lemmas 5.3, 5.9).
* Stacks Project, Tags 06UQ, 09JB, 0D0S, 0GFH, 0GFI.

## Tags

quasi-perfect, perfect complex, internal Hom, twisted inverse image, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inputs of `FourierMukai/RelativelyQuasiPerfect/Inputs.lean` -/

/-- **Stacks 0GFI, (7) ⇒ (1)**, proved (the input of
`FourierMukai/RelativelyQuasiPerfect/Inputs.lean`). -/
theorem tag0GFIQuasiPerfect : QuasiPerfect.Tag0GFIInput B S hS := fun _ X hqc hqs E hE =>
  AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact X hqc hqs E hE

variable {B S hS}

/-! ### Lemma 5.9 -/

/-- **Lemma 5.9** (`lem:neeman23lem5_3`), unconditional: for `f : Y ⟶ X` satisfying the
hypotheses of Stacks 0E55 (`IsQcqsHom`), coherators `adjX`, `adjY` of `X`, `Y` and `E ∈ D_qc(Y)`,
`Rf_* 𝐑𝓗om(E, f^× P) ≅ 𝐑𝓗om(Rf_* E, P)` naturally in `P ∈ D_qc(X)`
(`Spaces.QuasiPerfect.pushQcQcHomUpperTimesIso` with its inputs proved). -/
@[paper GL26 "lem:neeman23lem5_3" "natural in P"]
def pushQcQcHomUpperTimesIso_unconditional {hZ : B.Contains (⊤_ Scheme.{u})} {Y X : AlgebraicSpaces
    B S hS}
    (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {QX : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adjX : (Spaces.Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ QY)
    (E : (Spaces.Dqc Y).FullSubcategory) :
    upperTimes f hf ⋙ qcHom adjY E ⋙
        Spaces.pushQc f hf.qc hf.qs ≅
      qcHom adjX ((Spaces.pushQc f hf.qc hf.qs).obj E) :=
  QuasiPerfect.pushQcQcHomUpperTimesIso (tag08IN B S hS)
    f hf adjX adjY E

/-- **Lemma 5.9** (`lem:neeman23lem5_3`) at one object `P ∈ D_qc(X)`, unconditional. -/
@[paper GL26 "lem:neeman23lem5_3"]
def pushQcQcHomUpperTimesIsoApp_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    {QX : D B S hS X ⥤ (Spaces.Dqc X).FullSubcategory} (adjX : (Spaces.Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Spaces.Dqc Y).FullSubcategory} (adjY : (Spaces.Dqc Y).ι ⊣ QY)
    (E : (Spaces.Dqc Y).FullSubcategory) (P : (Spaces.Dqc X).FullSubcategory) :
    (Spaces.pushQc f hf.qc hf.qs).obj
        ((qcHom adjY E).obj ((upperTimes f hf).obj P)) ≅
      (qcHom adjX ((Spaces.pushQc f hf.qc hf.qs).obj E)).obj P :=
  QuasiPerfect.pushQcQcHomUpperTimesIsoApp (tag08IN B S hS)
    f hf adjX adjY E P

/-! ### Lemma 5.3 -/

/-- **Lemma 5.3**, claim (2) (`lem:quasi-perfect_bounded`), as stated in GL26 (any `P ∈ D^b_qc(X)`),
unconditional (`Spaces.QuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE` with its inputs
proved). -/
@[paper GL26 "lem:quasi-perfect_bounded" "(second claim)"]
theorem dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : IsPseudoCoherent Y E) (P : (Spaces.Dqc X).FullSubcategory) {a b : ℤ}
    (haP : P.obj.IsGE a) (hbP : P.obj.IsLE b) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj P).obj) :=
  QuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE
    (tag0GFIQuasiPerfect B S hS) f hf hXqc hE hpc P haP hbP

/-- **Lemma 5.3**, claim (2) (`lem:quasi-perfect_bounded`), the case `P = 𝒪_X`, unconditional: for
`f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E` `f`-quasi-perfect
and pseudo-coherent, `ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_qc(Y)`
(`Spaces.QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc` with
its inputs proved). -/
theorem dbqc_sheafHomObj_upperTimes_structureSheafQc_unconditional {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : IsPseudoCoherent Y E) :
    Dbqc Y (sheafHomObj E ((upperTimes f hf).obj
      (QuasiPerfect.structureSheafQc X)).obj) :=
  QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc
    (tag0GFIQuasiPerfect B S hS) f hf hXqc hE hpc

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`), third claim, unconditional: let `f : Y ⟶ X` be
a morphism of quasi-compact quasi-separated algebraic spaces (`IsQcqsHom hZ f`, `X` quasi-compact)
and `E` an `f`-quasi-perfect pseudo-coherent object.  If `f^× 𝒪_X` has coherent cohomology and `Y`
is Noetherian, then `ℝ𝓗om(E, f^× 𝒪_X)` is pseudo-coherent.

Proof: `f^× 𝒪_X` is bounded below (Stacks 0E56, `QuasiPerfect.upperTimes_isGE`) and
`ℝ𝓗om(E, f^× 𝒪_X)` is bounded (claim (2)); Stacks 0D0S for `ℝ𝓗om` and Stacks 08IK
(`isPseudoCoherent_smallEtaleDerivedSheafHom`,
`FourierMukai/AlgebraicSpace/InternalHom/Coherence.lean`) then give pseudo-coherence. -/
theorem isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : IsPseudoCoherent Y E) (hY : Statements.IsNoetherianSpace hZ Y)
    (hω : DerivedCategoryB.derivedCategoryB (coh Y)
      ((upperTimes f hf).obj
        (QuasiPerfect.structureSheafQc X)).obj) :
    IsPseudoCoherent Y (sheafHomObj E ((upperTimes f hf).obj
      (QuasiPerfect.structureSheafQc X)).obj) := by
  obtain ⟨N, hN⟩ := QuasiPerfect.upperTimes_isGE
    f hf hXqc
  have hge := hN (QuasiPerfect.structureSheafQc X) 0
    (DerivedCategory.instIsGEObjSingleFunctor _ _)
  obtain ⟨⟨-, hba⟩, -⟩ := dbqc_sheafHomObj_upperTimes_structureSheafQc_unconditional f hf hXqc hE
      hpc
  exact isPseudoCoherent_smallEtaleDerivedSheafHom hZ Y hY E _ hpc (0 - N) hge
    (fun i => (hω i).2) hba

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`), third claim with its parenthetical, unconditional:
under the hypotheses of `isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`,
`ℝ𝓗om(E, f^× 𝒪_X) ∈ D^b_coh(Y)` (claims (2) and (3)). -/
@[paper GL26 "lem:quasi-perfect_bounded" "(last claim)"]
theorem dbCoh_sheafHomObj_upperTimes_structureSheafQc {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) {E : D B S hS Y} (hE : IsQuasiPerfect f E)
    (hpc : IsPseudoCoherent Y E) (hY : Statements.IsNoetherianSpace hZ Y)
    (hω : DerivedCategoryB.derivedCategoryB (coh Y)
      ((upperTimes f hf).obj
        (QuasiPerfect.structureSheafQc X)).obj) :
    DbCoh Y (sheafHomObj E ((upperTimes f hf).obj
      (QuasiPerfect.structureSheafQc X)).obj) :=
  ⟨dbqc_sheafHomObj_upperTimes_structureSheafQc_unconditional f hf hXqc hE hpc,
    isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc f hf hXqc hE hpc hY hω⟩

end RelativeFM.SpacesVerified
