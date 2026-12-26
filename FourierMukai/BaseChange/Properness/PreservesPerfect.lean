/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.Perfectness.Characterization
public import FourierMukai.Perfectness.FibreBounds
public import FourierMukai.RelativelyPerfect.Bounded
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.Properness.ProperMorphismSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso
public import StacksFrontier.AlgebraicGeometry.Spaces.SurfaceTransfer.DominatingNormalizationReduction

/-!
# GL26 Lemma 5.7 (`lem:f_perf_implies_perf_preserved`) over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`), **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for a proper
morphism `f : Y ⟶ X` of Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E`
is `f`-perfect then `E` is `f`-quasi-perfect.

## Main results

* `isQuasiPerfect_of_isRelativelyPerfect`: Lemma 5.7, from GL26 Proposition 3.12, (3) ⇒ (1)
  (`prop:perfectness`, `Perfectness.perf_of_tensorPointBounded`: GL26's implication, for a
  quasi-compact quasi-separated `X` and a pseudo-coherent `E ∈ D^b_qc(X)`).
* The tools: on a Noetherian space `D^b_qc ∩ pseudo-coherent = D^b_Coh`
  (`dbCoh_iff_of_isNoetherian`, Stacks 08IK); `Rf_*` of a bounded pseudo-coherent object
  along a proper morphism of Noetherian spaces is bounded and pseudo-coherent
  (`dbCoh_push_of_isProper`, Stacks 08GK).

## Implementation notes

### Proof

Let `P ∈ Perf(Y)` and `M = E ⊗^L P`.

1. `E ∈ D^b_qc(Y)` (Remark 4.2 (1), `E` is `f`-perfect), so `M ∈ D^b_qc(Y)` (Proposition 3.12,
   (1) ⇒ (2), for `P`), and `M` is pseudo-coherent (Stacks 09J9 (2)).
2. `f` is proper and `X` Noetherian: `Rf_*M` is bounded with coherent cohomology (Stacks 08GK; the
   cohomology sheaves of `M` are coherent (08IK), hence of finite type, hence have support proper
   over `X`), so `Rf_*M ∈ D^b_qc(X)` and pseudo-coherent (08IK).
3. For every representative `i : Spec k ⟶ X` of a point, with `A = Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
   (Lemma 3.1): the projection formula (Stacks 08IN) gives
   `Rf_*M ⊗^L A ≅ Rf_*(M ⊗^L Lf^*A)`, and `M ⊗^L Lf^*A ≅ P ⊗^L (E ⊗^L Lf^*A)` is bounded (`E` is
   `f`-perfect; Proposition 3.12, (1) ⇒ (2), for `P`), so `Rf_*M ⊗^L A ∈ D^b_qc(X)` by Lemma 4.3.
   This is condition (3) of Proposition 3.12 for `Rf_*M`.
4. Proposition 3.12, (3) ⇒ (1): `Rf_*M` is perfect.

The order `E ⊗^L P` of GL26's Definition 5.1 is kept.

* `f` proper is `IsProperHom`, `X`, `Y` Noetherian is `IsNoetherianSpace` (Stacks 03EA);
  `IsRelativelyPerfect` and `IsQuasiPerfect` include `E ∈ D_qc(Y)`.
* The proof uses Proposition 3.12, (3) ⇒ (1) (`Perfectness.perf_of_tensorPointBounded`).
* The AxiomMath theorems used are `AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology`
  (Stacks 08IK),
  `AlgebraicGeometry.Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport`
  (08GK), `AlgebraicGeometry.Space.hasProperSupport_toSheaf_of_isProper`,
  `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite`,
  `AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect`,
  `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
  `AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
  `AlgebraicGeometry.Space.exists_isLE_derivedModulePushforward_obj`,
  `AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
  `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`,
  `AlgebraicGeometry.Space.qcohDerived_singleFunctor_structureModule`, and, for Lemma 3.1 and
  Proposition 3.12, (1) ⇒ (2),
  `AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom`,
  `AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward`,
  `AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect` and
  `AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE`.

## References

* [GL26] Lemma 5.7, Proposition 3.12, Definition 5.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03EA, 08GK, 08IK, 08IN, 09J9.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

open FourierMukai.Perfectness
open FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pseudo-coherence and `D^b_Coh` -/

/-- **`D^b_Coh(X)`** in AxiomMath's sense: the bounded objects of `D(𝒪_X)` all of whose cohomology
sheaves are coherent (`derivedCategoryBBounded` of its `isCoherent`, the form in which Stacks 08GK
is stated).  On a Noetherian space it is `DbCoh X` (`dbCoh_iff_of_isNoetherian`, Stacks 08IK).  An
abbreviation that fixes the type `D B S hS X`, in which instances are found. -/
abbrev DbCohC (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)

/-- **Stacks 08IK, bounded form**: on a Noetherian algebraic space, `D^b_coh(X)` (`DbCoh X`, the
bounded pseudo-coherent objects of `D_qc(X)`) is the bounded objects of `D(𝒪_X)` all of whose
cohomology sheaves are coherent. -/
theorem dbCoh_iff_of_isNoetherian {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (E : D B S hS X) :
    DbCoh X E ↔ DbCohC X E := by
  constructor
  · rintro ⟨hb, hpc⟩
    exact ⟨hb.1, ((Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal X hX
      ⟨E, hb.2⟩).1 hpc).2⟩
  · intro h
    have hq : Dqc X E := fun i ↦ (h.2 i).toIsQuasicoherentOnSite
    exact ⟨⟨h.1, hq⟩,
      (Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal X hX ⟨E, hq⟩).2
        ⟨h.1.2, h.2⟩⟩

section Pushforward

attribute [local instance 5000] CategoryTheory.IsGrothendieckAbelian.enoughInjectives
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance 5000] modulePushforward_additive

/-- **`Rf_*` preserves `D^b_Coh` along a proper morphism to a Noetherian space** (Stacks 08GK,
with 08IK on both sides): for `f : Y ⟶ X` proper, `X` Noetherian and `M ∈ D^b_qc(Y)`
pseudo-coherent, `Rf_*M ∈ D^b_qc(X)` is pseudo-coherent.  The cohomology sheaves of `M` are
coherent (08IK), hence of finite type, hence have support proper over `X` (`f` proper). -/
theorem dbCoh_push_of_isProper
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {M : D B S hS Y} (hM : DbCoh Y M) : DbCoh X ((push f).obj M) := by
  have hY : IsNoetherianSpace Y :=
    AlgebraicGeometry.Space.isNoetherian_of_isProper B.contains_terminal Y.2 X.2 hX f.hom hf
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have hMc := (dbCoh_iff_of_isNoetherian hY M).1 hM
  have hR := Space.derivedCategoryBBounded_derivedModulePushforward_of_hasProperSupport B S hS
    B.contains_terminal f
    hf.2.1.1 hX M hMc fun i ↦ by
    have : SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M) :=
      (hMc.2 i).toIsCoherentOnSite
    have := Space.isFiniteTypeOnSite_of_isCoherentOnSite B S hS Y
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M)
    exact Space.hasProperSupport_toSheaf_of_isProper B S hS Y.2 X.2 f.hom hf.2.1.1 hf _
  have hD := (dbCoh_iff_of_isNoetherian hX _).2 hR
  have e := ((smallEtaleDerivedModulePushforwardIso B S hS f).app M).symm
  exact ⟨Perfectness.dbqc_of_iso e hD.1, isPseudoCoherent_of_iso e hD.2⟩

end Pushforward

/-! ### Lemma 5.7 -/

/-- **The core of Lemma 5.7**: under its hypotheses, for every `P ∈ Perf(Y)`, `Rf_*(E ⊗^L P)` lies
in `D^b_qc(X)`, is pseudo-coherent, and satisfies condition (3) of Proposition 3.12
(`TensorPointBounded`). -/
theorem dbCoh_push_tensorObj_and_tensorPointBounded {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    {E : D B S hS Y} (hpc : AlgebraicSpace.IsPseudoCoherent Y E)
    (hE : RelativelyPerfect.IsRelativelyPerfect f E)
    {P : D B S hS Y} (hP : Perf Y P) :
    DbCoh X ((push f).obj (tensorObj E P)) ∧
      TensorPointBounded X ((push f).obj (tensorObj E P)) := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  -- Step 1: `M = E ⊗^L P` is bounded and pseudo-coherent.
  have hEb : Dbqc Y E := dbqc_of_isRelativelyPerfect f hE
  have hPf := hasFiniteFlatDimension_of_perf hY.1 hP
  let bE : tensorObj P E ≅ tensorObj E P := ((tensorBraiding Y).app E).app P |>.symm
  have hMb : Dbqc Y (tensorObj E P) := Perfectness.dbqc_of_iso bE (hPf.2 E hEb)
  have hMpc : AlgebraicSpace.IsPseudoCoherent Y (tensorObj E P) :=
    isPseudoCoherent_of_iso bE
      (Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect (Z := Y) P E hP hpc)
  -- Step 2: `Rf_* M ∈ D^b_Coh(X)`.
  refine ⟨dbCoh_push_of_isProper f hX hf ⟨hMb, hMpc⟩, fun x ↦ ?_⟩
  -- Step 3: condition (3) of Proposition 3.12 for `Rf_* M`.
  have hA : Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
    dbqc_push_representative_structureDerived hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (structureDerived x.space))
  have h1 : Dbqc Y (tensorObj E L) := hE.2 _ hA
  have h2 : Dbqc Y (tensorObj P (tensorObj E L)) := hPf.2 _ h1
  let e1 : tensorObj (tensorObj E P) L ≅ tensorObj P (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app P) ≪≫
      (tensorAssoc E L).app P
  have h3 : Dbqc Y (tensorObj (tensorObj E P) L) := Perfectness.dbqc_of_iso e1.symm h2
  have h4 := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hX.1 h3
  have := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs (tensorObj E P) hMb.2 _
    hA.2
  exact Perfectness.dbqc_of_iso
      (asIso (smallEtaleProjectionFormulaMap B S hS f (tensorObj E P) _)).symm h4

/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and a pseudo-coherent `E ∈ D_qc(Y)`, if `E` is `f`-perfect then `E` is
`f`-quasi-perfect.  From GL26 Proposition 3.12, (3) ⇒ (1)
(`Perfectness.perf_of_tensorPointBounded`) and AxiomMath theorems; the proof is in the module
docstring.

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces. Let
$E\in D_{\operatorname{qc}}(Y)$ be pseudocoherent. If $E$ is $f$-perfect, then $E$ is
$f$-quasi-perfect."  The statement is the printed one. -/
@[paper GL26 "lem:f_perf_implies_perf_preserved"]
theorem isQuasiPerfect_of_isRelativelyPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) {E : D B S hS Y}
    (hpc : AlgebraicSpace.IsPseudoCoherent Y E) (hE : RelativelyPerfect.IsRelativelyPerfect f E) :
      IsQuasiPerfect f E := by
  refine ⟨hE.1, fun P hP ↦ ?_⟩
  obtain ⟨⟨hb, hpcM⟩, ht⟩ := dbCoh_push_tensorObj_and_tensorPointBounded
    f hX hY hf hpc hE hP
  exact Perfectness.perf_of_tensorPointBounded hX.1 hX.2.1 hb hpcM ht

end FourierMukai.BaseChange
