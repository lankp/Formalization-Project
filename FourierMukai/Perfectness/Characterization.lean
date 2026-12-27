/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Perfectness.Affine
public import FourierMukai.Perfectness.Defs
public import FourierMukai.Statements.NonVacuity
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.SingleDegreeFreeFieldPoints

/-!
# GL26 Proposition 3.12 over algebraic spaces: what is proved

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §3
(`sec:perfectness`): **Definition 3.10** (`def:finite_flat_dimension`), finite flat dimension, and
**Proposition 3.12** (`prop:perfectness`), the pointwise characterization of perfectness.  Let
`X` be a quasi-compact quasi-separated algebraic space and `E ∈ D^b_qc(X)` pseudo-coherent.
The following are equivalent:

1. `E` is perfect;
2. `E` has finite flat dimension (`HasFiniteFlatDimension`);
3. `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative `i` of every point
   (`TensorPointBounded`);
4. `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point (`FibreBounded`);
5. (4) for *some* representative of every point (`FibreBoundedSome`);
6. (4) for every representative of every closed point (`FibreBoundedClosed`);
7. (4) for some representative of every closed point (`FibreBoundedSomeClosed`);
8. `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)` (`HomBounded`);
9. `R𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every representative `i` of every point
   (`HomPointBounded`).

(GL26's item labels are `prop:perfectness1`, …, `prop:perfectness4`, `prop:perfectness4_some`,
`prop:perfectness4_any_closed`, `prop:perfectness4_some_closed`, `prop:perfectness5`,
`prop:perfectness6`, in the order above.)

## Main results

* (1) ⇒ (2) ⇒ (3) ⇒ (4) (`hasFiniteFlatDimension_of_perf`,
  `tensorPointBounded_of_hasFiniteFlatDimension`, `fibreBounded_of_tensorPointBounded`) and
  (1) ⇒ (8) ⇒ (9) (`homBounded_of_perf`, `homPointBounded_of_homBounded`), by Lemmas 3.1, 3.3 and
  the perfect-object bounds of AxiomMath;
* (4) ⇒ (5), (4) ⇒ (6), (5) ⇒ (7), (6) ⇒ (7) (the trivial directions; every point has a
  representative);
* Lemma 3.4 (`lem:45`) with its hypothesis made uniform in the point
  (`homBounded_of_fibreUniformlyBoundedBelow`);
* **(1) ⇔ (4u)**, where (4u) (`FibreUniformlyBoundedBelow`) is (4) with a lower bound for
  `Li^*E` that does not depend on the representative (`isPerfect_iff_fibreUniformlyBoundedBelow`).
  The converse direction is Stacks 068V on a quasi-compact space
  (AxiomMath's `Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`).

## Implementation notes

### Related files

(4) ⇒ (1) as stated (pointwise bounds that may depend on the point), hence also (3) ⇒ (1), Lemma 3.4
(`lem:45`) and (9) ⇒ (1) (Lemma 3.6, `lem:61`), are proved in
`FourierMukai/Perfectness/FibreBounds.lean` (`perf_of_fibreBounded`): the uniformity step is the
quasi-compactness argument of Stacks 068W carried to `X` through an affine étale chart.  The
closed-point variants, through Lemma 3.9 and Remark 3.11 (`rmk:topological_fact_for_stacks`), are in
`FourierMukai/Perfectness/ClosedPoints.lean`.

The proofs use the results of `FourierMukai/Perfectness/Affine.lean` and AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`,
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`,
`AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect`,
`AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE` and
`AlgebraicGeometry.Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`.

## References

* [GL26] Proposition 3.12, Lemma 2.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 068V, 068W, 08DQ, 08G8, 08JJ.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

open FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Definition

variable {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-- `E` has finite flat dimension if and only if `E ∈ D_qc(X)` and `E ⊗^L A ∈ D^b_qc(X)` for every
`A ∈ D^b_qc(X)`. -/
theorem hasFiniteFlatDimension_iff :
    HasFiniteFlatDimension X E ↔
      Dqc X E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc X (tensorObj E A) :=
  Iff.rfl

/-- A complex of finite flat dimension has quasi-coherent cohomology. -/
theorem HasFiniteFlatDimension.dqc (h : HasFiniteFlatDimension X E) : Dqc X E :=
  h.1

/-- If `E` has finite flat dimension and `A ∈ D^b_qc(X)`, then `E ⊗^L A ∈ D^b_qc(X)`. -/
theorem HasFiniteFlatDimension.dbqc_tensorObj (h : HasFiniteFlatDimension X E) {A : D B S hS X}
    (hA : Dbqc X A) : Dbqc X (tensorObj E A) :=
  h.2 A hA

end Definition

/-! ### The conditions -/

section Conditions

variable (X : AlgebraicSpaces B S hS) (E : D B S hS X)

/-- Condition (3) of Proposition 3.12 (`prop:perfectness3`): `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`
for every representative `i : Spec k ⟶ X` of every point. -/
def TensorPointBounded : Prop :=
  ∀ x : Representative X, Dbqc X (tensorObj E ((push x.hom).obj (structureDerived x.space)))

/-- Condition (4) of Proposition 3.12 (`prop:perfectness4`): `Li^*E ∈ D^b_qc(Spec k)` for every
representative `i : Spec k ⟶ X` of every point. -/
def FibreBounded : Prop :=
  ∀ x : Representative X, Dbqc x.space ((pull x.hom).obj E)

/-- Condition (5) of Proposition 3.12 (`prop:perfectness4_some`): every point `p ∈ |X|` has a
representative `i` with `Li^*E ∈ D^b_qc(Spec k)`. -/
def FibreBoundedSome : Prop :=
  ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧ Dbqc x.space ((pull x.hom).obj E)

/-- Condition (6) of Proposition 3.12 (`prop:perfectness4_any_closed`): `Li^*E ∈ D^b_qc(Spec k)` for
every representative `i` of every closed point. -/
def FibreBoundedClosed : Prop :=
  ∀ x : Representative X, IsClosedPt x.point → Dbqc x.space ((pull x.hom).obj E)

/-- Condition (7) of Proposition 3.12 (`prop:perfectness4_some_closed`): every closed point has a
representative `i` with `Li^*E ∈ D^b_qc(Spec k)`. -/
def FibreBoundedSomeClosed : Prop :=
  ∀ p : Pts X, IsClosedPt p →
    ∃ x : Representative X, x.Represents p ∧ Dbqc x.space ((pull x.hom).obj E)

variable {X E} in
/-- Condition (7) holds if and only if every closed point has a representative `i` with
`Li^*E ∈ D^b_qc(Spec k)`. -/
theorem fibreBoundedSomeClosed_iff :
    FibreBoundedSomeClosed X E ↔ ∀ p : Pts X, IsClosedPt p →
      ∃ x : Representative X, x.Represents p ∧ Dbqc x.space ((pull x.hom).obj E) :=
  Iff.rfl

/-- Condition (8) of Proposition 3.12 (`prop:perfectness5`): `R𝓗om(E, A) ∈ D^b_qc(X)` for every
`A ∈ D^b_qc(X)`.  `R𝓗om` is the internal Hom of `D(𝒪_X)` (`sheafHomObj`); for `E` pseudo-coherent
and `A ∈ D^+_qc(X)` it agrees with GL26's internal Hom of `D_qc(X)` (GL26 Lemma 2.11,
`lem:internal_hom`: `tensorQcRightAdjointObjIsoSheafHomObjOfIsPseudoCoherent`). -/
def HomBounded : Prop :=
  ∀ A : D B S hS X, Dbqc X A → Dbqc X (sheafHomObj E A)

/-- Condition (9) of Proposition 3.12 (`prop:perfectness6`): `R𝓗om(E, Ri_*𝒪_{Spec k}) ∈
D^b_qc(X)` for every representative `i` of every point. -/
def HomPointBounded : Prop :=
  ∀ x : Representative X, Dbqc X (sheafHomObj E ((push x.hom).obj (structureDerived x.space)))

/-- Condition (4) with a **uniform** lower bound: there is `a` with `Li^*E ∈ D^{≥ a}` for every
representative `i` of every point.  Not one of GL26's conditions; it is the form in which
Stacks 068V applies (`isPerfect_iff_fibreUniformlyBoundedBelow`). -/
def FibreUniformlyBoundedBelow : Prop :=
  ∃ a : ℤ, ∀ x : Representative X, ((pull x.hom).obj E).IsGE a

end Conditions

/-! ### The implications -/

section Implications

variable {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-- **Proposition 3.12, (1) ⇒ (2)** (`prop:perfectness1` ⇒ `prop:perfectness2`): on a
quasi-compact algebraic space a perfect object has finite flat dimension.  The two bounds are
AxiomMath's uniform bounds for `P ⊗^L -`, `P` perfect. -/
theorem hasFiniteFlatDimension_of_perf
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : HasFiniteFlatDimension X E := by
  have hEq : Dqc X E := AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X E hE
  refine ⟨hEq, fun A hA ↦ ?_⟩
  obtain ⟨⟨a, b, ha, hb⟩, hAq⟩ := (dbqc_iff A).1 hA
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hXqc E
    hE
  obtain ⟨m, hm⟩ := AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect_of_isLE
    hXqc E hE A b hb
  exact (dbqc_iff _).2 ⟨⟨a + c, m, hc A a ha, hm⟩,
    AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor X E A hEq hAq⟩

/-- On a quasi-compact algebraic space a perfect object lies in `D^b_qc` (Proposition 3.12,
(1) ⇒ (2), applied to `𝒪_X`). -/
theorem dbqc_of_perf (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : Dbqc X E :=
  dbqc_of_iso ((smallEtaleDerivedTensorProduct B S hS X).unitIso E)
    ((hasFiniteFlatDimension_of_perf hXqc hE).2 _ (dbqc_structureDerived X))

/-- `Perf(X) ⊆ D_qc(X)` (Stacks 08DQ via
`AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB`). -/
theorem perf_le_dqc : Perf X ≤ Dqc X := fun E h ↦
  AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X E h

/-- On a quasi-compact space, `Perf(X) ⊆ D^b_coh(X)`: perfect objects are bounded (Proposition 3.12,
(1) ⇒ (2), `dbqc_of_perf`) and pseudo-coherent (Stacks 08G8). -/
theorem perf_le_dbCoh (hXqc : IsQuasiCompactSpace B S hS X.1) : Perf X ≤ DbCoh X := fun _ h ↦
  ⟨dbqc_of_perf hXqc h,
    AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general
      (smallEtaleRingedSite B S hS X.1 X.2) h⟩

/-- **Proposition 3.12, (2) ⇒ (3)** (`prop:perfectness2` ⇒ `prop:perfectness3`), by Lemma 3.1:
`Ri_*𝒪_{Spec k} ∈ D^b_qc(X)`. -/
theorem tensorPointBounded_of_hasFiniteFlatDimension
    (hXqs : IsQuasiSeparatedSpace X) (h : HasFiniteFlatDimension X E) :
    TensorPointBounded X E := fun x ↦
  h.2 _ (dbqc_push_representative_structureDerived hXqs x)

/-- **Proposition 3.12, (3) ⇒ (4)** (`prop:perfectness3` ⇒ `prop:perfectness4`), by
Lemma 3.3. -/
theorem fibreBounded_of_tensorPointBounded
    (hXqs : IsQuasiSeparatedSpace X) (hE : Dqc X E)
    (h : TensorPointBounded X E) : FibreBounded X E := fun x ↦
  dbqc_pull_representative_of_dbqc_tensorObj_push hXqs x hE (h x)

/-- **Proposition 3.12, (4) ⇒ (5)** (`prop:perfectness4` ⇒ `prop:perfectness4_some`). -/
theorem fibreBoundedSome_of_fibreBounded (h : FibreBounded X E) : FibreBoundedSome X E := fun p ↦
  let ⟨x, hx⟩ := Representative.exists_represents p
  ⟨x, hx, h x⟩

/-- **Proposition 3.12, (4) ⇒ (6)** (`prop:perfectness4` ⇒ `prop:perfectness4_any_closed`). -/
theorem fibreBoundedClosed_of_fibreBounded (h : FibreBounded X E) : FibreBoundedClosed X E :=
  fun x _ ↦ h x

/-- **Proposition 3.12, (5) ⇒ (7)** (`prop:perfectness4_some` ⇒
`prop:perfectness4_some_closed`). -/
theorem fibreBoundedSomeClosed_of_fibreBoundedSome (h : FibreBoundedSome X E) :
    FibreBoundedSomeClosed X E := fun p _ ↦ h p

/-- **Proposition 3.12, (6) ⇒ (7)** (`prop:perfectness4_any_closed` ⇒
`prop:perfectness4_some_closed`). -/
theorem fibreBoundedSomeClosed_of_fibreBoundedClosed (h : FibreBoundedClosed X E) :
    FibreBoundedSomeClosed X E := fun p hp ↦
  let ⟨x, hx⟩ := Representative.exists_represents p
  ⟨x, hx, h x (hx ▸ hp)⟩

/-- **Proposition 3.12, (1) ⇒ (8)** (`prop:perfectness1` ⇒ `prop:perfectness5`): for `E`
perfect, `R𝓗om(E, A) ≅ E^∨ ⊗^L A` (Stacks 08JJ) with `E^∨` perfect, and (1) ⇒ (2) for `E^∨`.
(Used for Lemma 3.4, `lem:45`.) -/
theorem homBounded_of_perf
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Perf X E) : HomBounded X E := fun A hA ↦
  dbqc_of_iso ((sheafHomIsoTensorDualLeft E hE).app A).symm
    ((hasFiniteFlatDimension_of_perf hXqc (perf_dual hE)).2 A hA)

/-- **Proposition 3.12, (8) ⇒ (9)** (`prop:perfectness5` ⇒ `prop:perfectness6`), by Lemma 3.1. -/
theorem homPointBounded_of_homBounded
    (hXqs : IsQuasiSeparatedSpace X) (h : HomBounded X E) :
    HomPointBounded X E := fun x ↦
  h _ (dbqc_push_representative_structureDerived hXqs x)

/-- **A perfect object has uniformly bounded derived fibres**: on a quasi-compact
quasi-separated `X`, a perfect `E` has a lower bound for `Li^*E` independent of the
representative `i` (the uniform bound `c` of `P ⊗^L -`, the projection formula, and the
reflection of lower bounds by `Ri_*`). -/
theorem fibreUniformlyBoundedBelow_of_perf
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hE : Perf X E) :
    FibreUniformlyBoundedBelow X E := by
  have hEq : Dqc X E := AlgebraicGeometry.Space.qcohDerived_of_isPerfect_derivedCategoryB X E hE
  obtain ⟨c, hc⟩ := AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_of_isPerfect hXqc E
    hE
  refine ⟨0 + c, fun x ↦ ?_⟩
  have h0 : ((push x.hom).obj (structureDerived x.space)).IsGE 0 :=
    isGE_push x.hom _ 0 inferInstance
  have h1 : (tensorObj E ((push x.hom).obj (structureDerived x.space))).IsGE (0 + c) := hc _ 0 h0
  have h2 : ((push x.hom).obj ((pull x.hom).obj E)).IsGE (0 + c) :=
    DerivedCategory.TStructure.t.isGE_of_iso (projectionIso hXqs x E hEq) (0 + c)
  exact isGE_of_isGE_push x.hom (isAffineHom_representative hXqs x)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E
      hEq) (0 + c) h2

/-- **Stacks 068V on `X` in terms of representatives**: a pseudo-coherent `E ∈ D^b_qc(X)` on a
quasi-compact `X` whose derived fibres `Li^*E` are bounded below uniformly in the
representative `i` is perfect.  The upper bound is automatic (`E ∈ D^{≤ b}` gives
`Li^*E ∈ D^{≤ b}`, `Lf^*` being right t-exact). -/
theorem perf_of_fibreUniformlyBoundedBelow
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : FibreUniformlyBoundedBelow X E) : Perf X E := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨⟨-, b, -, hb⟩, -⟩ := (dbqc_iff E).1 hE
  refine Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology
    X hXqc E hpc a b fun p i hi ↦ ?_
  rcases hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ a i hi (hX := ha p)
  · exact DerivedCategory.isZero_of_isLE _ b i hi
      (hX := isLE_smallEtaleDerivedModulePullback_obj (Representative.hom p) E b hb)

/-- **Proposition 3.12, (1) ⇔ (4u)**: for `X` quasi-compact and quasi-separated and
`E ∈ D^b_qc(X)` pseudo-coherent, `E` is perfect iff the derived fibres `Li^*E` at all
representatives of all points are bounded below by a common bound.  This is (1) ⇔ (4) with the bound
in (4) taken uniform in the point; for (4) with pointwise bounds see
`Perfectness.perf_of_fibreBounded`. -/
theorem isPerfect_iff_fibreUniformlyBoundedBelow
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    Perf X E ↔ FibreUniformlyBoundedBelow X E :=
  ⟨fibreUniformlyBoundedBelow_of_perf hXqc hXqs,
    perf_of_fibreUniformlyBoundedBelow hXqc hE hpc⟩

/-- **Lemma 3.4** (`lem:45`) **with a uniform bound**: on a quasi-compact `X`, a pseudo-coherent
`E ∈ D^b_qc(X)` whose derived fibres `Li^*E` are bounded below uniformly in the representative
`i` satisfies `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.  Lemma 3.4 itself, whose
hypothesis is `Li^*E ∈ D^b_qc(Spec k)` for each `i`, is
`Perfectness.homBounded_of_fibreBounded`.  The proof goes through perfectness, with
Stacks 068V (uniform bound). -/
theorem homBounded_of_fibreUniformlyBoundedBelow
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : FibreUniformlyBoundedBelow X E) : HomBounded X E :=
  homBounded_of_perf hXqc
    (perf_of_fibreUniformlyBoundedBelow hXqc hE hpc h)

end Implications

end FourierMukai.Perfectness
