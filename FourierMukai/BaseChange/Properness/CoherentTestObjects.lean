/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.Permanence
public import FourierMukai.AlgebraicSpace.Points.Residual
public import FourierMukai.BaseChange.BoundedCoherent.Reflecting
public import FourierMukai.BaseChange.Properness.PerfectnessCoincide
public import FourierMukai.Perfectness.Locus.IsOpen
public import FourierMukai.RelativelyQuasiPerfect.Adjoint
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedPushforwardPullbackTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceFactorization
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypePermanence
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# GL26 Theorem 1.3: `f`-perfect, coherent test objects, `f`-quasi-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.3** (`thm:stacky_all_coincide`; proved in §6, `sec:properness`): let `f : Y ⟶ X` be a
proper morphism of Noetherian algebraic spaces.  For `E ∈ D_qc(Y)` pseudo-coherent, the following
are equivalent:

1. `E` is `f`-perfect;
2. `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`;
3. `E` is `f`-quasi-perfect.

## Main results

* `exists_representative_isClosedImmersion`, `exists_representative_isFiniteTypeHom_of_isClosedPt`
  (**Remark 10.8**): a closed point of a Noetherian algebraic space has a representative that is a
  closed immersion, hence of finite type.
* `exists_representative_isPseudoCoherent_push_structureDerived`: the residual-space step (below).
* `isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent`,
  `dbCoh_tensorObj_pull_of_isRelativelyPerfect`: (1) ⇔ (3) and (1) ⇒ (2), from Proposition 6.2
  (`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`,
  `FourierMukai/BaseChange/Properness/Converse.lean`) and theorems of AxiomMath.
* `isQuasiPerfect_of_dbCoh_tensor`: (2) ⇒ (3), through the residual-space step.
* `isRelativelyPerfect_tfae`: **Theorem 1.3** (`thm:stacky_all_coincide`);
  the last step is `perf_of_forall_isClosedPt_perf_pull`, from Lemma 6.7, Remark 3.11 and
  Proposition 3.12.

## Implementation notes

### The residual-space step

Every closed point `p` of a Noetherian algebraic space `X` has a representative
`i : Spec k ⟶ X` with `Ri_*𝒪_{Spec k}` pseudo-coherent
(`exists_representative_isPseudoCoherent_push_structureDerived`).  The residual space
`Z_p ⟶ X` at `p` (Stacks 06QZ, 06R0) is `Spec k` for a field `k` (0H1R) and, `p` being closed, a
closed immersion (0H1U), so `Ri_*𝒪_{Spec k} ∈ D^b_coh(X)`.  AxiomMath has 0H1U
(`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`,
`Spaces/Decent/ResidualSpaceClosedPoint.lean`) and the pseudo-coherence of `i_*𝒪` for a closed
immersion `i` into a Noetherian space (`isPseudoCoherent_single_structureSheafPushforward`, with
`derivedModulePushforwardStructureModuleIso`).

### Proof of (2) ⇒ (3)

Let `Q ∈ Perf(Y)`.  Taking `A = 𝒪_X` in (2), `E ∈ D^b_coh(Y)`, so `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
(`f` proper, Stacks 08GK).  For a closed point `p` and `i` as in the residual-space step, (2) for
`A = Ri_*𝒪` gives `Q ⊗^L E ⊗^L Lf^*Ri_*𝒪 ∈ D^b_qc(Y)`, hence
`M ⊗^L Ri_*𝒪 ≅ Rf_*(E ⊗^L Q ⊗^L Lf^*Ri_*𝒪) ∈ D^b_qc(X)` (projection formula, Lemma 4.3), and
`Li^*M ∈ D^b_qc(Spec k)` by Lemma 3.3.  So every closed point has a representative at which the
derived fibre of `M` is perfect.  The set of points at which the derived fibre of `M` is perfect is
open (Lemma 6.7) and contains every closed point, so it is `|X|` (Remark 3.11), and `M` is perfect
by Proposition 3.12.

(1) ⇒ (2): boundedness is (1), and `E ⊗^L Lf^*A` is pseudo-coherent as a tensor product of
pseudo-coherent objects on a Noetherian space (Stacks 09J9, 08H4).

### Non-vacuity

`FourierMukaiExamples/BaseChange/Properness.lean`
(`FourierMukai.Examples.isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`): a Noetherian base,
`f = 𝟙` proper, `E = 0` pseudo-coherent.

## References

* [GL26] Remark 10.8, Theorem 1.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03I8, 06QX, 06QZ, 06R0, 08GK, 08H4,
  08IK, 09J9, 0CTR, 0H1R, 0H1U.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace FourierMukai.Perfectness FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Closed points -/

section ClosedPoints

attribute [local instance] pointTopology

variable (B S hS) in
/-- **A closed point has a closed-immersion representative** (Stacks 06QZ, 0H1R, 0H1U): for `X`
Noetherian and `p ∈ |X|` closed, there is a representative `x : Spec k ⟶ X` of `p` (the residual
space) that is a closed immersion.  `X` is decent (Stacks 03I8; AxiomMath's
`isDecentSpace_of_isAbsolutelyQuasiSeparated`), so `p` has a monomorphic field-valued
representative, the residual space at `p` (AxiomMath's `isResidualSpaceAt_fieldMorphism_of_mono`),
which is a closed immersion as `p` is closed (AxiomMath's
`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`). -/
theorem exists_representative_isClosedImmersion
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧
      IsClosedImmersion B S hS (fieldMorphism B S hS X.1 x) := by
  obtain ⟨x₀, hpx, hmono, -⟩ :=
    isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hN.2.1 p
  let x : Representative X := x₀
  have hres := isResidualSpaceAt_fieldMorphism_of_mono B S hS p x hpx hmono
  exact ⟨x, hpx, (hres.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hN.2.2).1 hp⟩

/-- **The residual-space step of Theorem 1.3** (`thm:stacky_all_coincide`, (2) ⇒ (3)): every
closed point `p` of a Noetherian algebraic space `X` has a representative `i : Spec k ⟶ X` such that
`Ri_*𝒪_{Spec k}` is pseudo-coherent.  GL26: the residual space at a closed point is a closed
immersion `Spec k ⟶ X` (Stacks 06QZ, 0H1R, 0H1U, `exists_representative_isClosedImmersion`), so
`Ri_*𝒪_{Spec k} ∈ D^b_coh(X)` (Stacks 0CTR (5)). -/
theorem exists_representative_isPseudoCoherent_push_structureDerived
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧
      AlgebraicSpace.IsPseudoCoherent X ((push x.hom).obj (structureDerived x.space)) := by
  obtain ⟨x, hpx, hci⟩ := exists_representative_isClosedImmersion B S hS hN p hp
  refine ⟨x, hpx, ?_⟩
  have hi := Perfectness.isAffineHom_representative hN.2.1 x
  exact AlgebraicSpace.isPseudoCoherent_of_iso
    (derivedModulePushforwardStructureModuleIso B S hS _ hi).symm
    (isPseudoCoherent_single_structureSheafPushforward B S hS B.contains_terminal hN x.hom hci)

/-- An object of the site over `S` whose scheme is isomorphic to `Spec k` is isomorphic to
`Spec k` with a structure morphism. -/
theorem exists_fieldObject_iso (T : BigFppfOver B S hS) {k : Type u} [Field k]
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) :
    ∃ (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S),
      Nonempty (AlgebraicSpace.fieldObject hS hk σ ≅ T) := by
  have hk : B.Contains (Spec (.of k)) := (Scheme.size_congr e).symm.trans_lt T.left.property
  let e' : B.obj hk ≅ T.left := B.inclusion.preimageIso e.symm
  exact ⟨hk, B.inclusion.map (e'.hom ≫ T.hom), ⟨Over.isoMk e' rfl⟩⟩

variable (B S hS) in
/-- **Remark 10.8** (`rem:closed_point_finite_type`): on a Noetherian algebraic space, any closed
point can be represented by a morphism of finite type.  The residual space `Z` at a closed point `p`
is a closed subspace of `X` (Stacks 0H1U, AxiomMath's
`isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion`), and it has a surjective flat
morphism locally of finite presentation `Spec k ⟶ Z` from the spectrum of a field (Stacks 06QX,
AxiomMath's `isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover`); the composite
`Spec k ⟶ X` represents `p`.

Source statement: On a Noetherian algebraic space, any closed point can be represented by a
morphism of finite type. See
\cite[\href{https://stacks.math.columbia.edu/tag/0H1U}{Tags 0H1U} and
\href{https://stacks.math.columbia.edu/tag/06QX}{06QX}]{StacksProject}. -/
@[paper GL26 "rem:closed_point_finite_type"]
theorem exists_representative_isFiniteTypeHom_of_isClosedPt
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧ IsFiniteTypeHom x.hom := by
  -- Stacks 0H1U: the residual space is a closed subspace
  obtain ⟨Z, i, ⟨hZalg, -, hred, hnoeth, hne, hsub, hpt⟩, hi⟩ :=
    (isClosed_singleton_iff_exists_isResidualSpaceAt_isClosedImmersion B S hS X.2 hN.2.2 p).1 hp
  -- Stacks 06QX
  obtain ⟨T, k, _, ⟨e⟩, f, hf, -, -⟩ :=
    (isReduced_locallyNoetherian_singleton_iff_hasFinitePresentationCover B S hS Z hZalg).1
      ⟨hred, hnoeth, hne, hsub⟩
  obtain ⟨hk, σ, ⟨a⟩⟩ := exists_fieldObject_iso T e
  let t : AlgebraicSpace.fieldSpace hS hk σ ⟶ X := ObjectProperty.homMk (yoneda.map a.hom ≫ f ≫ i)
  have ht : IsFiniteType B S hS t.hom := by
    refine ⟨isLocallyOfFiniteType_comp B S hS (isAlgebraicSpace_yoneda B S hS _)
      (isAlgebraicSpace_yoneda B S hS T) X.2 _ _
      (isLocallyOfFiniteType_of_isEtale' B S hS _ (isEtale_of_isIso B S hS _))
      (isLocallyOfFiniteType_comp B S hS (isAlgebraicSpace_yoneda B S hS T) hZalg X.2 f i
        (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf)
        (isFiniteType_of_isClosedImmersion B S hS i hi).1), ?_⟩
    exact isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hN.2.1
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (inferInstanceAs (IsAffine (Spec _)))) _
  refine ⟨AlgebraicSpace.ofHom t, AlgebraicSpace.ofHom_represents_of_mem_range t ?_, ?_⟩
  · obtain ⟨q, -⟩ : (AlgebraicSpace.ofHom t).point ∈ Set.range (ptsMap t) := by
      rw [AlgebraicSpace.range_ptsMap]
      exact Set.mem_singleton _
    refine ⟨q, ?_⟩
    rw [← hpt (pointsMap B S hS _ (yoneda.map a.hom ≫ f) q), ← pointsMap_comp_apply,
      Category.assoc]
    rfl
  · rw [AlgebraicSpace.hom_ofHom]
    exact ht

end ClosedPoints

section Theorem

variable {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- **Theorem 1.3, (1) ⇔ (3)** (`thm:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, `E` is `f`-perfect iff it is
`f`-quasi-perfect.  This is Proposition 6.2 (`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`),
a pseudo-coherent object of `D_qc(Y)` being in `D^-_coh(Y)` (Stacks 08IK). -/
theorem isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent (hX : IsNoetherianSpace X) (hY
    : IsNoetherianSpace Y)
    (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E) :
    RelativelyPerfect.IsRelativelyPerfect f E ↔ IsQuasiPerfect f E :=
  (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh f hX hY hf E
      (dminusCoh_of_isPseudoCoherent hY hEq hEpc)).1

/-- **Theorem 1.3, (1) ⇒ (2)** (`thm:stacky_all_coincide`): for `E`
pseudo-coherent and `f`-perfect, `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for every `A ∈ D^b_coh(X)`: it is
bounded by `f`-perfectness and pseudo-coherent as a tensor product of pseudo-coherent objects
(Stacks 08H4, 09J9). -/
theorem dbCoh_tensorObj_pull_of_isRelativelyPerfect {E : D B S hS Y}
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E) (h : RelativelyPerfect.IsRelativelyPerfect f E)
    (A : D B S hS X)
    (hA : DbCoh X A) : DbCoh Y (tensorObj E ((pull f).obj A)) :=
  ⟨h.2 A hA.1, RelativelyQuasiPerfect.isPseudoCoherent_tensorObj hEpc
    (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f A hA.2)⟩

/-- **Perfectness from the closed points**: on a Noetherian algebraic space `X`, an object
`M ∈ D^b_coh(X)` whose derived fibre at some representative of every closed point is perfect is
perfect.  The points at which the derived fibre of `M` is perfect form an open set (Lemma 6.7,
`isOpen_setOf_exists_represents_perf_pull`); it contains every closed point, and every point is a
generalization of a closed point (Remark 3.11, `exists_isClosedPt_mem_closure`), so it is `|X|`;
Proposition 3.12 concludes. -/
theorem perf_of_forall_isClosedPt_perf_pull (hX : IsNoetherianSpace X) {M : D B S hS X}
    (hM : DbCoh X M) (h : ∀ p : Pts X, IsClosedPt p → ∃ x : Representative X, x.Represents p ∧
      Perf x.space ((pull x.hom).obj M)) : Perf X M := by
  refine Perfectness.perf_of_fibreBoundedSome hX.1 hM.1 hM.2 fun q ↦ ?_
  obtain ⟨p, hp, hpq⟩ := AlgebraicSpace.exists_isClosedPt_mem_closure hX.1 hX.2.1 q
  obtain ⟨_, ⟨x, hxq, hx⟩, rfl⟩ := mem_closure_iff.1 hpq _
    (FourierMukai.Perfectness.isOpen_setOf_exists_represents_perf_pull hX hM) (h p hp)
  exact ⟨x, hxq, (FourierMukai.Perfectness.perf_iff_dbqc_of_representative x
    (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback x.hom M hM.2)).1 hx⟩

/-- Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces, `x : Spec k ⟶ X` a
representative of a point with `Rx_*𝒪` pseudo-coherent, and `Q` a perfect object of `D(Y)`.  If
`E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`, then `Lx^*Rf_*(E ⊗^L Q)` is bounded: by the
projection formula `Rf_*(E ⊗^L Q) ⊗^L Rx_*𝒪 ≅ Rf_*(E ⊗^L Q ⊗^L Lf^*Rx_*𝒪) ∈ D^b_qc(X)`, and
Lemma 3.3 applies. -/
private theorem dbqc_pull_push_tensorObj_of_dbCoh_tensor (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) {E Q : D B S hS Y}
    (h2 : ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A)))
    (hQ : Perf Y Q) (hEQ : Dqc Y (tensorObj E Q)) (hM : Dqc X ((push f).obj (tensorObj E Q)))
    (x : Representative X)
    (hxc : AlgebraicSpace.IsPseudoCoherent X ((push x.hom).obj (structureDerived x.space))) :
    Dbqc x.space ((pull x.hom).obj ((push f).obj (tensorObj E Q))) := by
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  have hA : Dbqc X ((push x.hom).obj (structureDerived x.space)) :=
    dbqc_push_representative_structureDerived hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (structureDerived x.space))
  have h₁ : Dbqc Y (tensorObj E L) := (h2 _ ⟨hA, hxc⟩).1
  have h₂ : Dbqc Y (tensorObj Q (tensorObj E L)) := (hasFiniteFlatDimension_of_perf hY.1 hQ).2 _ h₁
  let e₁ : tensorObj (tensorObj E Q) L ≅ tensorObj Q (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app Q) ≪≫
      (tensorAssoc E L).app Q
  have h₃ : Dbqc Y (tensorObj (tensorObj E Q) L) := Perfectness.dbqc_of_iso e₁.symm h₂
  have h₄ := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hX.1 h₃
  have := isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs (tensorObj E Q) hEQ _
    hA.2
  exact dbqc_pull_representative_of_dbqc_tensorObj_push hX.2.1 x hM
    (Perfectness.dbqc_of_iso (asIso
      (smallEtaleProjectionFormulaMap B S hS f (tensorObj E Q) _)).symm h₄)

/-- **Theorem 1.3, (2) ⇒ (3)** (`thm:stacky_all_coincide`), from the residual-space step
(`exists_representative_isPseudoCoherent_push_structureDerived`) and
`perf_of_forall_isClosedPt_perf_pull` (Lemma 6.7, Remark 3.11 and Proposition 3.12).  Let
`f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent.
If `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`, then `E` is `f`-quasi-perfect.  The proof is
in the module docstring. -/
theorem isQuasiPerfect_of_dbCoh_tensor (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E)
    (h2 : ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A))) :
    IsQuasiPerfect f E := by
  refine ⟨hEq, fun Q hQ ↦ ?_⟩
  -- `E ∈ D^b_qc(Y)`: take `A = 𝒪_X`
  have hOc : DbCoh X (structureDerived X) :=
    ⟨Perfectness.dbqc_structureDerived X,
      AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general (smallEtaleRingedSite B S
        hS X.1 X.2) (RelativelyQuasiPerfect.perf_structureObj X)⟩
  have hEb : Dbqc Y E :=
    Perfectness.dbqc_of_iso
      (((tensor Y).obj E).mapIso (smallEtaleDerivedPullbackUnitIso B S hS f) ≪≫
      (smallEtaleDerivedTensorProduct B S hS Y).unitIso E) (h2 _ hOc).1
  -- `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
  have hQE := dbCoh_tensorObj_of_perf hY.1 hQ ⟨hEb, hEpc⟩
  let bE : tensorObj Q E ≅ tensorObj E Q := ((tensorBraiding Y).app E).app Q |>.symm
  have hMY : DbCoh Y (tensorObj E Q) :=
    ⟨Perfectness.dbqc_of_iso bE hQE.1, isPseudoCoherent_of_iso bE hQE.2⟩
  have hM : DbCoh X ((push f).obj (tensorObj E Q)) :=
    dbCoh_push_of_isProper f hX hf hMY
  refine perf_of_forall_isClosedPt_perf_pull hX hM fun p hp ↦ ?_
  obtain ⟨x, hx, hxc⟩ := exists_representative_isPseudoCoherent_push_structureDerived hX p hp
  refine ⟨x, hx, (FourierMukai.Perfectness.perf_iff_dbqc_of_representative x
    (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback x.hom _ hM.2)).2 ?_⟩
  exact dbqc_pull_push_tensorObj_of_dbCoh_tensor f hX hY hf h2 hQ hMY.1.2 hM.1.2 x hxc

/-- **Theorem 1.3** (`thm:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of Noetherian
algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, the following are equivalent: `E` is
`f`-perfect; `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`; `E` is `f`-quasi-perfect.
(1) ⇔ (3): `isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent` (Proposition 6.2);
(1) ⇒ (2): `dbCoh_tensorObj_pull_of_isRelativelyPerfect`; (2) ⇒ (3):
`isQuasiPerfect_of_dbCoh_tensor`, through the residual space at a closed point
(`exists_representative_isPseudoCoherent_push_structureDerived`).

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces.  For
any $E\in D_{qc}(Y)$ pseudocoherent, the following are equivalent: (1) $E$ is $f$-perfect;
(2) $E\otimes^{\mathbf{L}}\mathbf{L}f^\ast A\in D^b_{coh}(Y)$ for all $A\in D^b_{coh}(X)$;
(3) $E$ is $f$-quasi-perfect." -/
@[paper GL26 "thm:stacky_all_coincide"]
theorem isRelativelyPerfect_tfae (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y)
    (hf : IsProperHom f) (E : D B S hS Y) (hEq : Dqc Y E)
    (hEpc : AlgebraicSpace.IsPseudoCoherent Y E) :
    List.TFAE
      [RelativelyPerfect.IsRelativelyPerfect f E,
        ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A)),
        IsQuasiPerfect f E] := by
  tfae_have 1 ↔ 3 := isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent f hX hY
      hf hEq hEpc
  tfae_have 1 → 2 := fun h A hA ↦
    dbCoh_tensorObj_pull_of_isRelativelyPerfect f hEpc h A hA
  tfae_have 2 → 3 := isQuasiPerfect_of_dbCoh_tensor
    f hX hY hf hEq hEpc
  tfae_finish

end Theorem

end FourierMukai.BaseChange
