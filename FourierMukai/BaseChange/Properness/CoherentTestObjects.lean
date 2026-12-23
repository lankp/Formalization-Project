/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.BaseChange.BoundedCoherent.Reflecting
import FourierMukai.Statements.Notions
import FourierMukai.RelativelyQuasiPerfect.Adjoint
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint

/-!
# GL26 Theorem 1.3: `f`-perfect, coherent test objects, `f`-quasi-perfect

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.3** (`thm:stacky_all_coincide`; proved in §6, `sec:properness`): let `f : Y ⟶ X` be a
proper morphism of Noetherian algebraic spaces.  For `E ∈ D_qc(Y)` pseudo-coherent, the following
are equivalent:

1. `E` is `f`-perfect;
2. `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`;
3. `E` is `f`-quasi-perfect.

## What is proved

* `exists_representative_isClosedImmersion`, `exists_representative_isFiniteTypeHom_of_isClosedPt`
  (**Remark 10.8**): a closed point of a Noetherian algebraic space has a representative that is a
  closed immersion, hence of finite type.
* `exists_representative_isPseudoCoherent_push_unitD`: the residual-space step (below).
* `isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent`,
  `dbCoh_tensorObj_pull_of_isRelativelyPerfect`: (1) ⇔ (3) and (1) ⇒ (2), from Proposition 6.2
  (`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`,
  `FourierMukai/BaseChange/Properness/Converse.lean`) and tagged AxiomMath inputs.
* `isQuasiPerfect_of_dbCoh_tensor`: (2) ⇒ (3), through the residual-space step.
* `isRelativelyPerfect_tfae`: **Theorem 1.3** (`thm:stacky_all_coincide`);
  GL26 Proposition 3.12, closed-point variant, is used directly
  (`SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`).

## The residual-space step

Every closed point `p` of a Noetherian algebraic space `X` has a representative
`i : Spec k ⟶ X` with `Ri_*𝒪_{Spec k}` pseudo-coherent
(`exists_representative_isPseudoCoherent_push_unitD`).  The residual space
`Z_p ⟶ X` at `p` (Stacks 06QZ, 06R0) is `Spec k` for a field `k` (0H1R) and, `p` being closed, a
closed immersion (0H1U), so `Ri_*𝒪_{Spec k} ∈ D^b_coh(X)`.  AxiomMath has 0H1U
(`IsResidualSpaceAt.isClosed_singleton_iff_isClosedImmersion`,
`Spaces/Decent/ResidualSpaceClosedPoint.lean`) and the pseudo-coherence of `i_*𝒪` for a closed
immersion `i` into a Noetherian space (`isPseudoCoherent_single_structureSheafPushforward`, with
`derivedModulePushforwardStructureModuleIso`).

## Proof of (2) ⇒ (3) (GL26's)

Let `Q ∈ Perf(Y)`.  Taking `A = 𝒪_X` in (2), `E ∈ D^b_coh(Y)`, so `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
(`f` proper, Stacks 08GK).  For a closed point `p` and `i` as in the residual-space step, (2) for
`A = Ri_*𝒪` gives `Q ⊗^L E ⊗^L Lf^*Ri_*𝒪 ∈ D^b_qc(Y)`, hence
`M ⊗^L Ri_*𝒪 ≅ Rf_*(E ⊗^L Q ⊗^L Lf^*Ri_*𝒪) ∈ D^b_qc(X)` (projection formula, Lemma 4.3), and
`Li^*M ∈ D^b_qc(Spec k)` by Lemma 3.3.  So every closed point has a representative at which the
derived fibre of `M` is bounded, and `M` is perfect by Proposition 3.12 (closed-point variant
⇒ (1); compare Lemma 6.7, every point specializing to a closed point).

(1) ⇒ (2): boundedness is (1), and `E ⊗^L Lf^*A` is pseudo-coherent as a tensor product of
pseudo-coherent objects on a Noetherian space (Stacks 09J9, 08H4).

## Non-vacuity

`FourierMukai/BaseChange/Properness/NonVacuity.lean`
(`isQuasiPerfect_of_isRelativelyPerfect_nonVacuity`): a Noetherian base, `f = 𝟙` proper, `E = 0`
pseudo-coherent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
  RelativeFM.Spaces.RelPerfect RelativeFM.Spaces.BoxGeneration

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
theorem exists_representative_isClosedImmersion {hZ : B.Contains (⊤_ Scheme.{u})}
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace hZ X) (p : Pts X) (hp : IsClosedPt p) :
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
theorem exists_representative_isPseudoCoherent_push_unitD (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hN : IsNoetherianSpace hZ X) (p : Pts X) (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧
      IsPseudoCoherent X ((push x.hom).obj (unitD x.space)) := by
  obtain ⟨x, hpx, hci⟩ := exists_representative_isClosedImmersion B S hS hN p hp
  refine ⟨x, hpx, ?_⟩
  have hi := Perfectness.isAffineHom_representative hZ hN.2.1 x
  exact Spaces.isPseudoCoherent_of_iso
    (derivedModulePushforwardStructureModuleIso B S hS _ hi).symm
    (isPseudoCoherent_single_structureSheafPushforward B S hS hZ hN x.hom hci)

variable (B S hS) in
/-- **Remark 10.8**: on a Noetherian algebraic space, any closed point can be represented by a
morphism of finite type.  The closed-immersion representative of
`exists_representative_isClosedImmersion` (Stacks 0H1U) is of finite type (AxiomMath's
`isFiniteType_of_isClosedImmersion`).

Source statement: On a Noetherian algebraic space, any closed point can be represented by a
morphism of finite type. See
\cite[\href{https://stacks.math.columbia.edu/tag/0H1U}{Tags 0H1U} and
\href{https://stacks.math.columbia.edu/tag/06QX}{06QX}]{StacksProject}. -/
@[paper GL26 "10.8"]
theorem exists_representative_isFiniteTypeHom_of_isClosedPt :
    ∀ (hZ : B.Contains (⊤_ Scheme.{u})) {X : AlgebraicSpaces B S hS}, IsNoetherianSpace hZ X →
      ∀ p : Pts X, IsClosedPt p → ∃ x : Representative X, x.Represents p ∧ IsFiniteTypeHom x.hom :=
        by
  intro hZ X hN p hp
  obtain ⟨x, hpx, hci⟩ := exists_representative_isClosedImmersion B S hS hN p hp
  exact ⟨x, hpx, isFiniteType_of_isClosedImmersion B S hS _ hci⟩

end ClosedPoints

section Theorem

variable
  (hZ : B.Contains (⊤_ Scheme.{u})) {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)

/-- **Theorem 1.3, (1) ⇔ (3)** (`thm:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of
Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, `E` is `f`-perfect iff it is
`f`-quasi-perfect.  This is Proposition 6.2 (`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`),
a pseudo-coherent object of `D_qc(Y)` being in `D^-_coh(Y)` (Stacks 08IK). -/
theorem isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent (hX : IsNoetherianSpace hZ X) (hY
    : IsNoetherianSpace hZ Y)
    (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E) (hEpc : IsPseudoCoherent Y E) :
    IsRelativelyPerfect f E ↔ IsQuasiPerfect f E :=
  (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ f hX hY hf E
      (dminusCoh_of_isPseudoCoherent hZ hY hEq hEpc)).1

/-- **Theorem 1.3, (1) ⇒ (2)** (`thm:stacky_all_coincide`): for `Y` Noetherian and `E ∈ D_qc(Y)`
pseudo-coherent and `f`-perfect, `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for every `A ∈ D^b_coh(X)`: it is
bounded by `f`-perfectness and pseudo-coherent as a tensor product of pseudo-coherent objects
(Stacks 08H4, 09J9). -/
theorem dbCoh_tensorObj_pull_of_isRelativelyPerfect (hY : IsNoetherianSpace hZ Y) {E : D B S hS Y}
    (hEq : Dqc Y E)
    (hEpc : IsPseudoCoherent Y E) (h : IsRelativelyPerfect f E) (A : D B S hS X)
    (hA : DbCoh X A) : DbCoh Y (tensorObj E ((pull f).obj A)) :=
  ⟨h.2 A hA.1, Dbcoh.isPseudoCoherent_tensorObj hZ hY
    hEq hEpc (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B
      S hS f A hA.1.2) (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f A
        hA.2)⟩

/-- **Theorem 1.3, (2) ⇒ (3)** (`thm:stacky_all_coincide`), from the residual-space step
(`exists_representative_isPseudoCoherent_push_unitD`) and GL26 Proposition 3.12, closed-point
variant (`SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`).  Let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent.  If
`E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`, then `E` is `f`-quasi-perfect.  The proof is in
the module docstring. -/
theorem isQuasiPerfect_of_dbCoh_tensor (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y} (hEq : Dqc Y E)
    (hEpc : IsPseudoCoherent Y E)
    (h2 : ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A))) :
    IsQuasiPerfect f E := by
  refine ⟨hEq, fun Q hQ => ?_⟩
  have hfqc : IsQuasiCompact B S hS f.hom := hf.2.1.2
  have hfqs : IsQuasiSeparated B S hS f.hom := isQuasiSeparated_of_isSeparated B S hS hf.1
  -- `E ∈ D^b_qc(Y)`: take `A = 𝒪_X`
  have hOc : DbCoh X (unitD X) :=
    ⟨Perfectness.dbqc_unitD X,
      AlgebraicGeometry.RingedSite.isPseudoCoherent_of_isPerfect_general (smallEtaleRingedSite B S
        hS X.1 X.2) (QuasiPerfectRest.perf_structureObj X)⟩
  have hEb : Dbqc Y E :=
    Perfectness.dbqc_of_iso (((tensor Y).obj E).mapIso (pullUnitIso f) ≪≫
      (smallEtaleDerivedTensorProduct B S hS Y).unitIso E) (h2 _ hOc).1
  -- `M = Rf_*(E ⊗^L Q) ∈ D^b_coh(X)`
  have hQf := hasFiniteFlatDimension_of_perf hY.1 hQ
  let bE : tensorObj Q E ≅ tensorObj E Q := ((tensorBraiding Y).app E).app Q |>.symm
  have hMY : DbCoh Y (tensorObj E Q) :=
    ⟨Perfectness.dbqc_of_iso bE (hQf.2 E hEb),
      isPseudoCoherent_of_iso bE
        (Space.isPseudoCoherent_smallEtaleDerivedTensor_of_isPerfect (Z := Y) Q E hQ hEpc)⟩
  have hM : DbCoh X ((push f).obj (tensorObj E Q)) :=
    dbCoh_push_of_isProper hZ f hY hX hf hMY
  refine SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed hZ hX.1 hX.2.1 hM.1 hM.2
    fun p hp => ?_
  obtain ⟨x, hx, hxc⟩ := exists_representative_isPseudoCoherent_push_unitD hZ hX p hp
  refine ⟨x, hx, ?_⟩
  -- condition (3) of Proposition 3.12 for `M` at `x`, then Lemma 3.3
  have hA : Dbqc X ((push x.hom).obj (unitD x.space)) :=
    dbqc_push_representative_unitD hZ hX.2.1 x
  let L := (pull f).obj ((push x.hom).obj (unitD x.space))
  have h₁ : Dbqc Y (tensorObj E L) := (h2 _ ⟨hA, hxc⟩).1
  have h₂ : Dbqc Y (tensorObj Q (tensorObj E L)) := hQf.2 _ h₁
  let e₁ : tensorObj (tensorObj E Q) L ≅ tensorObj Q (tensorObj E L) :=
    ((tensor Y).flip.obj L).mapIso (((tensorBraiding Y).app E).app Q) ≪≫
      (tensorAssoc E L).app Q
  have h₃ : Dbqc Y (tensorObj (tensorObj E Q) L) := Perfectness.dbqc_of_iso e₁.symm h₂
  have h₄ := dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hX.1 h₃
  have := Spaces.BaseChange.isIso_projectionFormulaMap f hfqc hfqs (tensorObj E Q) hMY.1.2 _ hA.2
  exact dbqc_pull_representative_of_dbqc_tensorObj_push hZ hX.2.1 x
      hM.1.2
    (Perfectness.dbqc_of_iso (asIso (BaseChange.projectionFormulaMap f (tensorObj E Q) _)).symm h₄)

/-- **Theorem 1.3** (`thm:stacky_all_coincide`): for a proper morphism `f : Y ⟶ X` of Noetherian
algebraic spaces and `E ∈ D_qc(Y)` pseudo-coherent, the following are equivalent: `E` is
`f`-perfect; `E ⊗^L Lf^*A ∈ D^b_coh(Y)` for all `A ∈ D^b_coh(X)`; `E` is `f`-quasi-perfect.
(1) ⇔ (3): `isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent` (Proposition 6.2);
(1) ⇒ (2): `dbCoh_tensorObj_pull_of_isRelativelyPerfect`; (2) ⇒ (3):
`isQuasiPerfect_of_dbCoh_tensor`, through the residual space at a closed point
(`exists_representative_isPseudoCoherent_push_unitD`).

Source statement: "Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces.  For
any $E\in D_{qc}(Y)$ pseudocoherent, the following are equivalent: (1) $E$ is $f$-perfect;
(2) $E\otimes^{\mathbf{L}}\mathbf{L}f^\ast A\in D^b_{coh}(Y)$ for all $A\in D^b_{coh}(X)$;
(3) $E$ is $f$-quasi-perfect." -/
@[paper GL26 "thm:stacky_all_coincide"]
theorem isRelativelyPerfect_tfae (hX : IsNoetherianSpace hZ X) (hY : IsNoetherianSpace hZ Y)
    (hf : IsProperHom f) (E : D B S hS Y) (hEq : Dqc Y E) (hEpc : IsPseudoCoherent Y E) :
    List.TFAE
      [IsRelativelyPerfect f E,
        ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A)),
        IsQuasiPerfect f E] := by
  tfae_have 1 ↔ 3 := isRelativelyPerfect_iff_isQuasiPerfect_of_isPseudoCoherent hZ f hX hY
      hf hEq hEpc
  tfae_have 1 → 2 := fun h A hA =>
    dbCoh_tensorObj_pull_of_isRelativelyPerfect
        hZ f
      hY hEq hEpc h A hA
  tfae_have 2 → 3 := isQuasiPerfect_of_dbCoh_tensor
    hZ f hX hY hf hEq hEpc
  tfae_finish

end Theorem

end RelativeFM.Spaces.Properness
