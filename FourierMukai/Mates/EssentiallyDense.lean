/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.ClopenSplit
public import FourierMukai.Mates.TorConverse
public import FourierMukai.Mates.DeltaQc
public import StacksFrontier.AlgebraicGeometry.Spaces.ClopenPointSetDecomposition
public import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.UnramifiedDiagonal
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange

/-!
# `Ls^*` is essentially dense on `D_qc` for `s` separated étale

The version for `D_qc` of **[Lan26c, Proposition 1.4]**, used for GL26 **Lemma 7.20**
(`lem:characterize_tor-independence`), (1) ⟹ (3): for a separated étale morphism `s : Y ⟶ X` of
quasi-compact quasi-separated algebraic spaces, every `F ∈ D_qc(Y)` is a retract of `Ls^*E` for
some `E ∈ D_qc(X)`.  It is used by `torIndep_of_isIso_theta_of_chartData`
(`FourierMukai/Mates/EssentiallyDenseCharts.lean`).

## Main results

* `SepEtale.exists_retract_pull_push`: for `s : Y ⟶ X` étale, separated, quasi-compact and
  quasi-separated and `F ∈ D_qc(Y)`, `F` is a retract of `Ls^* Rs_* F` (on `D(𝒪)`; the spaces
  need not be quasi-compact or quasi-separated).
* **`essentialDensity`**: the statement on `D_qc` of
  quasi-compact quasi-separated spaces, with `E = Rs_*F`.
* `essentiallyDense₀_pull`: `Ls^* : D_qc(X) ⥤ D_qc(Y)` is essentially dense in the sense of
  GL26 §2.1 (`FourierMukai.CategoricalPreliminaries.EssentiallyDense₀`), the hypothesis of GL26
  Lemma 2.3 (3).
* `SepEtale.exists_iso_biprod_pull_push`: the direct summand form, `Ls^* Rs_* F ≅ F ⊕ G'` with
  `G' ∈ D_qc(Y)` (on `D(𝒪)`).  The two forms are equivalent, since `D_qc` is idempotent complete.

## Implementation notes

### Proof

Let `W = Y ×_X Y` with projections `p₁, p₂` and diagonal `Δ`.

1. *Geometry* (`SepEtale.exists_complement`): `Δ` is an open immersion (`s` is unramified, Stacks
   05W1, AxiomMath's `isOpenImmersion_diagonal_of_isUnramified`) and a closed immersion (`s` is
   separated), so its image in `|W|` is open and closed, and its complement is the image of an open
   and closed subspace `j : V ⟶ W` (AxiomMath's `exists_clopen_subspace_decomposition_of_isClopen`;
   compare AxiomMath's `exists_diagonalComplement_decomposition`).
   `Δ` and `j` are flat, quasi-compact, quasi-separated monomorphisms.
2. *Splitting* (`FourierMukai/Mates/ClopenSplit.lean`): the unit `G ⟶ RΔ_* LΔ^* G` has a section for
   `G ∈ D_qc(W)`.
3. *Base change*: `Ls^* Rs_* F ≅ Rp₂_* Lp₁^* F` (flat base change, Stacks 08IR), and
   `Rp₂_* RΔ_* LΔ^* Lp₁^* F ≅ F` (`diagIso`: `Δ ≫ p₁ = 𝟙 = Δ ≫ p₂`).  With `G = Lp₁^*F`, the
   section of step 2 exhibits `F` as a retract of `Ls^* Rs_* F` (`exists_retract_of_section`),
   and the decomposition `G ≅ RΔ_*LΔ^*G ⊕ Rj_*Lj^*G` gives the summand form
   (`nonempty_iso_biprod_of_isIso`), with `G' = Rp₂_* Rj_* Lj^* Lp₁^* F`.

The underived statement for modules is Stacks 0HAP, AxiomMath's `counitSplitEpiOfSeparatedEtale`.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`,
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`,
`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
`AlgebraicGeometry.Space.TorIndependent.symm`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`,
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`.

### Non-vacuity

`FourierMukai.Examples.isEtale_isSeparated_id`: the identity of a space is étale and separated, so
the hypotheses on `s` are satisfiable (and `Sp` is inhabited, `nonempty_sp`).

## References

* [Lan26c] Proposition 1.4.
* [GL26] Lemmas 2.3 and 7.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 05W1, 08IR, 0HAP.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Mates

open FourierMukai.CategoricalPreliminaries

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace SepEtale

variable {Y X : AlgebraicSpaces B S hS} (s : Y ⟶ X)

/-- The first projection. -/
def p₁ : AlgebraicSpaces.fiberProduct B S hS s s ⟶ Y :=
    ObjectProperty.homMk (pullback.fst s.hom s.hom)

/-- The second projection. -/
def p₂ : AlgebraicSpaces.fiberProduct B S hS s s ⟶ Y :=
    ObjectProperty.homMk (pullback.snd s.hom s.hom)

/-- The diagonal `Δ : Y ⟶ Y ×_X Y`. -/
def diag : Y ⟶ AlgebraicSpaces.fiberProduct B S hS s s :=
    ObjectProperty.homMk (pullback.diagonal s.hom)

/-- The morphism of sheaves underlying the first projection `p₁ : Y ×_X Y ⟶ Y` is the first
projection of the fibre product of sheaves. -/
@[simp] lemma p₁_hom : (p₁ s).hom = pullback.fst s.hom s.hom := rfl

/-- The morphism of sheaves underlying the second projection `p₂ : Y ×_X Y ⟶ Y` is the second
projection of the fibre product of sheaves. -/
@[simp] lemma p₂_hom : (p₂ s).hom = pullback.snd s.hom s.hom := rfl

/-- The morphism of sheaves underlying the diagonal `Δ : Y ⟶ Y ×_X Y` is the diagonal of the fibre
product of sheaves. -/
@[simp] lemma diag_hom : (diag s).hom = pullback.diagonal s.hom := rfl

/-- The diagonal `Δ : Y ⟶ Y ×_X Y` is a section of the first projection. -/
lemma diag_p₁ : diag s ≫ p₁ s = 𝟙 Y :=
  ObjectProperty.hom_ext _ (pullback.diagonal_fst s.hom)

/-- The diagonal `Δ : Y ⟶ Y ×_X Y` is a section of the second projection. -/
lemma diag_p₂ : diag s ≫ p₂ s = 𝟙 Y :=
  ObjectProperty.hom_ext _ (pullback.diagonal_snd s.hom)

instance mono_diag : Mono (diag s) := mono_of_mono_fac (diag_p₁ s)

attribute [local instance] pointTopology

/-- The complement of the diagonal of a separated étale morphism `s`: an algebraic space `V` with
a flat, quasi-compact, quasi-separated monomorphism `j : V ⟶ Y ×_X Y` whose image in
`|Y ×_X Y|` is the complement of the image of the diagonal (the diagonal is open and closed). -/
theorem exists_complement (het : IsEtale B S hS s.hom) (hsep : IsSeparated B S hS s.hom) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ AlgebraicSpaces.fiberProduct B S hS s s), Mono j ∧
      IsFlatHom j ∧
      IsQuasiCompact B S hS j.hom ∧ IsQuasiSeparated B S hS j.hom ∧
      Set.range (pointsMap B S hS V.1 j.hom) =
        (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := by
  have hΔo : IsOpenImmersion B S hS (pullback.diagonal s.hom) :=
    isOpenImmersion_diagonal_of_isUnramified B S hS Y.2 X.2 s.hom
      (isUnramified_of_isEtale B S hS het)
  have hW := isAlgebraicSpace_pullback B S hS s.hom s.hom Y.2 Y.2 X.2
  have hopen := isOpen_range_pointsMap_of_isOpenImmersion B S hS (pullback.diagonal s.hom) hΔo
  have hclosed := isClosed_range_pointsMap_of_isClosedImmersion B S hS hW
    (pullback.diagonal s.hom) hsep
  obtain ⟨C, D', hCo, hCc, -, -, -, -, -, hC⟩ :=
    exists_clopen_subspace_decomposition_of_isClopen B S hS hW _ hopen hclosed
  have hmono : Mono C.ι := mono_of_isOpenImmersion B S hS C.ι hCo.2
  refine ⟨⟨C.toFunctor, hCo.1⟩, ObjectProperty.homMk C.ι, ?_, ?_, ?_, ?_, hC⟩
  · exact (ObjectProperty.ι _).mono_of_mono_map hmono
  · exact isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hCo.2)
  · exact isQuasiCompact_of_isClosedImmersion' B S hS hCc.2
  · exact isQuasiSeparated_of_mono B S hS _ hmono

/-- The diagonal of an étale morphism is flat: it is an open immersion (Stacks 05W1). -/
theorem isFlat_diag (het : IsEtale B S hS s.hom) : IsFlatHom (diag s) :=
  isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS
    (isOpenImmersion_diagonal_of_isUnramified B S hS Y.2 X.2 s.hom
      (isUnramified_of_isEtale B S hS het)))

/-- The diagonal of a separated morphism is quasi-compact: it is a closed immersion. -/
theorem isQuasiCompact_diag (hsep : IsSeparated B S hS s.hom) :
    IsQuasiCompact B S hS (diag s).hom :=
  isQuasiCompact_of_isClosedImmersion' B S hS hsep

/-- The diagonal is quasi-separated: it is a monomorphism. -/
theorem isQuasiSeparated_diag : IsQuasiSeparated B S hS (diag s).hom :=
  isQuasiSeparated_of_mono B S hS _ (mono_of_mono_fac (pullback.diagonal_fst s.hom))

/-- `Lp₁^* ⋙ LΔ^* ≅ 𝟭`. -/
def diagPullIso : pull (p₁ s) ⋙ pull (diag s) ≅ 𝟭 (D B S hS Y) :=
  (pullComp B S hS (diag s) (p₁ s)).symm ≪≫ eqToIso (by rw [diag_p₁]) ≪≫
    (DerivedPullbackComposition.canonical B S hS).idIso Y

/-- `RΔ_* ⋙ Rp₂_* ≅ 𝟭`. -/
def diagPushIso : push (diag s) ⋙ push (p₂ s) ≅ 𝟭 (D B S hS Y) :=
  ((pullPushData B S hS).pushComp (diag s) (p₂ s)).symm ≪≫ eqToIso (by rw [diag_p₂]) ≪≫
    (pullPushData B S hS).pushId Y

/-- `Rp₂_* RΔ_* LΔ^* Lp₁^* F ≅ F`. -/
def diagIso (F : D B S hS Y) :
    (push (p₂ s)).obj ((push (diag s)).obj ((pull (diag s)).obj ((pull (p₁ s)).obj F))) ≅ F :=
  (diagPushIso s).app _ ≪≫ (diagPullIso s).app F

/-- The version of **[Lan26c, Proposition 1.4]** for `D_qc`, as a splitting on `D(𝒪)`: for `s : Y ⟶
X` étale, separated, quasi-compact and quasi-separated, every `F ∈ D_qc(Y)` is a retract of `Ls^*
Rs_* F`. -/
theorem exists_retract_pull_push (het : IsEtale B S hS s.hom)
    (hsep : IsSeparated B S hS s.hom) (hqc : IsQuasiCompact B S hS s.hom)
    (hqs : IsQuasiSeparated B S hS s.hom) (F : D B S hS Y) (hF : Dqc Y F) :
    ∃ (i : F ⟶ (push s ⋙ pull s).obj F) (r : (push s ⋙ pull s).obj F ⟶ F), i ≫ r = 𝟙 F := by
  obtain ⟨V, j, hjm, hjfl, hjqc, hjqs, hj⟩ := exists_complement s het hsep
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B S hS s s
  have hθ := isIso_theta_app_of_isFlat hsq hqc hqs
    (isFlat_of_isEtale B S hS het) F hF
  have hG : Dqc (AlgebraicSpaces.fiberProduct B S hS s s) ((pull (p₁ s)).obj F) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₁ s) F hF
  obtain ⟨τ, hτ⟩ := exists_section_unit_of_clopen_pair (diag s) j
    (isFlat_diag s het) (isQuasiCompact_diag s hsep)
    (isQuasiSeparated_diag s) hjfl hjqc hjqs
    (fun x ↦ by
      by_cases hx : x ∈ Set.range (pointsMap B S hS Y.1 (diag s).hom)
      · exact Or.inl hx
      · exact Or.inr (hj ▸ hx))
    (fun x y h ↦ by
      have hy : pointsMap B S hS V.1 j.hom y ∈
          (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := hj ▸ ⟨y, rfl⟩
      exact hy ⟨x, h⟩)
    ((pull (p₁ s)).obj F) hG
  exact exists_retract_of_section hθ (diagIso s F) τ _ hτ

/-- The version of **[Lan26c, Proposition 1.4]** for `D_qc`, direct summand form: for `s : Y ⟶ X`
étale, separated, quasi-compact and quasi-separated and `F ∈ D_qc(Y)`, `Ls^* Rs_* F ≅ F ⊕ G'` for
some `G' ∈ D_qc(Y)`. -/
theorem exists_iso_biprod_pull_push (het : IsEtale B S hS s.hom)
    (hsep : IsSeparated B S hS s.hom) (hqc : IsQuasiCompact B S hS s.hom)
    (hqs : IsQuasiSeparated B S hS s.hom) (F : D B S hS Y) (hF : Dqc Y F) :
    ∃ G' : D B S hS Y, Dqc Y G' ∧ Nonempty ((push s ⋙ pull s).obj F ≅ F ⊞ G') := by
  obtain ⟨V, j, hjm, hjfl, hjqc, hjqs, hj⟩ := exists_complement s het hsep
  have hsq := AlgebraicSpaces.isPullback_fiberProduct B S hS s s
  have hθ := isIso_theta_app_of_isFlat hsq hqc hqs
    (isFlat_of_isEtale B S hS het) F hF
  have hG : Dqc (AlgebraicSpaces.fiberProduct B S hS s s) ((pull (p₁ s)).obj F) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₁ s) F hF
  have hiso := isIso_unitPair_of_clopen_pair (diag s) j
    (isFlat_diag s het) (isQuasiCompact_diag s hsep)
    (isQuasiSeparated_diag s) hjfl hjqc hjqs
    (fun x ↦ by
      by_cases hx : x ∈ Set.range (pointsMap B S hS Y.1 (diag s).hom)
      · exact Or.inl hx
      · exact Or.inr (hj ▸ hx))
    (fun x y h ↦ by
      have hy : pointsMap B S hS V.1 j.hom y ∈
          (Set.range (pointsMap B S hS Y.1 (diag s).hom))ᶜ := hj ▸ ⟨y, rfl⟩
      exact hy ⟨x, h⟩)
    ((pull (p₁ s)).obj F) hG
  have := delta_push (p₂ s)
  refine ⟨(push (p₂ s)).obj ((push j).obj ((pull j).obj ((pull (p₁ s)).obj F))),
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS (p₂ s)
      (IntegralTransform.isQuasiCompact_hom_of_isPullback hsq hqc)
      (IntegralTransform.isQuasiSeparated_hom_of_isPullback hsq hqs) _
      (AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc hjqs _
        (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j _
        hG)), ?_⟩
  exact nonempty_iso_biprod_of_isIso (P := pull (p₁ s)) (R := push (p₂ s)) hθ
    (asIso (unitPair (pullPushAdj (diag s)) (pullPushAdj j) ((pull (p₁ s)).obj F)))
    (diagIso s F)

end SepEtale

section Statement

/-- The version of **[Lan26c, Proposition 1.4]** for `D_qc` (GL26 Lemma 7.20 (1) ⟹ (3)):
for a separated étale morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces,
every `F ∈ D_qc(Y)` is a retract of `Ls^*E` for some `E ∈ D_qc(X)` (namely `E = Rs_*F`). -/
theorem essentialDensity :
    ∀ {Y X : Sp B S hS} (s : Y ⟶ X), IsEtale B S hS s.hom.hom → IsSeparated B S hS s.hom.hom →
      ∀ F : dqcPullPushData.obj Y, ∃ E : dqcPullPushData.obj X,
        Nonempty (Retract F ((dqcPullPushData.pull s).obj E)) := by
  intro Y X s het hsep F
  obtain ⟨i, r, hir⟩ := SepEtale.exists_retract_pull_push s.hom
    het hsep (isQcqsHom s).qc (isQcqsHom s).qs F.obj F.property
  exact ⟨⟨(push s.hom).obj F.obj, AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B
    S hS s.hom (isQcqsHom s).qc (isQcqsHom s).qs F.obj F.property⟩,
    ⟨{ i := ObjectProperty.homMk i
       r := ObjectProperty.homMk r
       retract := ObjectProperty.hom_ext _ hir }⟩⟩

/-- The version of **[Lan26c, Proposition 1.4]** for `D_qc`, in the terminology of GL26 §2.1: for a
separated étale morphism `s : Y ⟶ X` of quasi-compact quasi-separated algebraic spaces, the
functor `Ls^* : D_qc(X) ⥤ D_qc(Y)` is essentially dense (`EssentiallyDense₀`: every object of
`D_qc(Y)` lies in `⟨Ls^*E⟩₁` for some `E`; here it is even a retract of `Ls^*E`), the hypothesis of
GL26 Lemma 2.3 (3) (`lem:prewhiskering_by_ess_dense_reflects_isos`). -/
theorem essentiallyDense₀_pull {Y X : Sp B S hS} (s : Y ⟶ X)
    (het : IsEtale B S hS s.hom.hom) (hsep : IsSeparated B S hS s.hom.hom) :
    haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
    EssentiallyDense₀ (dqcRestriction.pull s) :=
  haveI := dqcRestriction_isTriangulated (S := S) (hS := hS)
  essentiallyDense₀_of_retract _ fun F ↦
    essentialDensity s het hsep F

end Statement

end FourierMukai.Mates
