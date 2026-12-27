/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.Equivalence.Generation
public import FourierMukai.BaseChange.Adjoints.AdjointKernel
public import FourierMukai.BaseChange.Adjoints.Transform
public import FourierMukai.BaseChange.BoundedCoherent.Preservation
public import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
public import FourierMukai.BaseChange.BoundedCoherent.Reflecting
public import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.AlgebraicSpace.Supported.Basic
public import FourierMukai.CategoricalPreliminaries.Basic

/-!
# GL26 Lemma 10.9: full faithfulness and equivalences on `D_qc`, `D^b_coh` and `Perf`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

**Lemma 10.9** (`lem:equivalences_induced`): let `f_i : Y_i ⟶ S` be proper flat morphisms of
Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_S Y₂)` relatively perfect over each `Y_i`.  The
following are equivalent: (1) `Φ_K` is fully faithful (resp. an equivalence) on `D_qc`; (2) `Φ_K`
restricts to a fully faithful functor (resp. an equivalence) on `D^b_coh`; (3) the same on `Perf`.
In particular these conditions can be tested on a single compact generator.

## Main results

* `tfae_fFOrEquivOn_dqc_dbCoh_perf`: **Lemma 10.9**, both cases, with `Φ_K = transformOver f₁ f₂ K`
  on `D(𝒪_{Y₁})` and the restrictions of `Statements/Notions.lean` (`FFOrEquivOn`);
  `tfae_fFOrEquivOn_dqc_dbCoh_perf_core`: the same for `K ∈ D_qc` pseudo-coherent (boundedness of
  `K` is not used), the two cases side by side.
* `tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`: **the "in particular" clause** (GL26's precise
  statement at the end of the proof): with `η`, `ε` the unit and counit of an adjunction
  `Φ_K ⊣ R` on `D_qc`, and compact generators `G_i` of `D_qc(Y_i)`, `Φ_K` is fully faithful iff
  `η_{G₁}` is invertible, and an equivalence iff `η_{G₁}` and `ε_{G₂}` are invertible.

## Implementation notes

### Proof

The categorical part is `FourierMukai/Equivalence/Generation.lean` (`fullyFaithful_tfae`,
`isEquivalence_tfae`), applied to `Φ_K` on `D_qc` (`BaseChange.transform`, which is
`transformOver` restricted to `D_qc`, `transformDqcIso`) and its right adjoint `Φ_{K^r}`
(Proposition 9.3 (1), `BaseChange.exists_adjunction_rightAdjointKernel`):
* `Φ_K` restricts to `D^b_coh` and to `Perf`, `K` being relatively perfect over `Y₁` and `Y₂`
  (Lemma 6.14 for the identity of `S'`);
* compact objects of `D_qc(Y_i)` are the perfect ones (Stacks 09M8), and `D_qc(Y_i)` has a compact
  generator (Stacks 09IY, `RelativelyQuasiPerfect.exists_isCompactGeneratorQc`);
* `Perf ⊆ D^b_coh` (Proposition 3.12 (1) ⇒ (2) and Stacks 08G8);
* for equivalences, "on `D_qc`" and "on `Perf`" agree by Lemma 2.5, and `Φ_{K^r}` maps `D^b_coh`
  into `D^b_coh` (Corollary 9.4, `BaseChange.dbCoh_obj_of_rightAdjointKernel`).

The statements hold without flatness of `f₁`, `f₂`.

### Non-vacuity

The hypotheses on `K` are satisfied by the zero kernel
(`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`,
`FourierMukai.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); compact generators
exist (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`).

## References

* [GL26] Lemma 10.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08G8, 09IY, 09M8.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  FourierMukai.WeakApproximability

namespace FourierMukai.Equivalence

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

open FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries FourierMukai.Duality
  FourierMukai.RelativelyPerfect FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### `D^b_coh` and `Perf` -/

section Subcategories

variable {X : AlgebraicSpaces B S hS}

/-- `Perf(X)` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_perf : (Perf X).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ RingedSite.IsPerfect.of_iso _ h e⟩

/-- **The compact objects of `D_qc(X)` are the perfect ones** (Stacks 09M8), as properties of
`D_qc(X)`. -/
theorem compactObjectProperty_eq
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    compactObjectProperty.{u} (Dqc X).FullSubcategory = fun A ↦ Perf X A.obj := by
  funext A
  exact propext (compactObjectProperty_iff.trans <| isCompactAb_iff_perf hXqc hXqs A)

/-- A compact generator of `D_qc(X)` (`AlgebraicSpace.IsCompactGeneratorQc`) is compact
(`IsCompactAb`) and a generator in the sense of `IsZeroDetecting` (GL26 §2.1), as an
object of the triangulated category `D_qc(X)`. -/
theorem isCompactAb_and_isZeroDetecting
    {P : (Dqc X).FullSubcategory} (hP : IsCompactGeneratorQc P) :
    IsCompactAb.{u} P ∧ IsZeroDetecting P :=
  ⟨(CategoricalPreliminaries.isCompactObject_iff_isCompactAb P).1 hP.isCompactObject,
    isZeroDetecting_of_isCompactGeneratorQc hP⟩

/-- **`D_qc(X)` has a compact generator** (Stacks 09IY), in GL26's sense (`IsZeroDetecting`, GL26
§2.1). -/
theorem exists_compactGenerator
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) :
    ∃ G : (Dqc X).FullSubcategory, IsCompactAb.{u} G ∧ IsZeroDetecting G := by
  obtain ⟨P, hP⟩ := exists_isCompactGeneratorQc X hXqc hXqs
  exact ⟨P, isCompactAb_and_isZeroDetecting hP⟩

/-- A functor `G : D(𝒪_X) ⥤ D(𝒪_Y)` restricting to `F` on `D_qc` is fully faithful on `D_qc` iff
`F` is fully faithful. -/
theorem fullyFaithfulOn_dqc_iff {Y : AlgebraicSpaces B S hS} {G : D B S hS X ⥤ D B S hS Y}
    {F : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (e : F ⋙ (Dqc Y).ι ≅ (Dqc X).ι ⋙ G) :
    FullyFaithfulOn (Dqc X) (Dqc Y) G ↔ F.Full ∧ F.Faithful :=
  have : (Dqc Y).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc Y
  (fullyFaithfulOn_iff_of_iso e le_rfl).trans
    (fullyFaithfulOn_iff_of_forall (fun X ↦ X.property) (fun Y ↦ Y.property))

/-- A functor `G : D(𝒪_X) ⥤ D(𝒪_Y)` restricting to `F` on `D_qc` is an equivalence on `D_qc` iff `F`
is an equivalence. -/
theorem isEquivalenceOn_dqc_iff {Y : AlgebraicSpaces B S hS} {G : D B S hS X ⥤ D B S hS Y}
    {F : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (e : F ⋙ (Dqc Y).ι ≅ (Dqc X).ι ⋙ G) :
    IsEquivalenceOn (Dqc X) (Dqc Y) G ↔ F.IsEquivalence :=
  have : (Dqc Y).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc Y
  (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).trans
    (isEquivalenceOn_iff_of_forall (fun X ↦ X.property) (fun Y ↦ Y.property))

/-- The compact objects of `D_qc(X)`, for `X` Noetherian, lie in `D^b_coh(X)`: they are perfect. -/
theorem compactObjectProperty_le_dbCoh
    (hX : IsNoetherianSpace X) :
    compactObjectProperty.{u} (Dqc X).FullSubcategory ≤ fun A ↦ DbCoh X A.obj := by
  rw [compactObjectProperty_eq hX.1 hX.2.1]
  exact fun A h ↦ Perfectness.perf_le_dbCoh hX.1 _ h

section Restriction

variable {Y : AlgebraicSpaces B S hS}
  {G : D B S hS X ⥤ D B S hS Y}
  {F : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory}
  {R : (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory} [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma 10.9 for full faithfulness** (`lem:equivalences_induced`), for an exact functor
`F : D_qc(X) ⥤ D_qc(Y)` of Noetherian algebraic spaces with a right adjoint, preserving compact
objects and `D^b_coh`, and the restriction of a functor `G : D(𝒪_X) ⥤ D(𝒪_Y)`. -/
theorem fullyFaithfulOn_dqc_dbCoh_perf_tfae (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (adj : F ⊣ R) (e : F ⋙ (Dqc Y).ι ≅ (Dqc X).ι ⋙ G)
    (hFc : ∀ A, IsCompactAb.{u} A → IsCompactAb.{u} (F.obj A))
    (hF : ∀ A, DbCoh X A.obj → DbCoh Y (F.obj A).obj) :
    List.TFAE [FullyFaithfulOn (Dqc X) (Dqc Y) G, FullyFaithfulOn (DbCoh X) (DbCoh Y) G,
      FullyFaithfulOn (Perf X) (Perf Y) G] := by
  have : HasCoproducts.{u} (Dqc X).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) X.1 X.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator hX.1 hX.2.1
  have hcat := fullyFaithful_tfae adj hFc (fun A ↦ DbCoh X A.obj) (fun A ↦ DbCoh Y A.obj)
    (compactObjectProperty_le_dbCoh hX) hF hG₁c hG₁
  rw [compactObjectProperty_eq hX.1 hX.2.1, compactObjectProperty_eq hY.1 hY.2.1,
    ← fullyFaithfulOn_dqc_iff e, ← fullyFaithfulOn_iff_of_iso e dbCoh_le_dqc,
    ← fullyFaithfulOn_iff_of_iso e Perfectness.perf_le_dqc] at hcat
  exact hcat

/-- **Lemma 10.9 for equivalences** (`lem:equivalences_induced`): as
`fullyFaithfulOn_dqc_dbCoh_perf_tfae`, when the right adjoint preserves `D^b_coh` as well. -/
theorem isEquivalenceOn_dqc_dbCoh_perf_tfae (hX : IsNoetherianSpace X)
    (hY : IsNoetherianSpace Y) (adj : F ⊣ R) (e : F ⋙ (Dqc Y).ι ≅ (Dqc X).ι ⋙ G)
    (hFc : ∀ A, IsCompactAb.{u} A → IsCompactAb.{u} (F.obj A))
    (hF : ∀ A, DbCoh X A.obj → DbCoh Y (F.obj A).obj)
    (hR : ∀ A, DbCoh Y A.obj → DbCoh X (R.obj A).obj) :
    List.TFAE [IsEquivalenceOn (Dqc X) (Dqc Y) G, IsEquivalenceOn (DbCoh X) (DbCoh Y) G,
      IsEquivalenceOn (Perf X) (Perf Y) G] := by
  have : HasCoproducts.{u} (Dqc X).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) X.1 X.2
  have : HasCoproducts.{u} (Dqc Y).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y.1 Y.2
  obtain ⟨G₁, hG₁c, hG₁⟩ := exists_compactGenerator hX.1 hX.2.1
  obtain ⟨G₂, hG₂c, hG₂⟩ := exists_compactGenerator hY.1 hY.2.1
  have hcat := isEquivalence_tfae adj hFc (fun A ↦ DbCoh X A.obj) (fun A ↦ DbCoh Y A.obj)
    (compactObjectProperty_le_dbCoh hX) (compactObjectProperty_le_dbCoh hY) hF hR hG₁c hG₁ hG₂c hG₂
  rw [compactObjectProperty_eq hX.1 hX.2.1, compactObjectProperty_eq hY.1 hY.2.1,
    ← isEquivalenceOn_dqc_iff e, ← isEquivalenceOn_iff_of_iso e dbCoh_le_dqc dbCoh_le_dqc,
    ← isEquivalenceOn_iff_of_iso e Perfectness.perf_le_dqc Perfectness.perf_le_dqc] at hcat
  exact hcat

end Restriction

end Subcategories

/-! ### `Φ_K` on `D_qc` -/

section Transform

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
  (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
  (K : (Dqc (pullback f₁ f₂)).FullSubcategory)

/-- `Φ_K` on `D_qc` (`BaseChange.transform`) is `transformOver f₁ f₂ K` restricted to
`D_qc` (definitionally). -/
def transformDqcIso :
    BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hqc hqs
        K ⋙
        (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K.obj :=
  BaseChange.transformCompιIso _ _ hqc hqs K

/-- `Φ_K` on `D_qc` commutes with shifts, as the composite of `Lp₁^*`, `- ⊗^L K` and `Rp₂_*`. -/
instance instCommShiftTransform : (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
    hqc hqs K).CommShift ℤ :=
  inferInstanceAs ((pullQc (pullback.fst f₁ f₂) ⋙ tensorQcRight K ⋙
    pushQc (pullback.snd f₁ f₂) hqc hqs).CommShift ℤ)

/-- `Φ_K` on `D_qc` is exact, as the composite of `Lp₁^*`, `- ⊗^L K` and `Rp₂_*`. -/
instance isTriangulated_transform : (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
    hqc hqs K).IsTriangulated :=
  inferInstanceAs ((pullQc (pullback.fst f₁ f₂) ⋙ tensorQcRight K ⋙
    pushQc (pullback.snd f₁ f₂) hqc hqs).IsTriangulated)

end Transform

/-! ### Lemma 10.9 -/

section Main

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **`Φ_K` maps compact objects of `D_qc` to compact objects**: the compact objects are the
perfect ones (Stacks 09M8) and `Φ_K(Perf) ⊆ Perf` for `K` relatively perfect over `Y₂` (Lemma 5.7
and Proposition 5.6, (1) ⇒ (2)). -/
theorem transform_isCompactAb (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂)
    (hW : IsNoetherianSpace (pullback f₁ f₂)) (hf₁ : IsProperHom f₁)
    (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj) (A : (Dqc Y₁).FullSubcategory)
    (hA : IsCompactAb.{u} A) :
    IsCompactAb.{u}
      ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hqc hqs K).obj A) := by
  rw [isCompactAb_iff_perf hY₁.1 hY₁.2.1] at hA
  rw [isCompactAb_iff_perf hY₂.1 hY₂.2.1]
  rw [BaseChange.transform_obj_obj]
  exact perf_transformOver_obj_of_isQuasiPerfect_snd f₁ f₂
      (isQuasiPerfect_of_isRelativelyPerfect
    (pullback.snd f₁ f₂) hY₂ hW
    (isProperHom_snd hf₁) hKpc h2) A.obj hA

/-- **Lemma 10.9, the "in particular" clause** (GL26's precise statement at the end of the proof of
`lem:equivalences_induced`).  Let `f₁`, `f₂` be proper over the Noetherian `S'`, and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over `Y₂`.  Let `η`, `ε` be the unit
and counit of an adjunction `Φ_K ⊣ R` on `D_qc` (`Φ_K ⊣ Φ_{K^r}` by Proposition 9.3 (1)), and `G_i`
compact generators of `D_qc(Y_i)`.  Then `Φ_K` is fully faithful on `D_qc` iff `η_{G₁}` is
invertible, and an equivalence iff `η_{G₁}` and `ε_{G₂}` are invertible.

It implies the printed statement, whose hypotheses are those of Lemma 10.9. -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_generator
    (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) (hf₁ : IsProperHom f₁)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj) (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (adj : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      hp₂.qc hp₂.qs K ⊣ R) {G₁ : (Dqc Y₁).FullSubcategory}
    (hG₁c : IsCompactAb.{u} G₁) (hG₁ : IsZeroDetecting G₁)
    {G₂ : (Dqc Y₂).FullSubcategory} (hG₂c : IsCompactAb.{u} G₂)
    (hG₂ : IsZeroDetecting G₂) :
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).Full ∧
      (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).Faithful ↔ IsIso (adj.unit.app G₁)) ∧
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K).IsEquivalence ↔
      IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)) := by
  have : HasCoproducts.{u} (Dqc Y₁).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y₁.1
    Y₁.2
  have : HasCoproducts.{u} (Dqc Y₂).FullSubcategory :=
    (AlgebraicGeometry.Space.hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS) Y₂.1
    Y₂.2
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hFc := transform_isCompactAb
    f₁ f₂ hY₁ hY₂ hW hf₁ hp₂.qc hp₂.qs K hKpc h2
  exact fullyFaithful_iff_and_isEquivalence_iff_generator adj hFc hG₁c hG₁ hG₂c hG₂

/-- **Lemma 10.9** (`lem:equivalences_induced`), the three parts proved here (module docstring):
the fully faithful case; (2) ⇒ (1) for equivalences; and the equivalence case.  The adjunction is
`Φ_K ⊣ Φ_{K^r}` of Proposition 9.3 (1); `Φ_K` restricts to `D^b_coh` and to `Perf` (Lemma 6.14 for
the identity of `S'`), and `Φ_{K^r}` to `D^b_coh` (Corollary 9.4).  `K` is only assumed in `D_qc`
and pseudo-coherent (GL26: `K ∈ D^b_coh`; boundedness is not used), and `f₁`, `f₂` are not
assumed flat. -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_core (hS' : IsNoetherianSpace S')
    (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] ∧
    (IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) ∧
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  let F := BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂.qc hp₂.qs Kq
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let R := BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
    (rightAdjointKernel f₁ f₂ hp₂ adjZ Kq)
  -- `Φ_K ⊣ Φ_{K^r}` (Proposition 9.3 (1))
  obtain ⟨adj⟩ : Nonempty (F ⊣ R) := (exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ Kq
    hKpc h2 hp₂ adjZ).1 F R
    (BaseChange.transformCompιIso _ _ _ _ _) (BaseChange.transformCompιIso _ _ _ _ _)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc
    Y₂
  have hFc := transform_isCompactAb f₁ f₂ hY₁ hY₂ hW hf₁ hp₂.qc hp₂.qs Kq hKpc h2
  have hDb : ∀ A, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
    (transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect f₁ f₂ hS' hf₁ hf₂
      (dminusCoh_of_isPseudoCoherent hW hKq hKpc)).1 h1
  let e : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K :=
    transformDqcIso f₁ f₂ hp₂.qc hp₂.qs Kq
  have hE := isEquivalenceOn_dqc_dbCoh_perf_tfae hY₁ hY₂ adj e hFc (fun A h ↦ hDb A.obj h)
    fun A hA ↦ dbCoh_obj_of_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ Kq hKpc h2 hp₂ adjZ R
      (Iso.refl _) A hA
  exact ⟨fullyFaithfulOn_dqc_dbCoh_perf_tfae hY₁ hY₂ adj e hFc fun A h ↦ hDb A.obj h,
    (hE.out 1 2).2, hE⟩

end Main

/-- **Lemma 10.9** (`lem:equivalences_induced`).  Let `S'` be a Noetherian algebraic space,
`f_i : Y_i ⟶ S'` proper morphisms from Noetherian algebraic spaces and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over each `Y_i`.  The following are equivalent, for
"fully faithful" (`equiv = false`) and for "an equivalence" (`equiv = true`): `Φ_K` is so on
`D_qc`; `Φ_K` restricts to such a functor on `D^b_coh`; `Φ_K` restricts to such a functor on
`Perf`.  The "in particular" clause is `tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`.  Lemma 2.5
(`isEquivalence_iff_isEquivalenceOn_compactObjectProperty`), Proposition 9.3 (1) and Corollary 9.4
(`BaseChange.exists_adjunction_rightAdjointKernel`,
`BaseChange.dbCoh_obj_of_rightAdjointKernel`) are used by name.

Source statement: "Let $f_1\colon Y_1\to S$ and $f_2\colon Y_2\to S$ be proper flat morphisms of
Noetherian algebraic spaces.  Suppose $K\in D^b_{coh}(Y_1\times_S Y_2)$ is relatively perfect over
each $Y_i$.  Then the following are equivalent: (1) $\Phi_K$ is fully faithful (resp. an
equivalence) on $D_{qc}$; (2) $\Phi_K$ restricts to a fully faithful functor (resp. an
equivalence) on $D^b_{coh}$; (3) $\Phi_K$ restricts to a fully faithful functor (resp. an
equivalence) on $\operatorname{Perf}$.  In particular, these conditions for full faithfulness or
equivalences can be tested on a single compact generator (see proof for a precise statement)."
Holds without flatness of the `f_i`; implies the printed statement. -/
@[paper GL26 "lem:equivalences_induced"]
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (pullback f₁ f₂))
    (hK : DbCoh _ K) (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool) :
    List.TFAE
      [FFOrEquivOn equiv (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FFOrEquivOn equiv (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have h := tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ (dbCoh_le_dqc K hK) hK.isPseudoCoherent h1 h2
  cases equiv
  · simp only [fFOrEquivOn_false]
    exact h.1
  · simp only [fFOrEquivOn_true]
    exact h.2.2

end FourierMukai.Equivalence
