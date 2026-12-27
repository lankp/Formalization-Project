/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.AdjointKernel
public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.CategoricalPreliminaries.Basic
public import FourierMukai.Equivalence.DescentFaithfullyFlat
public import FourierMukai.BaseChange.BoundedCoherent.Triangulated
public import FourierMukai.Openness.ConeSupport
public import FourierMukai.AlgebraicSpace.Points.ClosedPoints
public import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
public import FourierMukai.RelativelyQuasiPerfect.TensorComparisonIso
public import FourierMukai.BaseChange.Properness.PerfectViaCoherent
public import FourierMukai.BaseChange.BoundedCoherent.PreservationCriterion
public import FourierMukai.RelativelyPerfect.EtaleLocality
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SmallEtaleDerivedDualExactPairing
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Proposition 10.11 (2): descent from the closed fibres

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10,
**Proposition 10.11** (`prop:descent`), case `prop:descent2_closed`.

## Main results

* `fullyFaithfulOn_of_isIso_unit_app` (categorical): a left adjoint mapping `P` into `Q` whose
  unit is invertible at the objects of `P` restricts to a fully faithful functor `P → Q`.
* `isIso_of_isIso_pull_closedPt`: for `f : Y ⟶ S'` proper, `S'` Noetherian, a morphism
  `φ : E ⟶ F` of `D^b_coh(Y)` is invertible as soon as `Lt^*φ` is, for every finite-type
  representative `x : Spec k ⟶ S'` of a closed point and `t : Y ×_{S'} Spec k ⟶ Y`.  It is applied
  to `cone(η_P)`.  Proof: the cone `C` lies in `D^b_coh(Y)` (`BaseChange.dbCoh_obj₃`), so
  `f(Supp C)` is closed (Stacks 07TZ, `|f|` closed); if it were nonempty it would contain a closed
  point `s` (`rmk:topological_fact_for_stacks`, `AlgebraicSpace.exists_isClosedPt_of_isClosed`) with
  a finite-type representative `x` (Stacks 0H1U, 06QX,
  `FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`), and
  `Lt^*C ≅ 0`.
  For `q ∈ Supp C` over `s`, a representative `y` of `q` factors as `y = t ∘ h` after a field
  extension (Stacks 03BT, 03BU, `BaseChange.exists_representative_over`), so `Ly^*C ≅ Lh^*Lt^*C ≅ 0`
  and `q ∉ Supp C` by Lemma 2.9 (`Openness.isZero_pull_fst_iff`, "⇒"), which is absurd.  So
  `Supp C = ∅` and `C ≅ 0`.
* **`descent_dbCoh_closedFibres`: Proposition 10.11 (2)** (`prop:descent2_closed`), both
  cases.  As in GL26: the unit `η_P` of `Φ_K ⊣ Φ_{K'}` (`descentAdj`) at `P ∈ D^b_coh(Y₁)`, and
  for equivalences the counit `ε_Q` at `Q ∈ D^b_coh(Y₂)`, are invertible after pulling back to
  every closed fibre (`eq_ff_descent`, the fibre transform being fully faithful, resp. an
  equivalence, on `D_qc` by Lemma 10.9 over `Spec k`), hence invertible.

## Implementation notes

The proofs use [GL26, Proposition 3.12, (3) ⇒ (1)] (`Perfectness.perf_of_tensorPointBounded`);
Lemma 9.2 (`BaseChange.isIso_relativeDualBaseChange`); Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`: `Φ_{K'}` maps `D^b_coh(Y₂)` into
`D^b_coh(Y₁)`, used for `cone(η_P)`, as in GL26); Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Lemma 2.9
(`FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport`) and the finite-type
representatives of closed points
(`FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`).

### Boundedness

`D^b_coh` statements are applied only on `Y₁`, `Y₂` (to `cone(η_P)`, `cone(ε_Q)`).  On the fibres
over `Spec k ⟶ S'` (not flat) only `D_qc` is used: the fibre kernel `L(x')^*K` is pseudo-coherent
(Stacks 08H4) and relatively perfect over both factors (`isRelPerfOver*_baseChangeKernel`, `x`
quasi-affine by Stacks 09TF), which is what Lemma 10.9 over `Spec k` needs.

## References

* [GL26] Propositions 3.12 and 10.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BT, 03BU, 06QX, 07TZ, 08H4, 09TF,
  0H1U.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Equivalence

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Full faithfulness from the unit -/

section Unit

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D}
  {R : D ⥤ C}

/-- If `F ⊣ R`, `F` maps `P` into `Q` and the unit is invertible at every object of `P`, then `F`
restricts to a fully faithful functor `P → Q`: `F.map f` corresponds to `f ≫ η_Y` under the
adjunction. -/
theorem fullyFaithfulOn_of_isIso_unit_app (adj : F ⊣ R) {P : ObjectProperty C}
    {Q : ObjectProperty D} (hPQ : ∀ X, P X → Q (F.obj X))
    (hη : ∀ X, P X → IsIso (adj.unit.app X)) : FullyFaithfulOn P Q F := by
  refine fullyFaithfulOn_of_bijective hPQ fun X Y _ hY ↦ ?_
  have := hη Y hY
  have key : (F.map : (X ⟶ Y) → _) =
      (adj.homEquiv X (F.obj Y)).symm ∘ fun f ↦ f ≫ adj.unit.app Y := by
    funext f
    exact (adj.homEquiv X (F.obj Y)).eq_symm_apply.2 (by simp [Adjunction.homEquiv_unit])
  rw [key]
  refine (adj.homEquiv X (F.obj Y)).symm.bijective.comp ⟨fun a b h ↦ ?_, fun g ↦ ?_⟩
  · exact (cancel_mono (adj.unit.app Y)).1 h
  · exact ⟨g ≫ inv (adj.unit.app Y), by simp⟩

end Unit

/-! ### Closed fibres detect isomorphisms of `D^b_coh` -/

section ClosedFibres

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- **Closed fibres detect isomorphisms of `D^b_coh`**: for `f : Y ⟶ S'` proper with `S'`
Noetherian, a morphism `φ` of `D^b_coh(Y)` is invertible if `Lt^*φ` is, for
`t : Y ×_{S'} Spec k ⟶ Y` and every finite-type representative `x : Spec k ⟶ S'` of a closed point
of `|S'|` (GL26, proof of Proposition 10.11 (2); module docstring). -/
theorem isIso_of_isIso_pull_closedPt (hS' : IsNoetherianSpace S') (hf : IsProperHom f)
    {E F : D B S hS Y} (φ : E ⟶ F) (hE : DbCoh Y E) (hF : DbCoh Y F)
    (h : ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      IsIso ((pull (pullback.fst f x.hom)).map φ)) : IsIso φ := by
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have hC : DbCoh Y C := BaseChange.dbCoh_obj₃ hT hE hF
  have hZc := Openness.isClosed_image_derivedFibreSupport f hS' hf hC
  have him : ptsMap f '' AlgebraicSpace.derivedFibreSupport Y C = ∅ := by
    by_contra hne
    obtain ⟨s, hs, hsc⟩ :=
      AlgebraicSpace.exists_isClosedPt_of_isClosed hS' hZc (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨x, hx, hxft⟩ :=
      (FourierMukai.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt B S hS) hS'
      s hsc
    have hT' := (pull (pullback.fst f x.hom)).map_distinguished _ hT
    have hz : IsZero ((pull (pullback.fst f x.hom)).obj C) :=
      (Triangle.isZero₃_iff_isIso₁ _ hT').2 (h x (by rw [hx]; exact hsc) hxft)
    exact (Openness.isZero_pull_fst_iff f hf
      hC.dqc hC.isPseudoCoherent x).1 hz (by rw [hx]; exact hs)
  have hsuppC : supp Y C = ∅ := by
    rw [FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport Y hY C hC.dqc
      (BaseChange.dminusCoh_of_isPseudoCoherent hY hC.dqc hC.isPseudoCoherent).2]
    exact Set.image_eq_empty.1 him
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (Openness.isZero_of_supp_eq_empty hsuppC)

/-- **Closed fibres detect isomorphisms of `D^b_coh`**, for morphisms of `D_qc(Y)`
(`isIso_of_isIso_pull_closedPt`). -/
theorem isIso_of_isIso_pull_closedPt_dqc (hS' : IsNoetherianSpace S') (hf : IsProperHom f)
    {E F : (Dqc Y).FullSubcategory} (φ : E ⟶ F) (hE : DbCoh Y E.obj) (hF : DbCoh Y F.obj)
    (h : ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      IsIso ((pull (pullback.fst f x.hom)).map φ.hom)) : IsIso φ := by
  have : IsIso ((Dqc Y).ι.map φ) := isIso_of_isIso_pull_closedPt f hS' hf φ.hom hE hF h
  exact isIso_of_reflects_iso _ (Dqc Y).ι

end ClosedFibres

/-! ### Proposition 10.11 (2) -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Proof

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 10.9 for the fibre at a representative** (`lem:equivalences_induced`): in Setup 2.20
with `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over each `Y_i`, and
`x : Spec k ⟶ S'` a representative, the fibre kernel `L(x')^*K` satisfies the hypotheses of
Lemma 10.9 over `Spec k`: it is pseudo-coherent (Stacks 08H4) and relatively perfect over both
factors (`isRelPerfOver*_baseChangeKernel`, `x` being quasi-affine by Stacks 09TF,
`AlgebraicSpace.Representative.isQuasiAffineHom_hom`).  Only `D_qc` and pseudo-coherence are used on
the fibre (no boundedness of `L(x')^*K`). -/
theorem tfae_fFOrEquivOn_dqc_dbCoh_perf_representative (hS' : IsNoetherianSpace S') (hf₁ :
    IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (x : Representative S') :
    List.TFAE
      [FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        FullyFaithfulOn (Perf _) (Perf _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)] ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) ∧
    List.TFAE
      [IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K),
        IsEquivalenceOn (Perf _) (Perf _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)] := by
  have hT' := isNoetherianSpace_space x
  have hxqa := AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x
  rw [IntegralTransform.fibreTransform_eq]
  exact tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) hT'
    (isNoetherianSpace_of_isProperHom _ hT' (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom _ hT' (isProperHom_snd hf₂)) (isProperHom_snd hf₁)
    (isProperHom_snd hf₂)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (cubeMap f₁
      f₂ x.hom) K hKq) (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback
        (cubeMap f₁ f₂ x.hom) K hKpc)
    (isRelPerfOverFst_baseChangeKernel
      f₁ f₂ x.hom hS' hT' hf₁ hf₂ hfl₂ hxqa h1)
    (isRelPerfOverSnd_baseChangeKernel
      f₁ f₂ x.hom hS' hT' hf₁ hfl₁ hf₂ hxqa h2)

/-- **`eq:ff_descent1`, `eq:ff_descent2` at a representative** `x : Spec k ⟶ S'` (GL26, proof of
Proposition 10.11 (2)): the restriction of the unit `η` of `Φ_K ⊣ Φ_{K'}` to the fibre is invertible
if `Φ_{L(x')^*K}` is fully faithful on `D^b_coh`, and that of the counit `ε` if it is an
equivalence, by Lemma 10.9 over `Spec k`. -/
theorem isIso_pull_map_unit_and_counit_representative (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj) (h1 : IsRelPerfOverFst f₁ f₂ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj) (hY₂ : IsNoetherianSpace Y₂)
    (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) (x : Representative S') :
    let adj := descentAdj f₁ f₂ hY₂ hW hf₁ hf₂ K hqp
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K.obj) →
      ∀ A, IsIso ((pull (pullback.fst f₁ x.hom)).map (adj.unit.app A).hom)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K.obj) →
      ∀ A, IsIso ((pull (pullback.fst f₂ x.hom)).map (adj.counit.app A).hom)) := by
  intro adj
  have hTl := tfae_fFOrEquivOn_dqc_dbCoh_perf_representative f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂
    K.property hKpc h1 h2 x
  have hdesc := isIso_pullQcP_map_unit_and_counit f₁ f₂ x.hom hS' (isNoetherianSpace_space x)
    hf₁ hfl₁ hf₂ hfl₂ (AlgebraicSpace.Representative.isQuasiAffineHom_hom hS'.2.1 x) K hKpc h2 hY₂
    hW hqp
  refine ⟨fun hff A ↦ ?_, fun heq A ↦ ?_⟩
  · have := hdesc.1 ((hTl.1.out 1 2).2 hff) A
    exact Functor.map_isIso (Dqc _).ι ((pullQcP (pullback.fst f₁ x.hom)).map (adj.unit.app A))
  · have := hdesc.2 (hTl.2.1 heq) A
    exact Functor.map_isIso (Dqc _).ι ((pullQcP (pullback.fst f₂ x.hom)).map (adj.counit.app A))

/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`), for fixed data: if
the fibre transforms at the finite-type representatives of closed points are fully faithful
(resp. equivalences) on `D^b_coh`, so is `Φ_K` (module docstring). -/
theorem descent_dbCoh_closedFibres_core (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    ((∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) ∧
    ((∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc
    Y₂
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hqp := (isQuasiPerfect_snd_and_dbCoh_of_isRelPerfOverSnd f₁ f₂ hY₂ hf₁ hKq hKpc h2).1
  -- `Φ_K ⊣ Φ_{K'}` over `S'`; `Φ_K` and `Φ_{K'}` preserve `D^b_coh` (Proposition 6.8, Cor. 9.4)
  let adj := descentAdj f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
  let e := transformDqcIso f₁ f₂
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  have hDb (A : (Dqc Y₁).FullSubcategory) (hA : DbCoh Y₁ A.obj) :=
    (DbCoh Y₂).prop_of_iso (e.symm.app A)
      (transformOver_preserves_dbCoh_of_isRelativelyPerfect f₁ f₂ hS' hf₁ hf₂ hKq hKpc h1 A.obj hA)
  have hR := FourierMukai.BaseChange.dbCoh_obj_of_adjunction_transformOver f₁ f₂ hS' hf₁ hf₂ K
    hKq hKpc h2 _ e _ adj
  have hfib := isIso_pull_map_unit_and_counit_representative f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ Kq hKpc
    h1 h2 hY₂ hW hqp
  rw [fullyFaithfulOn_iff_of_iso e BaseChange.dbCoh_le_dqc,
    isEquivalenceOn_iff_of_iso e BaseChange.dbCoh_le_dqc BaseChange.dbCoh_le_dqc]
  -- `η_P` is invertible for `P ∈ D^b_coh(Y₁)`, `ε_Q` for `Q ∈ D^b_coh(Y₂)`
  have hff := fun (H : ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) ↦
    fullyFaithfulOn_of_isIso_unit_app adj (P := fun A ↦ DbCoh Y₁ A.obj)
    (Q := fun A ↦ DbCoh Y₂ A.obj) hDb fun A hA ↦
      isIso_of_isIso_pull_closedPt_dqc f₁ hS' hf₁ (adj.unit.app A) hA (hR _ (hDb A hA))
        fun x hx hxft ↦ (hfib x).1 (H x hx hxft) A
  refine ⟨hff, fun H ↦ isEquivalenceOn_of_fullyFaithfulOn
    (hff fun x hx hxft ↦ (H x hx hxft).fullyFaithfulOn) fun B hB ↦ ⟨_, hR B hB, ⟨?_⟩⟩⟩
  have : IsIso (adj.counit.app B) :=
    isIso_of_isIso_pull_closedPt_dqc f₂ hS' hf₂ (adj.counit.app B) (hDb _ (hR B hB)) hB
      fun x hx hxft ↦ (hfib x).2 (H x hx hxft) B
  exact (asIso (adj.counit.app B)).symm

/-- **Proposition 10.11 (2)** (`prop:descent`, case `prop:descent2_closed`).  In Setup 2.20 with
`S'` Noetherian and `f_i` proper flat, let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and
relatively perfect over each `Y_i`.  If `Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an
equivalence (`equiv = true`), on `D^b_coh` for every finite-type representative `t : Spec k ⟶ S'` of
a closed point of `|S'|`, then so is `Φ_K`.  (The base `T = Spec k` is Noetherian, as Setup 2.20
requires.) From theorems of AxiomMath, Proposition 3.12 (3) ⇒ (1), Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Lemma 9.2
(`BaseChange.isIso_relativeDualBaseChange`) and Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`), used by name.

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  If
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp. an equivalence) on $D^b_{coh}$
where $t$ is one of the following: (1) $t$ is quasi-affine and faithfully flat; (2) for every
finite type representative $t\colon \operatorname{Spec}(k)\to S$ of a closed point $p\in S$;
then so is $\Phi_{K}$."  This is case (2); case (1) is
`descent_dbCoh_quasiAffine_faithfullyFlat`. -/
@[paper GL26 "prop:descent" "(2)"]
theorem descent_dbCoh_closedFibres (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (h : ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
      FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := by
  have hc := descent_dbCoh_closedFibres_core f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hKq hKpc h1 h2
  cases equiv
  · simp only [fFOrEquivOn_false] at h ⊢
    exact hc.1 h
  · simp only [fFOrEquivOn_true] at h ⊢
    exact hc.2 h

end Proof

end FourierMukai.Equivalence
