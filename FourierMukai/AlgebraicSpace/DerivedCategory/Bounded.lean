/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.TensorPullPush
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.AlgebraicSpace.MorphismProperties
import FourierMukai.Mates.Qcqs
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Spaces.LiftDifferenceDescent

/-!
# Boundedness and quasi-coherence in the derived category

Isomorphism invariance of bounded and quasi-coherent cohomology, and their behaviour under pullback
and direct image.

## Main definitions

* `Openness.pullEquivalence`: `Le^*` is an equivalence for an isomorphism `e`, with inverse
  `L(e⁻¹)^*` (Stacks 0D6D).

## Main results

* `Perfectness.dbqc_iff`: `E ∈ D^b_qc(X)` iff `E ∈ D_qc(X)` and `E ∈ D^{≥ a} ∩ D^{≤ b}` for some `a,
  b`.
* `Perfectness.dbqc_of_iso`: `D^b_qc(X)` is closed under isomorphisms.
* `Perfectness.isGE_push`: `Rf_*` preserves lower bounds, for every `f`.
* `Perfectness.isLE_push_of_isAffineHom`: `Rf_*` preserves upper bounds on `D_qc(X)` for `f` affine
  (Stacks 08D5 (2), 073H).
* `Perfectness.dqc_push_of_isAffineHom`: `Rf_*` maps `D_qc(X)` into `D_qc(Y)` for `f` affine (Stacks
  08FA).
* `IntegralTransform.Dqc_of_iso`: `D_qc(X)` is closed under isomorphisms (as AxiomMath's instance
  for `QcohDerived`).
* `BaseChange.dqc_of_dminusCoh`: `D^-_coh(Y) ⊆ D_qc(Y)`: coherent modules are quasi-coherent.
* `BaseChange.dminusCoh_of_isPseudoCoherent`: Stacks 08IK, the converse: on a Noetherian algebraic
  space a pseudo-coherent object of `D_qc` lies in `D^-_coh`.
* `BaseChange.dqc_pull`: `Lf^*` preserves `D_qc` (Stacks 08F4), for the functor of
  `tensorPullPushData`.
* `BaseChange.dqc_push`: `Rf_*` preserves `D_qc` for `f` quasi-compact and quasi-separated (Stacks
  08FA (1)), for the functor of `tensorPullPushData`.
* `Duality.additive_push`: $\mathbf{R}f_*$ is additive.
* `RelativelyPerfect.dbqc_pull_of_isFlat`: flat pullback preserves `D^b_qc`: for `f : Y ⟶ X` flat,
  `Lf^* D^b_qc(X) ⊆ D^b_qc(Y)` (Stacks 08F4, and `Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`).
* `Perfectness.isPseudoCoherent_pull`: Lemma 3.7, first claim, pseudo-coherent reading
  (`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves pseudo-coherence, for every
  morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H4 for spaces).
* `Reflexivity.isBounded_pull_of_isFlat`: flat pullback preserves boundedness of cohomology
  (`Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`).
* `Openness.dbCoh_pull_iso`: `Le^*` preserves `D^b_coh`.
* `Openness.isZero_of_supp_eq_empty`: an object of `D(𝒪_X)` with empty support is zero (Stacks
  04K5).
* `DirectImageLocalization.supp_pull_subset`: Lemma 2.9 (3) of [Lan26m], second claim: `Lf^*` maps
  objects supported in `T` to objects supported in `|f|⁻¹(T)`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace FourierMukai.Perfectness

section

open CategoryTheory.Pretriangulated

variable {X : AlgebraicSpaces B S hS}

/-- `E ∈ D^b_qc(X)` iff `E ∈ D_qc(X)` and `E ∈ D^{≥ a} ∩ D^{≤ b}` for some `a, b`. -/
theorem dbqc_iff (E : D B S hS X) :
    Dbqc X E ↔ (∃ a b : ℤ, E.IsGE a ∧ E.IsLE b) ∧ Dqc X E := by
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩
    exact ⟨⟨a, b, (DerivedCategory.isGE_iff E a).2 ha, (DerivedCategory.isLE_iff E b).2 hb⟩, hq⟩
  · rintro ⟨⟨a, b, ha, hb⟩, hq⟩
    exact ⟨⟨⟨a, fun n hn ↦ DerivedCategory.isZero_of_isGE E a n hn⟩,
      ⟨b, fun n hn ↦ DerivedCategory.isZero_of_isLE E b n hn⟩⟩, hq⟩

/-- `D^b_qc(X)` is closed under isomorphisms. -/
theorem dbqc_of_iso {E F : D B S hS X} (e : E ≅ F) (hE : Dbqc X E) : Dbqc X F := by
  obtain ⟨⟨a, b, ha, hb⟩, hq⟩ := (dbqc_iff E).1 hE
  exact (dbqc_iff F).2 ⟨⟨a, b, DerivedCategory.TStructure.t.isGE_of_iso e a,
    DerivedCategory.TStructure.t.isLE_of_iso e b⟩, (Dqc X).prop_of_iso e hq⟩

end

section

open CategoryTheory.Pretriangulated

variable {X Y : AlgebraicSpaces B S hS}

/-- `Rf_*` preserves lower bounds, for every `f`. -/
theorem isGE_push (f : X ⟶ Y) (E : D B S hS X) (a : ℤ)
    (ha : E.IsGE a) : ((push f).obj E).IsGE a := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := AlgebraicGeometry.Space.isGE_obj_of_isRightDerivedFunctor_modulePushforward B S hS f
    (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E a ha
  rw [DerivedCategory.isGE_iff] at h ⊢
  exact fun q hq ↦ (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- `Rf_*` preserves upper bounds on `D_qc(X)` for `f` affine (Stacks 08D5 (2), 073H). -/
theorem isLE_push_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) (b : ℤ)
    (hb : E.IsLE b) : ((push f).obj E).IsLE b := by
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have h := AlgebraicGeometry.Space.isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf
    (Stacks.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((Stacks.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E (fun i ↦ hE i) b hb
  rw [DerivedCategory.isLE_iff] at h ⊢
  exact fun q hq ↦ (h q hq).of_iso ((DerivedCategory.homologyFunctor _ q).mapIso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E))

/-- `Rf_*` maps `D_qc(X)` into `D_qc(Y)` for `f` affine (Stacks 08FA). -/
theorem dqc_push_of_isAffineHom (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) :
    Dqc Y ((push f).obj E) :=
  AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f
    (isQuasiCompact_of_isAffineHom_hom f hf) (isQuasiSeparated_of_isAffineHom_hom f hf) E hE

end

end FourierMukai.Perfectness

namespace FourierMukai.IntegralTransform

open scoped CategoryTheory.Prod

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (X : AlgebraicSpaces B S hS)

/-- `D_qc(X)` is closed under isomorphisms (as AxiomMath's instance for `QcohDerived`). -/
theorem Dqc_of_iso {X : AlgebraicSpaces B S hS} {E E' : D B S hS X} (e : E ≅ E')
    (h : Dqc X E) : Dqc X E' := fun n ↦
  SheafOfModules.IsQuasicoherentOnSite.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso e)
    (h n)

end FourierMukai.IntegralTransform

namespace FourierMukai.BaseChange

section

open DerivedCategoryB

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- `D^-_coh(Y) ⊆ D_qc(Y)`: coherent modules are quasi-coherent. -/
theorem dqc_of_dminusCoh {Y : AlgebraicSpaces B S hS} {E : D B S hS Y} (hE : DminusCoh Y E) :
    Dqc Y E := fun i ↦ (hE.2 i).1

/-- **Stacks 08IK**, the converse: on a Noetherian algebraic space a pseudo-coherent object of
`D_qc` lies in `D^-_coh`. -/
theorem dminusCoh_of_isPseudoCoherent
    {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace Y)
    {E : D B S hS Y} (hEq : Dqc Y E) (hE : AlgebraicSpace.IsPseudoCoherent Y E) : DminusCoh Y E :=
  have h := (AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology B.contains_terminal Y
    hY ⟨E, hEq⟩).1 hE
  ⟨h.1, fun i ↦ ⟨(h.2 i).toIsQuasicoherentOnSite, (h.2 i).toIsCoherentOnSite⟩⟩

end

section

open CategoryTheory.Functor

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- `Lf^*` preserves `D_qc` (Stacks 08F4), for the functor of `tensorPullPushData`. -/
lemma dqc_pull {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ∀ E : (tensorPullPushData B S hS).obj Y, Dqc Y E →
      Dqc X (((tensorPullPushData B S hS).pull f).obj E) :=
  fun E hE ↦ AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f
    E hE

/-- `Rf_*` preserves `D_qc` for `f` quasi-compact and quasi-separated (Stacks 08FA (1)), for the
functor of `tensorPullPushData`. -/
lemma dqc_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) :
    ∀ E : (tensorPullPushData B S hS).obj X, Dqc X E →
      Dqc Y (((tensorPullPushData B S hS).push f).obj E) :=
  fun E hE ↦ AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS f hqc hqs E hE

end

end FourierMukai.BaseChange

namespace FourierMukai.Duality

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- $\mathbf{R}f_*$ is additive. -/
theorem additive_push {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : (push f).Additive :=
  have : (push f).IsTriangulated := Mates.delta_push f
  Functor.IsTriangulated.instAdditive _

end FourierMukai.Duality

namespace FourierMukai.RelativelyPerfect

open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Flat pullback preserves `D^b_qc`**: for `f : Y ⟶ X` flat, `Lf^* D^b_qc(X) ⊆ D^b_qc(Y)`
(Stacks 08F4, and `Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`). -/
theorem dbqc_pull_of_isFlat {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    {E : D B S hS X} (hE : Dbqc X E) : Dbqc Y ((pull f).obj E) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩ := hE
  have := modulePullback_additive f
  exact ⟨⟨⟨a, fun i hi ↦ ((modulePullback B S hS f).map_isZero (ha i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩,
    ⟨b, fun i hi ↦ ((modulePullback B S hS f).map_isZero (hb i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩⟩,
        AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f E hq⟩

end FourierMukai.RelativelyPerfect

namespace FourierMukai.Perfectness

/-- **Lemma 3.7**, first claim, pseudo-coherent reading
(`lem:pseudocoherence_affine_faithfully_flat_cover`): `Lf^*` preserves pseudo-coherence, for
every morphism `f : Y ⟶ X` of algebraic spaces (Stacks 08H4 for spaces).

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$. If $E$ is
pseudocoherent (resp.\ $\operatorname{Perf}(X)$), then $\mathbf{L}f^\ast E$ is pseudocoherent
(resp.\ $\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$). -/
@[paper GL26
  "lem:pseudocoherence_affine_faithfully_flat_cover" "(first claim, pseudo-coherence)"]
theorem isPseudoCoherent_pull
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {E : D B S hS X}
    (hE : AlgebraicSpace.IsPseudoCoherent X E) :
    AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) :=
  AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback f E hE

end FourierMukai.Perfectness

namespace FourierMukai.Reflexivity

open Opposite

/-- Flat pullback preserves boundedness of cohomology (`Hⁱ(Lf^*E) ≅ f^*Hⁱ(E)`). -/
theorem isBounded_pull_of_isFlat {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    {E : D B S hS X} (h : DerivedCategoryB.IsBounded E) :
    DerivedCategoryB.IsBounded ((pull f).obj E) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have := modulePullback_additive f
  exact ⟨⟨a, fun i hi ↦ ((modulePullback B S hS f).map_isZero (ha i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩,
    ⟨b, fun i hi ↦ ((modulePullback B S hS f).map_isZero (hb i hi)).of_iso
      (AlgebraicSpace.homologyPullIsoOfIsFlat f hf i E)⟩⟩

end FourierMukai.Reflexivity

namespace FourierMukai.Openness

section

open CategoryTheory.Functor

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- `Le^*` preserves `D^b_coh` (it is flat; Stacks 08H4). -/
theorem dbCoh_pull_iso
    {E : D B S hS Y}
    (h : DbCoh Y E) : DbCoh X ((pull e.hom).obj E) :=
  ⟨RelativelyPerfect.dbqc_pull_of_isFlat e.hom (isFlatHom_of_iso e) h.1,
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback e.hom E h.2⟩

/-- **`Le^*` is an equivalence for an isomorphism `e`**, with inverse `L(e⁻¹)^*` (Stacks 0D6D). -/
def pullEquivalence : D B S hS Y ≌ D B S hS X :=
  CategoryTheory.Equivalence.mk (pull e.hom) (pull e.inv)
    (((BaseChange.pullPseudofunctor B S hS).pullId Y).symm ≪≫
      eqToIso (congrArg (fun f ↦ pull f) e.inv_hom_id.symm) ≪≫
        BaseChange.pullComp B S hS e.inv e.hom)
    ((BaseChange.pullComp B S hS e.hom e.inv).symm ≪≫
      eqToIso (congrArg (fun f ↦ pull f) e.hom_inv_id) ≪≫
        (BaseChange.pullPseudofunctor B S hS).pullId X)

instance : (pull e.hom).IsEquivalence := (pullEquivalence e).isEquivalence_functor

instance : (pull e.inv).IsEquivalence := (pullEquivalence e).isEquivalence_inverse

end

section

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- An object of `D(𝒪_X)` with empty support is zero (Stacks 04K5). -/
theorem isZero_of_supp_eq_empty {X : AlgebraicSpaces B S hS} {E : D B S hS X}
    (h : supp X E = ∅) : IsZero E :=
  AlgebraicSpace.isZero_of_isZero_homology E fun j ↦
    ((AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero B S hS) X _).1
    (Set.iUnion_eq_empty.1 h j)

end

end FourierMukai.Openness

namespace FourierMukai.DirectImageLocalization

open CategoryTheory.MonoidalCategory CategoryTheory.Pretriangulated

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), second claim: `Lf^*` maps objects supported in `T` to
objects supported in `|f|⁻¹(T)`.  It holds for every morphism of algebraic spaces and every subset
`T`.

Source statement: The functor $\mathbf{L}f^\ast$ maps [...] objects supported in $T$ to objects
supported in $|f|^{-1}(T)$. -/
@[paper Lan26m "lem:basic-pullback" "(supports)"]
theorem supp_pull_subset {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) {T : Set (Pts X)}
    {E : D B S hS X} (hs : supp X E ⊆ T) :
    supp Y ((pull f).obj E) ⊆ ptsMap f ⁻¹' T :=
  (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).1
    (cohomologySupportedOn_smallEtaleDerivedModulePullback f E
      ((AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).2 hs))

end FourierMukai.DirectImageLocalization
