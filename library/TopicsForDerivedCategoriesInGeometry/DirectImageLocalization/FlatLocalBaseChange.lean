/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Preliminaries.CommutativeAlgebra.LocalCohomology.CodimensionOneObstruction.CompletedLocalPuncturedSpectrum
import SchemeTheory.Descent.EtaleLocal.Properties
import SchemeTheory.PropertiesOfSchemes.Noetherian
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatPullbackEquivalence

/-!
# Base change along a flat homomorphism of local rings

Let `(R, 𝔪) → (R', 𝔪')` be a flat homomorphism of Noetherian local rings with `𝔪R' = 𝔪'`, for
example the completion of `R`, and `f : Y ⟶ Spec R` a proper morphism of algebraic spaces, with
projections `p : Y ×_R Spec R' ⟶ Spec R'` and `q : Y ×_R Spec R' ⟶ Y`.  The points over the closed
point of `Spec R'` are those whose image in `Y` lies over the closed point of `Spec R`.  The functor
`Lq^*` maps objects and morphisms killed by `Rf_*` to such killed by `Rp_*`, and the converse holds
for objects.

The schemes `Spec R` and `Spec R'` are given as objects `T` and `T'` of the site over the base, with
isomorphisms `T ≅ Spec R` and `T' ≅ Spec R'`.  That the results apply to the completion of `R` is
`AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq`.

## Main results

* `DCAG.DirectImageLocalization.isProperHom_snd_and_preimage_eq`,
  `DCAG.DirectImageLocalization.IsStructureUnitIso.pullback_snd_of_flat`: the
  projection `p`.
* `DCAG.DirectImageLocalization.dbCohSupported_le_inverseImage_pull_fst`,
  `DCAG.DirectImageLocalization.exists_push_comp_pull_iso`,
  `DCAG.DirectImageLocalization.isZero_push_pull_and_map_eq_zero`: the functor `Lq^*`.
* `DCAG.DirectImageLocalization.supp_subset_and_isZero_push_of_pull`: the descent.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 5.2.
* [GL26, Lemma 2.14].
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00HR and 05GI.

## Tags

flat base change, local ring, completion, derived direct image, support
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicGeometry.CodimensionOneObstruction
open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Supports descend along flat surjective morphisms**: let `g : Y' ⟶ Y` be flat and surjective,
`W ⊆ |Y|` closed and `C ∈ D_qc(Y)`.  If `Lg^*C` is supported in `|g|⁻¹(W)`, then `C` is supported in
`W`: the restriction of `g` to the complements is flat and surjective. -/
theorem supp_subset_of_supp_pull_subset {Y Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (hg : IsFlatHom g) (hs : IsSurjective B S hS g.hom) {W : Set (Pts Y)} (hW : IsClosed W)
    {C : D B S hS Y} (hC : Dqc Y C) (h : supp Y' ((pull g).obj C) ⊆ ptsMap g ⁻¹' W) :
    supp Y C ⊆ W := by
  let G := (openSubspacesOrderIso B S hS Y.1 Y.2).symm ⟨Wᶜ, hW.isOpen_compl⟩
  let U : AlgebraicSpaces B S hS := ⟨G.1.toFunctor, G.2.1⟩
  let j : U ⟶ Y := ObjectProperty.homMk G.1.ι
  have hj : IsOpenImmersion B S hS j.hom := G.2.2
  have hr : Set.range (ptsMap j) = Wᶜ := range_openSubspacesOrderIso_symm B S hS Y.1 Y.2 _ hW
  have sq := IsPullback.of_hasPullback g j
  have hj' : IsOpenImmersion B S hS (pullback.fst g j).hom :=
    isOpenImmersion_of_isPullback B S hS sq.flip hj
  have h₁ : IsZero ((pull (pullback.fst g j)).obj ((pull g).obj C)) :=
    (cohomologySupportedOn_iff_isZero_pull _ hj' (range_pointsMap_fst_eq_compl_preimage g j hr)
      _).1 ((cohomologySupportedOn_iff_supp_subset _ _ _).2 h)
  have h₂ : IsZero ((pull (pullback.snd g j)).obj ((pull j).obj C)) :=
    h₁.of_iso ((smallEtaleDerivedModulePullbackSquareIso B S hS j g _ _ sq.w.symm).app C ≪≫
      (smallEtaleDerivedModulePullbackCompIso B S hS (pullback.fst g j) g).symm.app C)
  have h₃ := isZero_of_isZero_pull_of_isFlat_of_isSurjective (pullback.snd g j)
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq hg)
    (isSurjective_of_isPullback B S hS sq hs) _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j C hC) h₂
  exact (cohomologySupportedOn_iff_supp_subset _ _ _).1
    ((cohomologySupportedOn_iff_isZero_pull j hj hr C).2 h₃)

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {T T' : BigFppfOver B S hS}
  {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')} {c : T' ⟶ T}

/-! ### The morphism of spectra -/

section Spec

/-- The morphism of schemes, in terms of the spectra. -/
private theorem toScheme_map_eq (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
    e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    (BigFppfOver.toScheme B S hS).map c =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ e.inv := by
  rw [← Category.assoc, ← hc, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The morphism `Spec R' ⟶ Spec R` of algebraic spaces is flat if `R'` is flat over `R`. -/
theorem isFlatHom_representedSpaceMap [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    IsFlatHom (representedSpaceMap B S hS c) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 ‹_›)
  refine (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
    AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget c).2 ?_
  rw [toScheme_map_eq hc]
  infer_instance

/-- A homomorphism `R → R'` of local rings with `𝔪R' = 𝔪'` is local. -/
theorem isLocalHom_algebraMap_of_map_maximalIdeal_eq [IsLocalRing R] [IsLocalRing R']
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    IsLocalHom (algebraMap R R') :=
  ((local_hom_TFAE (algebraMap R R')).out 3 1).1 hR.le

/-- The morphism `Spec R' ⟶ Spec R` of algebraic spaces is surjective if `R → R'` is a flat
homomorphism of local rings with `𝔪R' = 𝔪'`, as it is then faithfully flat ([Stacks, Tag 00HR]). -/
theorem isSurjective_representedSpaceMap [IsLocalRing R] [IsLocalRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') :
    IsSurjective B S hS (representedSpaceMap B S hS c).hom := by
  have := isLocalHom_algebraMap_of_map_maximalIdeal_eq hR
  have : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  refine isSurjective_yoneda_map B S hS c ?_
  rw [toScheme_map_eq hc]
  infer_instance

/-- If `𝔪R' = 𝔪'`, then the closed point of `Spec R'` is the only point over the closed point of
`Spec R`. -/
theorem ptsMap_representedSpaceMap_eq_iff [IsLocalRing R] [IsLocalRing R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    {x : Pts (yonedaSpace B S hS T)} (hx : IsClosedPt x)
    {x' : Pts (yonedaSpace B S hS T')} (hx' : IsClosedPt x')
    (s : Pts (yonedaSpace B S hS T')) :
    ptsMap (representedSpaceMap B S hS c) s = x ↔ s = x' := by
  have h : e.hom (pointsToScheme B S hS T (ptsMap (representedSpaceMap B S hS c) s)) =
      PrimeSpectrum.comap (algebraMap R R') (e'.hom (pointsToScheme B S hS T' s)) :=
    (congrArg e.hom (pointsToScheme_pointsMap B S hS c s)).trans congr($hc _)
  rw [← (injective_pointsToScheme B S hS T).eq_iff, ← e.schemeIsoToHomeo.injective.eq_iff,
    ← (injective_pointsToScheme B S hS T').eq_iff, ← e'.schemeIsoToHomeo.injective.eq_iff]
  refine Eq.congr h (pointsToScheme_eq_closedPoint_of_isClosedPt e hx) |>.trans
    ((comap_eq_closedPoint_iff_of_maximalIdeal_eq_map _ hR.symm _).trans ?_)
  exact (Eq.congr rfl (pointsToScheme_eq_closedPoint_of_isClosedPt e' hx')).symm

end Spec

variable {Y : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T}
  {x : Pts (yonedaSpace B S hS T)} {x' : Pts (yonedaSpace B S hS T')}

/-! ### The projections -/

/-- **Lemma 5.2** (`lem:completion-flat-local`), (1), the first assertion: let `R → R'` be a
homomorphism of local rings with `R'` Noetherian and `𝔪R' = 𝔪'`, and `f : Y ⟶ Spec R` a proper
morphism.  Then `p : Y ×_R Spec R' ⟶ Spec R'` is a proper morphism of Noetherian algebraic spaces,
and the points over the closed point `x'` of `Spec R'` are the inverse image under
`q : Y ×_R Spec R' ⟶ Y` of the points over the closed point `x` of `Spec R`.

Source statement: "Let $(A,\mathfrak{m}) \to (A^\prime,\mathfrak{m}^\prime)$ be a flat homomorphism
of Noetherian local rings. Suppose that $\mathfrak{m}A^\prime = \mathfrak{m}^\prime$. Denote by
$c\colon \operatorname{Spec}(A^\prime) \to \operatorname{Spec}(A)$ the corresponding morphism.
Consider a proper morphism $f\colon Y \to \operatorname{Spec}(A)$ of Noetherian algebraic spaces.
Set $p\colon Y \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A^\prime) \to
\operatorname{Spec}(A^\prime)$ and $q\colon Y \times_{\operatorname{Spec}(A)}
\operatorname{Spec}(A^\prime) \to Y$ to be the projections. Define respectively $W \subseteq |Y|$
and $W^\prime \subseteq |Y \times_{\operatorname{Spec}(A)} \operatorname{Spec}(A^\prime)|$ to be
the sets of points lying over the closed points of $\operatorname{Spec}(A)$ and of
$\operatorname{Spec}(A^\prime)$. Then the following hold: (1) The morphism $p$ is a proper morphism
of Noetherian algebraic spaces and $W^\prime = |q|^{-1}(W)$."

Flatness is not needed here.  The spaces `Spec R`, `Spec R'` and `Y` are Noetherian by the
hypotheses. -/
@[paper Lan26m "lem:completion-flat-local-proper"]
theorem isProperHom_snd_and_preimage_eq [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'} =
        ptsMap (pullback.fst f (representedSpaceMap B S hS c)) ⁻¹' (ptsMap f ⁻¹' {x}) := by
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T') := .of_iso e'
  obtain ⟨h₁, h₂⟩ := isProperHom_snd_and_isNoetherianSpace (g := representedSpaceMap B S hS c) hf
    (isNoetherian_yoneda_of_isNoetherian T')
  refine ⟨h₁, h₂, Set.ext fun w ↦ ?_⟩
  have h : ptsMap f (ptsMap (pullback.fst f (representedSpaceMap B S hS c)) w) =
      ptsMap (representedSpaceMap B S hS c)
        (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) w) :=
    (congrFun (pointsMap_comp B S hS _ _ f.hom) w).symm.trans
      ((congrArg (fun k ↦ ptsMap k w) pullback.condition).trans
        (congrFun (pointsMap_comp B S hS _ _ (representedSpaceMap B S hS c).hom) w))
  exact ((Eq.congr h rfl).trans (ptsMap_representedSpaceMap_eq_iff hc hR hx hx' _)).symm

/-- **Lemma 5.2** (`lem:completion-flat-local`), (1), the second assertion: if `R'` is flat over `R`
and the proper morphism `f : Y ⟶ Spec R` satisfies `𝒪 ≅ Rf_*𝒪_Y`, then
`p : Y ×_R Spec R' ⟶ Spec R'` satisfies the same condition.

Source statement: "If $f$ satisfies $\mathcal{O}_{\operatorname{Spec}(A)} \cong
\mathbf{R}f_\ast\mathcal{O}_Y$, then $p$ satisfies the same condition."

The homomorphism need not be local. -/
@[paper Lan26m "lem:completion-flat-local-proper" "(unit)"]
theorem IsStructureUnitIso.pullback_snd_of_flat [Module.Flat R R'] (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) :=
  h.pullback_snd hf (isFlatHom_representedSpaceMap hc)

/-! ### The inverse image -/

/-- The projection `q : Y ×_R Spec R' ⟶ Y` is flat if `R'` is flat over `R`. -/
theorem isFlatHom_fst_representedSpaceMap [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) :
    IsFlatHom (pullback.fst f (representedSpaceMap B S hS c)) :=
  (isFlat_isStableUnderBaseChange B S hS).of_isPullback (IsPullback.of_hasPullback f _).flip
    (isFlatHom_representedSpaceMap hc)

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the first assertion: for a flat homomorphism
`R → R'` of Noetherian local rings with `𝔪R' = 𝔪'` and a proper morphism `f : Y ⟶ Spec R`, the
functor `Lq^*` maps `D^b_{coh,W}(Y)` into `D^b_{coh,W'}(Y ×_R Spec R')`.

Source statement: "The functor $\mathbf{L}q^\ast$ maps $D^b_{\operatorname{coh},W}(Y)$ into
$D^b_{\operatorname{coh},W^\prime}(Y \times_{\operatorname{Spec}(A)}
\operatorname{Spec}(A^\prime))$." -/
@[paper Lan26m "lem:completion-flat-local-pullback" "(supports)"]
theorem dbCohSupported_le_inverseImage_pull_fst [IsLocalRing R] [IsLocalRing R']
    [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    DbCohSupported Y (ptsMap f ⁻¹' {x}) ≤
      (DbCohSupported (pullback f (representedSpaceMap B S hS c))
        (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})).inverseImage
          (pull (pullback.fst f (representedSpaceMap B S hS c))) := by
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := .of_iso e
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f (isNoetherian_yoneda_of_isNoetherian T)
    hf
  obtain ⟨-, hY', hW⟩ := isProperHom_snd_and_preimage_eq hc hR hf hx hx'
  rw [hW]
  exact dbCohSupported_le_inverseImage_pull_of_isFlatHom hY hY'
    (isFlatHom_fst_representedSpaceMap hc) _

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the second assertion: for a flat homomorphism
`R → R'` and a proper morphism `f : Y ⟶ Spec R`, the base change morphisms of Lemma 2.11 form an
isomorphism `Lc^*Rf_*E ≅ Rp_*Lq^*E`, natural in `E ∈ D_qc(Y)`.

Source statement: "Moreover, there exists an isomorphism $\mathbf{L}c^\ast\mathbf{R}f_\ast E \cong
\mathbf{R}p_\ast\mathbf{L}q^\ast E$, natural in $E \in D_{\operatorname{qc}}(Y)$." -/
@[paper Lan26m "lem:completion-flat-local-pullback"]
theorem exists_push_comp_pull_iso [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    ∃ φ : (Dqc Y).ι ⋙ push f ⋙ pull (representedSpaceMap B S hS c) ≅
        (Dqc Y).ι ⋙ pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
          push (pullback.snd f (representedSpaceMap B S hS c)),
      ∀ E, φ.hom.app E = smallEtaleDerivedModuleBaseChangeMap B S hS f
        (representedSpaceMap B S hS c) _ _ pullback.condition E.obj := by
  have (E : (Dqc Y).FullSubcategory) := isIso_baseChangeMap f (representedSpaceMap B S hS c)
    (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
    (.inr (isFlatHom_representedSpaceMap hc)) E.property
  exact ⟨NatIso.ofComponents (fun E ↦ asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f
      (representedSpaceMap B S hS c) _ _ pullback.condition E.obj))
    fun a ↦ baseChangeMap_naturality f (representedSpaceMap B S hS c) a.hom, fun _ ↦ rfl⟩

/-- **Lemma 5.2** (`lem:completion-flat-local`), (2), the last assertion: for a flat homomorphism
`R → R'` and a proper morphism `f : Y ⟶ Spec R`, the functor `Lq^*` maps objects and morphisms of
`D_qc(Y)` killed by `Rf_*` to objects and morphisms killed by `Rp_*`.

Source statement: "In particular, $\mathbf{L}q^\ast$ maps objects and morphisms of
$D_{\operatorname{qc}}(Y)$ killed by $\mathbf{R}f_\ast$ to objects and morphisms killed by
$\mathbf{R}p_\ast$." -/
@[paper Lan26m "lem:completion-flat-local-pullback" "(kernel)"]
theorem isZero_push_pull_and_map_eq_zero [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    (∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) →
      IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj E))) ∧
    ∀ (E F : D B S hS Y) (α : E ⟶ F), Dqc Y E → Dqc Y F → (push f).map α = 0 →
      (push (pullback.snd f (representedSpaceMap B S hS c))).map
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).map α) = 0 := by
  have := (pullPushAdj (representedSpaceMap B S hS c)).isLeftAdjoint
  have : (pull (representedSpaceMap B S hS c)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  obtain ⟨φ, -⟩ := exists_push_comp_pull_iso hc hf
  refine ⟨fun E hE h ↦ ((pull (representedSpaceMap B S hS c)).map_isZero h).of_iso
    (φ.app ⟨E, hE⟩).symm, fun E F α hE hF h ↦ ?_⟩
  let α' : (⟨E, hE⟩ : (Dqc Y).FullSubcategory) ⟶ ⟨F, hF⟩ := ObjectProperty.homMk α
  have h₀ : ((Dqc Y).ι ⋙ push f ⋙ pull (representedSpaceMap B S hS c)).map α' = 0 :=
    (congrArg (pull (representedSpaceMap B S hS c)).map h).trans (Functor.map_zero _ _ _)
  have h₁ := φ.hom.naturality α'
  rw [h₀, zero_comp] at h₁
  exact (cancel_epi (φ.hom.app ⟨E, hE⟩)).1 (h₁.symm.trans comp_zero.symm)

/-! ### Descent -/

/-- **Lemma 5.2** (`lem:completion-flat-local`), (3): let `R → R'` be a flat homomorphism of
Noetherian local rings with `𝔪R' = 𝔪'`, `f : Y ⟶ Spec R` a proper morphism and `C ∈ D^b_coh(Y)`.  If
`Lq^*C` is supported in `W'` and `Rp_*Lq^*C = 0`, then `C` is supported in `W` and `Rf_*C = 0`.  The
functors `Lc^*` and `L(q')^*`, for the restriction `q'` of `q` to the complements, kill no nonzero
object of `D_qc` ([GL26, Lemma 2.14]).

Source statement: "Pick $C \in D^b_{\operatorname{coh}}(Y)$. Suppose that $\mathbf{L}q^\ast C$ is
supported in $W^\prime$ and that $\mathbf{R}p_\ast\mathbf{L}q^\ast C = 0$. Then $C$ is supported in
$W$ and $\mathbf{R}f_\ast C = 0$."

It holds for every `C ∈ D_qc(Y)`. -/
@[paper Lan26m "lem:completion-flat-local-descent"]
theorem supp_subset_and_isZero_push_of_pull [IsLocalRing R] [IsLocalRing R']
    [IsNoetherianRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') {C : D B S hS Y} (hC : Dqc Y C)
    (hs : supp _ ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C) ⊆
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})
    (h : IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
      ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C))) :
    supp Y C ⊆ ptsMap f ⁻¹' {x} ∧ IsZero ((push f).obj C) := by
  have hcs := isSurjective_representedSpaceMap hc hR
  constructor
  · rw [(isProperHom_snd_and_preimage_eq hc hR hf hx hx').2.2] at hs
    exact supp_subset_of_supp_pull_subset _ (isFlatHom_fst_representedSpaceMap hc)
      (isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f _).flip hcs)
      (IsClosed.preimage (continuous_pointsMap B S hS f.hom) hx) hC hs
  · obtain ⟨φ, -⟩ := exists_push_comp_pull_iso (c := c) hc hf
    exact isZero_of_isZero_pull_of_isFlat_of_isSurjective (representedSpaceMap B S hS c)
      (isFlatHom_representedSpaceMap hc) hcs _
      (qcohDerived_derivedModulePushforward_obj B S hS f (isQuasiCompact_of_isProper hf)
        (isQuasiSeparated_of_isProper hf) C hC) (h.of_iso (φ.app ⟨C, hC⟩))

end DCAG.DirectImageLocalization
