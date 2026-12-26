/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Noetherian
import FourierMukai.BaseChange.BoundedCoherent.Reflecting
import FourierMukai.ForMathlib.AlgebraicGeometry.Noetherian
import FourierMukai.Perfectness.ClosedPoints
import FourierMukai.Perfectness.Locality.FlatDescent
import StacksFrontier.AlgebraicGeometry.Spaces.PointsBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints

/-!
# Perfectness on the closed fibre

Let `R` be a Noetherian local ring with residue field `k` and `Y` an algebraic space proper over
`Spec R`.  An object of `D^b_coh(Y)` is perfect if and only if its derived restriction to the closed
fibre `Y ×_R Spec k` is perfect.  More generally, for a morphism `f : Y ⟶ S'` closed on points, it
is enough to restrict along a morphism to `S'` whose image contains the closed points of `S'`.

## Main results

* `FourierMukai.Perfectness.perf_iff_perf_pull_of_isClosedMap`: the general statement.
* `FourierMukai.Perfectness.perf_iff_perf_pull_closedFibre`: the case of a local ring.
* `FourierMukai.Perfectness.perf_pull_fst_of_commonPoint`: perfectness over the spectrum of a local
  ring depends on the closed point only.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 4.9.
* [GL26, Lemma 3.7, Proposition 3.12].
* [Stacks] The Stacks Project, Tags 03H4 and 08H6.

## Tags

perfect complex, closed fibre, local ring, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Perfectness on a base change that contains the closed fibres.**  Let `f : Y ⟶ S'` be a
morphism of algebraic spaces which is closed on points, with `Y` quasi-compact and quasi-separated,
and let `i' : Y' ⟶ Y` be the base change of a morphism `i : T ⟶ S'` whose image contains every
closed point of `S'`.  An object `E` of `D^b_coh(Y)` is perfect if and only if `L(i')^*E` is. -/
theorem perf_iff_perf_pull_of_isClosedMap (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' T Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ S'} {i : T ⟶ S'} {i' : Y' ⟶ Y} {f' : Y' ⟶ T}
    (sq : IsPullback i' f' f i)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hf : IsClosedMap (ptsMap f)) (hi : ∀ s : Pts S', IsClosedPt s → s ∈ Set.range (ptsMap i))
    {E : D B S hS Y} (hE : DbCoh Y E) : Perf Y E ↔ Perf Y' ((pull i').obj E) := by
  refine ⟨FourierMukai.Perfectness.perf_pull i', fun h ↦
    FourierMukai.Perfectness.perf_of_fibreBoundedSomeClosed hZ hYqc hYqs hE.1 hE.2
      fun q hq ↦ ?_⟩
  -- the closed point `q` of `Y` lies over a closed point of `S'`, so it lifts to `Y'`
  obtain ⟨t, ht⟩ := hi (ptsMap f q) (by simpa [IsClosedPt] using hf _ hq)
  obtain ⟨q', hq', -⟩ := exists_points_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq) q t ht.symm
  obtain ⟨z, rfl⟩ := Quot.exists_rep q'
  -- a representative of the lift, followed by `i'`, represents `q`
  let x : Representative Y := z.map B S hS Y'.1 i'.hom
  have hx : x.hom = Representative.hom z ≫ i' := FieldValuedPoint.toSpace_map (Y := Y) i' z
  refine ⟨x, hq', dbqc_of_iso (eqToIso (congrArg (fun g ↦ (pull g).obj E) hx) ≪≫
    (BaseChange.pullComp B S hS (Representative.hom z) i').app E).symm ?_⟩
  exact dbqc_of_perf (BaseChange.isNoetherianSpace_space hZ z).1
    (FourierMukai.Perfectness.perf_pull _ h)

/-- Let `T` be the spectrum of a local ring `R` and `i : T₀ ⟶ T` the inclusion of the spectrum of
the residue field.  Every closed point of the algebraic space `T` lies in the image of `i`. -/
theorem mem_range_ptsMap_of_isClosedPt {R : Type u} [CommRing R] [IsLocalRing R]
    {T T₀ : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e₀ : (BigFppfOver.toScheme B S hS).obj T₀ ≅ Spec (.of (IsLocalRing.ResidueField R)))
    (i : T₀ ⟶ T) (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (s : Pts (Space.yonedaSpace B S hS T)) (hs : IsClosedPt s) :
    s ∈ Set.range (ptsMap (representedSpaceMap B S hS i)) := by
  -- the image of `s` in `Spec R` is the closed point
  have hs' : IsClosed {pointsToScheme B S hS T s} := by
    simpa using isClosed_image_pointsToScheme B S hS T hs
  have hs'' : IsClosed {e.hom (pointsToScheme B S hS T s)} := by
    have h := e.schemeIsoToHomeo.isClosedMap _ hs'
    rwa [Set.image_singleton] at h
  have hc : IsLocalRing.closedPoint R = e.hom (pointsToScheme B S hS T s) :=
    (IsLocalRing.specializes_closedPoint (e.hom (pointsToScheme B S hS T s))).mem_closed hs'' rfl
  -- so is the image of the point of `Spec k`
  let t₀ := e₀.inv (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))
  obtain ⟨t, ht⟩ := surjective_pointsToScheme B S hS T₀ t₀
  refine ⟨t, injective_pointsToScheme B S hS T ?_⟩
  refine (pointsToScheme_pointsMap B S hS i t).trans (e.schemeIsoToHomeo.injective ?_)
  have h₁ : e.hom ((BigFppfOver.toScheme B S hS).map i t₀) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) (e₀.hom t₀) := congr($hi t₀)
  have h₂ : e₀.hom t₀ = IsLocalRing.closedPoint (IsLocalRing.ResidueField R) :=
    e₀.schemeIsoToHomeo.apply_symm_apply _
  rw [ht]
  refine h₁.trans ((congrArg _ h₂).trans (Eq.trans ?_ hc))
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)

/-- **Lemma 4.9** (`lem:perfect_over_local_ring_iff_perfect_over_closed_fiber`): let `R` be a
Noetherian local ring with residue field `k`, `f : Y ⟶ Spec R` a proper morphism from an algebraic
space, and `i' : Y ×_R Spec k ⟶ Y` the inclusion of the closed fibre.  An object `E` of `D^b_coh(Y)`
is perfect if and only if `L(i')^*E` is perfect.  Here `T` and `T₀` are the schemes `Spec R` and
`Spec k` over the base `S`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring. Suppose $f\colon Y \to
\operatorname{Spec}(R)$ is a proper morphism of algebraic spaces. Denote by $i\colon
\operatorname{Spec}(k)\to \operatorname{Spec}(R)$ the canonical closed immersion. Form the fibered
square [...]. Then $E\in D^b_{\operatorname{coh}}(Y)$ is perfect if, and only if,
$\mathbf{L}(i^\prime)^\ast E\in \operatorname{Perf}(Y\times_{\operatorname{Spec}(R)}
\operatorname{Spec}(k))$." -/
@[paper Lan26g "lem:perfect_over_local_ring_iff_perfect_over_closed_fiber"]
theorem perf_iff_perf_pull_closedFibre (hZ : B.Contains (⊤_ Scheme.{u})) {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {T T₀ : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e₀ : (BigFppfOver.toScheme B S hS).obj T₀ ≅ Spec (.of (IsLocalRing.ResidueField R)))
    (i : T₀ ⟶ T) (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ Space.yonedaSpace B S hS T} {i' : Y' ⟶ Y}
    {f' : Y' ⟶ Space.yonedaSpace B S hS T₀} (sq : IsPullback i' f' f (representedSpaceMap B S hS i))
    (hf : IsProperHom f) {E : D B S hS Y} (hE : DbCoh Y E) :
    Perf Y E ↔ Perf Y' ((pull i').obj E) :=
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := IsNoetherian.of_iso e
  have hY := BaseChange.isNoetherianSpace_of_isProperHom hZ f
    (FourierMukai.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian T) hf
  perf_iff_perf_pull_of_isClosedMap hZ sq hY.1 hY.2.1
    (BaseChange.isClosedMap_ptsMap_of_isProperHom f hf)
    (mem_range_ptsMap_of_isClosedPt e e₀ i hi) hE

/-! ### Perfectness on the fibres over local schemes with a common point -/

section CommonPoint

variable {S' Y T₁ T₂ : AlgebraicSpaces B S hS} (f : Y ⟶ S')

/-- If `L(p₁)^*C` is perfect, where `p₁ : Y ×_{S'} T₁ ⟶ Y`, then so is the derived restriction of
`C` to `Y ×_{S'} T₂` for every `S'`-morphism `T₂ ⟶ T₁`. -/
theorem perf_pull_fst_comp {a : T₁ ⟶ S'} (g : T₂ ⟶ T₁) {C : D B S hS Y}
    (h : Perf _ ((pull (pullback.fst f a)).obj C)) :
    Perf _ ((pull (pullback.fst f (g ≫ a))).obj C) := by
  let v : pullback f (g ≫ a) ⟶ pullback f a :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by simpa using pullback.condition)
  have hv : pullback.fst f (g ≫ a) = v ≫ pullback.fst f a := (pullback.lift_fst _ _ _).symm
  rw [hv]
  exact RingedSite.IsPerfect.of_iso _ (FourierMukai.Perfectness.perf_pull v h)
    ((BaseChange.pullComp B S hS v (pullback.fst f a)).app C).symm

/-- The converse of `perf_pull_fst_comp` for a flat surjective morphism `g : T₂ ⟶ T₁` of Noetherian
algebraic spaces and a proper morphism `f` ([GL26, Lemma 3.7]). -/
theorem perf_pull_fst_of_comp (hZ : B.Contains (⊤_ Scheme.{u})) (hf : IsProperHom f) {a : T₁ ⟶ S'}
    (g : T₂ ⟶ T₁) (hT₁ : IsNoetherianSpace hZ T₁) (hT₂ : IsNoetherianSpace hZ T₂)
    (hg : IsFlatHom g) (hg' : IsSurjective B S hS g.hom) {C : D B S hS Y} (hC : Dqc Y C)
    (h : Perf _ ((pull (pullback.fst f (g ≫ a))).obj C)) :
    Perf _ ((pull (pullback.fst f a)).obj C) := by
  let v : pullback f (g ≫ a) ⟶ pullback f a :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by simpa using pullback.condition)
  have hv : v ≫ pullback.fst f a = pullback.fst f (g ≫ a) := pullback.lift_fst _ _ _
  have sq : IsPullback v (pullback.snd f (g ≫ a)) (pullback.snd f a) g :=
    IsPullback.of_right (by simpa only [hv] using (IsPullback.of_hasPullback f (g ≫ a)))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f a)
  have hv' := (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hg
  refine FourierMukai.Perfectness.perf_of_perf_pull_of_flat_surjective hZ
    (BaseChange.isNoetherianSpace_of_isProperHom hZ _ hT₁ (BaseChange.isProperHom_snd hf))
    (BaseChange.isNoetherianSpace_of_isProperHom hZ _ hT₂ (BaseChange.isProperHom_snd hf)) v hv'
    (isSurjective_of_isPullback B S hS sq.flip hg') _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ hC) ?_
  rw [← hv] at h
  exact RingedSite.IsPerfect.of_iso _ h ((BaseChange.pullComp B S hS v (pullback.fst f a)).app C)

/-- **Perfectness at a point of the base does not depend on the local scheme.**  Let `f : Y ⟶ S'` be
proper, `b : Spec R ⟶ S'` a morphism from the spectrum of a Noetherian local ring with residue field
`k`, and `C ∈ D_qc(Y)` with derived restriction to `Y ×_{S'} Spec R` in `D^b_coh`.  Let
`a : T₁ ⟶ S'` be a morphism such that `Spec k ⟶ S'` and `a` agree on a Noetherian algebraic
space `Z`, flat and surjective over `Spec k`.  If the derived restriction of `C` to
`Y ×_{S'} T₁` is perfect, then so is its restriction to `Y ×_{S'} Spec R`. -/
theorem perf_pull_fst_of_commonPoint (hZ : B.Contains (⊤_ Scheme.{u})) (hf : IsProperHom f)
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {T T₀ : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e₀ : (BigFppfOver.toScheme B S hS).obj T₀ ≅ Spec (.of (IsLocalRing.ResidueField R)))
    (i : T₀ ⟶ T) (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {a : T₁ ⟶ S'} {b : Space.yonedaSpace B S hS T ⟶ S'} {Z : AlgebraicSpaces B S hS} (z₁ : Z ⟶ T₁)
    (z₂ : Z ⟶ Space.yonedaSpace B S hS T₀) (w : z₁ ≫ a = z₂ ≫ representedSpaceMap B S hS i ≫ b)
    (hZN : IsNoetherianSpace hZ Z) (hz : IsFlatHom z₂) (hz' : IsSurjective B S hS z₂.hom)
    {C : D B S hS Y} (hC : Dqc Y C) (hCb : DbCoh _ ((pull (pullback.fst f b)).obj C))
    (h : Perf _ ((pull (pullback.fst f a)).obj C)) :
    Perf _ ((pull (pullback.fst f b)).obj C) := by
  have hT₀ : IsNoetherianSpace hZ (Space.yonedaSpace B S hS T₀) := by
    have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀) := IsNoetherian.of_iso e₀
    exact FourierMukai.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian T₀
  -- `C` is perfect over `Z`, hence over the closed point of `Spec R`
  have h₁ := perf_pull_fst_comp f z₁ h
  rw [w] at h₁
  have h₂ := perf_pull_fst_of_comp f hZ hf z₂ hT₀ hZN hz hz' hC h₁
  -- by Lemma 4.9 it is perfect over `Spec R`
  let v : pullback f (representedSpaceMap B S hS i ≫ b) ⟶ pullback f b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ representedSpaceMap B S hS i)
      (by simpa using pullback.condition)
  have hv : v ≫ pullback.fst f b = pullback.fst f (representedSpaceMap B S hS i ≫ b) :=
    pullback.lift_fst _ _ _
  have sq : IsPullback v (pullback.snd f (representedSpaceMap B S hS i ≫ b)) (pullback.snd f b)
      (representedSpaceMap B S hS i) :=
    IsPullback.of_right (by simpa only [hv] using IsPullback.of_hasPullback f _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f b)
  refine (perf_iff_perf_pull_closedFibre hZ e e₀ i hi sq (BaseChange.isProperHom_snd hf) hCb).2 ?_
  rw [← hv] at h₂
  exact RingedSite.IsPerfect.of_iso _ h₂ ((BaseChange.pullComp B S hS v (pullback.fst f b)).app C)

end CommonPoint

end FourierMukai.Perfectness
