/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import Mathlib.FieldTheory.Separable
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.NoetherianPermanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocusFlat
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SeparableBaseChange
import Preliminaries.Tags.Attribute
import SchemeTheory.PropertiesOfSchemes.Noetherian
import SchemeTheory.Varieties.Pullback.StalkTensor

/-!
# Regularity under base change to the completion

Let `(R, 𝔪, k) → (R', 𝔪', k')` be a flat local homomorphism of Noetherian local rings such that
`𝔪R' = 𝔪'` and `k'/k` is separable algebraic, for instance the completion of `R`
(`library/Preliminaries/CommutativeAlgebra/AdicCompletion/ResidueField.lean`).  If `Y` is a regular
algebraic space, proper over `Spec R`, then `Y ×_R Spec R'` is regular and Noetherian.

At the points over the closed point of `Spec R'` this holds because the closed fibres of the
homomorphisms of local rings are fields.  Every closed point of `Y ×_R Spec R'` is such a point, as
this space is proper over `Spec R'`, and a Noetherian algebraic space is regular if it is regular at
its closed points.

## Main results

* `AlgebraicGeometry.isRegularLocalRing_stalk_of_isPullback_spec`: the local rings of a scheme
  `X ×_R Spec R'` over the closed point of `Spec R'`.
* `DCAG.AlgebraicSpace.isRegularSpace_and_isNoetherianSpace_of_isPullback`: the statement
  for algebraic spaces.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.19.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 031E, 030U, 0B7W and 0AFS.

## Tags

regular algebraic space, completion, base change, separable extension
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing

universe u

variable {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] [Algebra R R']
  [IsLocalHom (algebraMap R R')] [Module.Flat R R']
  [Algebra.IsSeparable (ResidueField R) (ResidueField R')]

namespace AlgebraicGeometry

/-- The case of the chosen fibre product. -/
private theorem isRegularLocalRing_stalk_pullback_spec {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    (w : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) : Scheme.{u}))
    [IsNoetherianRing ((pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk w)]
    (hw : pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R R'))) w = closedPoint R')
    (hx : IsRegularLocalRing (X.presheaf.stalk (pullback.fst f _ w))) :
    IsRegularLocalRing ((pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))).presheaf.stalk w) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  let W : Scheme.{u} := pullback f i
  let p : W ⟶ X := pullback.fst f i
  obtain ⟨ψ, h₁, h₂, h₃⟩ := exists_isLocalization_atPrime_stalk_tensorProduct R R' X f w
  let φ : CommRingCat.of R ⟶ X.presheaf.stalk (p w) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ (p w) trivial
  let : Algebra R (X.presheaf.stalk (p w)) := φ.hom.toAlgebra
  let : Algebra (X.presheaf.stalk (p w)) (W.presheaf.stalk w) := (p.stalkMap w).hom.toAlgebra
  -- the point `p w` lies over the closed point of `Spec R`
  have hfw : f (p w) = closedPoint R := by
    have h := congr($(pullback.condition (f := f) (g := i)) w)
    exact h.trans ((congrArg i hw).trans (comap_closedPoint (algebraMap R R')))
  have : IsLocalHom (algebraMap R (X.presheaf.stalk (p w))) := by
    refine (isLocalHom_iff_comap_closedPoint _).2 ?_
    have h := congr($(specMap_stalkStructureMap f (p w)) (closedPoint _))
    exact h.trans ((congrArg f (Scheme.fromSpecStalk_closedPoint)).trans hfw)
  have : IsLocalHom (algebraMap (X.presheaf.stalk (p w)) (W.presheaf.stalk w)) :=
    inferInstanceAs (IsLocalHom (p.stalkMap w).hom)
  have : Flat i := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 ‹_›)
  have : Module.Flat (X.presheaf.stalk (p w)) (W.presheaf.stalk w) :=
    RingHom.flat_algebraMap_iff.1 (Flat.stalkMap p w)
  exact IsRegularLocalRing.of_isLocalization_tensorProduct ψ h₁ h₃ h hx

/-- **The local rings over the closed point.**  Let `(R, 𝔪, k) → (R', 𝔪', k')` be a flat local
homomorphism of local rings with `𝔪R' = 𝔪'` and `k'/k` separable algebraic, `X` a scheme over
`Spec R` and `W = X ×_R Spec R'` with projection `p : W ⟶ X`.  Let `w` be a point of `W` over the
closed point of `Spec R'` with Noetherian local ring.  If the local ring of `X` at `p(w)` is
regular, then so is that of `W` at `w`. -/
theorem isRegularLocalRing_stalk_of_isPullback_spec {X W : Scheme.{u}} {p : W ⟶ X}
    {q : W ⟶ Spec (.of R')} {f : X ⟶ Spec (.of R)}
    (sq : IsPullback p q f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (w : W)
    [IsNoetherianRing (W.presheaf.stalk w)] (hw : q w = closedPoint R')
    (hx : IsRegularLocalRing (X.presheaf.stalk (p w))) :
    IsRegularLocalRing (W.presheaf.stalk w) := by
  let e := sq.isoPullback
  let ε := (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv
  have h₁ : pullback.fst f _ (e.hom w) = p w := congr($(sq.isoPullback_hom_fst) w)
  have h₂ : pullback.snd f _ (e.hom w) = q w := congr($(sq.isoPullback_hom_snd) w)
  have := isNoetherianRing_of_ringEquiv _ ε.symm
  have := isRegularLocalRing_stalk_pullback_spec f h (e.hom w) (h₂.trans hw) (h₁ ▸ hx)
  exact IsRegularLocalRing.of_ringEquiv ε

end AlgebraicGeometry

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a proper morphism `f'` to a scheme `T' ≅ Spec R'` and a chart `b : W ⟶ Y'`, a point of `W`
over a closed point of `Y'` lies over the closed point of `Spec R'`. -/
private theorem map_eq_closedPoint_of_isClosedPt_ptsMap {T' W : BigFppfOver B S hS}
    (e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')) {Y' : AlgebraicSpaces B S hS}
    {f' : Y' ⟶ yonedaSpace B S hS T'} (hf' : IsProperHom f') {b : yonedaSpace B S hS W ⟶ Y'}
    {q : W ⟶ T'} (hbf : b ≫ f' = representedSpaceMap B S hS q) {z : Pts (yonedaSpace B S hS W)}
    (hy : IsClosedPt (ptsMap b z)) :
    ((BigFppfOver.toScheme B S hS).map q ≫ e'.hom) (pointsToScheme B S hS W z) =
      closedPoint R' := by
  have h₁ : IsClosedPt (ptsMap f' (ptsMap b z)) := by
    simpa [IsClosedPt] using BaseChange.isClosedMap_ptsMap_of_isProperHom f' hf' _ hy
  have h₃ : ptsMap f' (ptsMap b z) = ptsMap (representedSpaceMap B S hS q) z :=
    (congrFun (pointsMap_comp B S hS _ b.hom f'.hom) z).symm.trans
      (congrArg (fun k ↦ ptsMap k z) hbf)
  exact ((congrArg e'.hom
    (pointsToScheme_pointsMap_yoneda B S hS q z)).symm.trans
    (congrArg (fun t ↦ e'.hom (pointsToScheme B S hS T' t)) h₃.symm)).trans
      (pointsToScheme_eq_closedPoint_of_isClosedPt e' h₁)

/-- The local ring of a chart `V` of a regular Noetherian algebraic space `Y` is regular at the
image of a point under a morphism of schemes `p : W ⟶ V`. -/
private theorem isRegularLocalRing_stalk_pointsToScheme {V W : BigFppfOver B S hS}
    {Y : AlgebraicSpaces B S hS} (hYN : IsNoetherianSpace Y) (hY : IsRegularSpace Y)
    {a : yonedaSpace B S hS V ⟶ Y} (ha : IsEtale B S hS a.hom) (p : W ⟶ V)
    (z : Pts (yonedaSpace B S hS W)) :
    IsRegularLocalRing (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk
      ((BigFppfOver.toScheme B S hS).map p (pointsToScheme B S hS W z))) := by
  have h₁ := (ptsMap_mem_regularLocus_iff a ha
    (ptsMap (representedSpaceMap B S hS p) z)).1
      ((isRegularSpace_iff_forall_isRegularAt hYN.2.2).1 hY _)
  have h₂ := (mem_regularLocus_yonedaSpace_iff V _).1 h₁
  exact (pointsToScheme_pointsMap_yoneda B S hS p z) ▸ h₂

/-- **Lemma 2.19** (`lem:regular-completion`): let `(R, 𝔪, k) → (R', 𝔪', k')` be a flat local
homomorphism of Noetherian local rings such that `𝔪R' = 𝔪'` and `k'/k` is separable algebraic, and
`f : Y ⟶ Spec R` a proper morphism from a regular algebraic space.  Then `Y' = Y ×_R Spec R'` is
regular and Noetherian.  Here `T` and `T'` are the schemes `Spec R` and `Spec R'` over the base `S`.

Source statement: "Let $(R,\mathfrak{m},k) \to (R^\prime,\mathfrak{m}^\prime,k^\prime)$ be a flat
local homomorphism of Noetherian local rings. Suppose that $\mathfrak{m}R^\prime =
\mathfrak{m}^\prime$ and that $k^\prime$ is a separable algebraic extension of $k$ [...]. Consider a
proper morphism $Y \to \operatorname{Spec}(R)$ from a regular Noetherian algebraic space $Y$. Then
$Y \times_{\operatorname{Spec}(R)} \operatorname{Spec}(R^\prime)$ is regular and Noetherian."

The space `Y` is Noetherian because it is proper over `Spec R`. -/
@[paper Lan26m "lem:regular-completion"]
theorem isRegularSpace_and_isNoetherianSpace_of_isPullback [IsNoetherianRing R]
    [IsNoetherianRing R'] (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    {T T' : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')) (i : T' ⟶ T)
    (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS T'} (sq : IsPullback g f' f (representedSpaceMap B S hS i))
    (hf : IsProperHom f) (hY : IsRegularSpace Y) :
    IsRegularSpace Y' ∧ IsNoetherianSpace Y' := by
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := .of_iso e
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj T') := .of_iso e'
  have hYN : IsNoetherianSpace Y :=
    BaseChange.isNoetherianSpace_of_isProperHom f (isNoetherian_yoneda_of_isNoetherian T) hf
  have hf' : IsProperHom f' := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf
  have hN : IsNoetherianSpace Y' :=
    BaseChange.isNoetherianSpace_of_isProperHom f' (isNoetherian_yoneda_of_isNoetherian T') hf'
  refine ⟨(isRegularSpace_iff_forall_isClosedPt hN).2 fun y hy ↦ ?_, hN⟩
  -- étale presentations `a : V ⟶ Y` and `b : V ×_T T' ⟶ Y'`, and a point `z` over `y`
  obtain ⟨V, c, a, b, ha, -, hb, hb', hbf, -⟩ := exists_isEtale_presentation_of_isPullback i sq
  obtain ⟨z, rfl⟩ := hb' y
  let W := pullback c i
  let F := BigFppfOver.toScheme B S hS
  have : IsLocallyNoetherian (F.obj W) :=
    isLocallyNoetherian_of_etaleChart B S hS Y'.1 Y'.2 hN.2.2 W b.hom
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 hb)
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have sqW : IsPullback (F.map (pullback.fst c i)) (F.map (pullback.snd c i) ≫ e'.hom)
      (F.map c ≫ e.hom) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    ((IsPullback.of_hasPullback c i).map F).paste_vert (IsPullback.of_vert_isIso ⟨hi⟩)
  let w := pointsToScheme B S hS W z
  -- the closed point `y` lies over the closed point of `Spec R'`
  have hw := map_eq_closedPoint_of_isClosedPt_ptsMap e' hf' hbf hy
  -- `Y` is regular at the image of `y`
  have hx : IsRegularLocalRing ((F.obj V).presheaf.stalk (F.map (pullback.fst c i) w)) :=
    isRegularLocalRing_stalk_pointsToScheme hYN hY ha (pullback.fst c i) z
  exact (ptsMap_mem_regularLocus_iff b hb z).2 ((mem_regularLocus_yonedaSpace_iff W z).2
    (isRegularLocalRing_stalk_of_isPullback_spec sqW h w hw hx))

end DCAG.AlgebraicSpace
