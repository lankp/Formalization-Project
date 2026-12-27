/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
public import FourierMukai.IntegralTransform.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.RegularLocalRings
public import StacksFrontier.AlgebraicGeometry.Spaces.SectionsOfPullback
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Completion
import FourierMukai.Tags.Attribute
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

/-!
# Regular points and étale local rings

A Noetherian algebraic space is regular at a point `x` if and only if the completion of its étale
local ring at a geometric point over `x` is a regular local ring.

## Main results

* `FourierMukai.AlgebraicSpace.isRegularAt_iff_isRegularLocalRing_stalk`: regularity at a point is
  regularity of the local ring of an étale chart.
* `FourierMukai.AlgebraicSpace.isRegularAt_iff_isRegularLocalRing_adicCompletion`: the statement on
  the completed étale local ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 11.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00OF, 031E and 0AH9.

## Tags

regular local ring, étale local ring, completion, algebraic space
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver
open IsLocalRing

universe u

namespace FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- Let `a : U ⟶ X` be an étale morphism from a scheme to an algebraic space, and `u` a point of
`U`.  Then `X` is regular at the image of `u` if and only if the ring `𝒪_{U,u}` is regular
([Stacks, Tag 0AH9]). -/
theorem isRegularAt_iff_isRegularLocalRing_stalk {U : BigFppfOver B S hS}
    {a : Space.yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    (u : (toScheme B S hS).obj U) :
    IsRegularAt B S hS X.1 (ptsMap a ((pointsEquivScheme B S hS U).symm u)) ↔
      IsRegularLocalRing (((toScheme B S hS).obj U).presheaf.stalk u) := by
  obtain ⟨q, hq⟩ := Quot.exists_rep ((pointsEquivScheme B S hS U).symm u)
  obtain rfl : schemePoint B S hS U q = u := (Equiv.eq_symm_apply _).1 hq
  have ha' := (isEtale_iff_presheaf_of_yoneda B S hS _).1 ha
  exact ⟨fun h ↦ h U a.hom ha' q (congrArg _ hq), fun h ↦
    (isRegularAt_iff_exists_etale_chart B S hS X.1 X.2 _).2 ⟨U, a.hom, ha', q, congrArg _ hq, h⟩⟩

/-- A flat local homomorphism `R → R'` of Noetherian local rings with `𝔪R' = 𝔪'` transfers
regularity in both directions ([Stacks, Tags 00OF and 031E]). -/
private theorem isRegularLocalRing_iff_of_flat {R R' : Type*} [CommRing R] [CommRing R']
    [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R] [IsNoetherianRing R'] {c : R →+* R'}
    (hc : c.Flat) (hl : IsLocalHom c) (h : (maximalIdeal R).map c = maximalIdeal R') :
    IsRegularLocalRing R ↔ IsRegularLocalRing R' := by
  algebraize [c]
  refine ⟨fun hR ↦ ?_, fun _ ↦ .of_flat_of_isLocalHom R'⟩
  refine isRegularLocalRing_of_flat_of_closedFibre R R' hR ?_
    (RingHom.flat_algebraMap_iff.1 hc)
  have : IsRegularLocalRing (R' ⧸ maximalIdeal R') :=
    let := Ideal.Quotient.field (maximalIdeal R')
    inferInstance
  exact .of_ringEquiv (Ideal.quotEquivOfEq h.symm)

/-- **Reminder 11.1** (`remind:spaces-local`), regularity: a Noetherian algebraic space `X` is
regular at the point under a geometric point `x` if and only if the completion of the étale local
ring of `X` at `x` is a regular local ring.

Source statement: "Let $X$ be a Noetherian algebraic space. Pick $x \in |X|$ and a geometric point
$\overline{x}$ of $X$ lying over $x$. [...] Hence, $X$ is regular at $x$ if, and only if,
$\widehat{\mathcal{O}_{X,\overline{x}}}$ is."

The assertions of the reminder on the completion before this one are those of Lemma 2.18 (5),
`isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing` and
`nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq`. -/
@[paper Lan26m "remind:spaces-local" "(regularity)"]
theorem isRegularAt_iff_isRegularLocalRing_adicCompletion (hX : IsNoetherianSpace X)
    (x : GeometricPoint B S hS X.1) :
    IsRegularAt B S hS X.1 x.image ↔ IsRegularLocalRing (AdicCompletion
      (maximalIdeal (Space.etaleLocalRing B S hS X.1 x)) (Space.etaleLocalRing B S hS X.1 x)) := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  let a : Space.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk b
  have ha : Space.IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  let u := pointsEquivScheme B S hS U w
  have hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image :=
    (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw
  have := isNoetherianRing_stalk_of_isEtale hX ha u
  obtain ⟨φ, _, -, -, _, -, -, -, hf, hl, h⟩ :=
    isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing ha x hu hX
      (SeparableClosure (ResidueField (((toScheme B S hS).obj U).presheaf.stalk u)))
  rw [← hu, isRegularAt_iff_isRegularLocalRing_stalk ha]
  exact isRegularLocalRing_iff_of_flat hf hl h

end FourierMukai.AlgebraicSpace
