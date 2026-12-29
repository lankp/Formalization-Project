/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Completion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.LocalRing
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.Counit
import Preliminaries.CommutativeAlgebra.Henselian.Criteria
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
import SchemeTheory.TopologiesOnSchemes.HenselizationSize
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Basic

/-!
# Property (FF) for the local rings of étale charts

Let `X` be a Noetherian algebraic space and `x` a point of it.  The completed strict henselization
of the completion of `𝒪_{U,u}`, for an étale morphism `U ⟶ X` from a scheme and a point `u` over
`x`, is the completion of the étale local ring of `X` at a geometric point over `x`.  So it does not
depend on `(U, u)`, and if it has property (FF) for one `(U, u)`, then the ring `𝒪_{W,w}` has it for
every `(W, w)` over `x`.  In that case the functor `Φ` is fully faithful over the closed point for
the base change to `Spec 𝒪_{W,w}` of a proper morphism `f : Y ⟶ X` from a regular algebraic space
with `𝒪 ≅ Rf_*𝒪_Y`.

## Main results

In the namespace `DCAG.DirectImageLocalization`:

* `nonempty_adicCompletion_etaleLocalRing_ringEquiv`: the comparison with the étale local ring.
* `HasFullyFaithfulDirectImagesAfterCompletion.stalk_of_isEtale`: independence of the chart.
* `hasFullyFaithfulDirectImagesAt_iff_afterCompletion`: property (FF) for the completed étale local
  ring, compared with the hypothesis of Theorem 5.10 for a chart.
* `exists_ringEquiv_adicCompletion_etaleLocalRing`: the completed étale local ring has a copy in the
  universe of the schemes, whose spectrum lies in the site.
* `isRegularSpace_pullback_stalkHom_comp`: regularity of `Y ×_X Spec 𝒪_{U,u}`.
* `HasFullyFaithfulDirectImages.full_and_faithful_quotientPush_stalkHom_comp`: full faithfulness
  over the local ring of a chart.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.18 and the proof
of Theorem 5.10.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E8 and 0AH9.

## Tags

étale local ring, completion, strict henselization, fully faithful, regular algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing AlgebraicGeometry.BigFppfOver

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The local ring of the scheme `U` at its point `u`. -/
local macro "𝒪[" U:term ", " u:term "]" : term =>
  `(((toScheme _ _ _).obj $U).presheaf.stalk $u)

/-- The completion of a Noetherian local ring has a strict henselization. -/
private theorem exists_isHenselization_adicCompletion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (K : Type u) [Field K]
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsLocalRing A)
      (_ : Algebra (AdicCompletion (maximalIdeal R) R) A),
      IsHenselization (AdicCompletion (maximalIdeal R) R) K A := by
  let Rc := AdicCompletion (maximalIdeal R) R
  have : HenselianLocalRing Rc := henselianLocalRing_of_isAdicComplete_maximalIdeal _
  have : IsHenselization Rc (ResidueField Rc) Rc := isHenselization_self Rc
  obtain ⟨-, -, -, A, h₁, h₂, h₃, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    IsHenselization.exists_strictHenselization_iUnion_finiteEtale.{u, u} Rc Rc K
  exact ⟨A, h₁, h₂, h₃, h⟩

/-- The completion of a Noetherian local ring has a strict henselization whose completion has its
spectrum in the site, if the site contains the spectrum of the ring. -/
private theorem exists_isHenselization_and_contains (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hR : B.Contains (Spec (.of R))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K)
      (_ : IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K) (A : Type u)
      (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra (AdicCompletion (maximalIdeal R) R) A),
      IsHenselization (AdicCompletion (maximalIdeal R) R) K A ∧
        B.Contains (Spec (.of (AdicCompletion (maximalIdeal A) A))) := by
  let K := SeparableClosure (ResidueField (AdicCompletion (maximalIdeal R) R))
  obtain ⟨A, _, _, _, h⟩ := exists_isHenselization_adicCompletion R K
  exact ⟨K, _, _, inferInstance, A, _, _, _, h,
    B.contains_spec_adicCompletion_of_isHenselization hR K A⟩

variable {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}

/-- **Lemma 2.18 (5)** with the separable closure `K` taken over the residue field of the completion
of `𝒪_{U,u}`: let `a : U ⟶ X` be an étale morphism from a scheme to a Noetherian algebraic space,
and `x` a geometric point of `X` over the image of `u`.  The completion of `𝒪_{X,x}` is isomorphic
to the completion of the strict henselization of the completion of `𝒪_{U,u}`. -/
theorem nonempty_adicCompletion_etaleLocalRing_ringEquiv (hX : IsNoetherianSpace X)
    (ha : Space.IsEtale B S hS a.hom) {u : (toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    [IsNoetherianRing 𝒪[U, u]] (K : Type u) [Field K]
    [Algebra (ResidueField (AdicCompletion (maximalIdeal 𝒪[U, u]) 𝒪[U, u])) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal 𝒪[U, u]) 𝒪[U, u])) K]
    (A : Type u) [CommRing A] [IsLocalRing A]
    [Algebra (AdicCompletion (maximalIdeal 𝒪[U, u]) 𝒪[U, u]) A]
    [IsHenselization (AdicCompletion (maximalIdeal 𝒪[U, u]) 𝒪[U, u]) K A] :
    Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+* AdicCompletion (maximalIdeal A) A) := by
  let R := 𝒪[U, u]
  let Rc := AdicCompletion (maximalIdeal R) R
  let r := ResidueField.map (algebraMap R Rc)
  have hr : Function.Bijective r := AdicCompletion.residueField_map_bijective R
  let : Algebra (ResidueField R) K := ((algebraMap (ResidueField Rc) K).comp r).toAlgebra
  have : IsSepClosed K := IsSepClosure.sep_closed (ResidueField Rc)
  have : Algebra.IsSeparable (ResidueField Rc) K := IsSepClosure.separable
  have : IsSepClosure (ResidueField R) K :=
    ⟨inferInstance, .of_equiv_equiv (RingEquiv.ofBijective _ hr).symm (RingEquiv.refl K)
      (RingHom.ext fun z ↦ congrArg (algebraMap (ResidueField Rc) K)
        ((RingEquiv.ofBijective _ hr).apply_symm_apply z))⟩
  obtain ⟨φ, _, -, -, h⟩ := exists_adicCompletion_etaleLocalRing_ringEquiv ha x hu hX K
  obtain ⟨E, -⟩ := h A fun _ ↦ rfl
  exact ⟨E⟩

/-- Let `a : U ⟶ X` and `b : W ⟶ X` be étale morphisms from schemes to a Noetherian algebraic space,
and let `u` and `w` have the same image in `X`.  If the completed strict henselization of the
completion of `𝒪_{U,u}` has property (FF), then `𝒪_{W,w}` has it.  This is a step of the proof of
[Lan26m, Theorem 5.10]. -/
theorem HasFullyFaithfulDirectImagesAfterCompletion.stalk_of_isEtale (hX : IsNoetherianSpace X)
    (ha : Space.IsEtale B S hS a.hom) (u : (toScheme B S hS).obj U) {W : BigFppfOver B S hS}
    {b : Space.yonedaSpace B S hS W ⟶ X} (hb : Space.IsEtale B S hS b.hom)
    (w : (toScheme B S hS).obj W)
    (h : ptsMap a ((pointsEquivScheme B S hS U).symm u) =
      ptsMap b ((pointsEquivScheme B S hS W).symm w))
    (H : HasFullyFaithfulDirectImagesAfterCompletion B S hS 𝒪[U, u]) :
    HasFullyFaithfulDirectImages B S hS 𝒪[W, w] := by
  obtain ⟨x, hx⟩ := exists_geometricRepresentative B S hS X.1
    (ptsMap b ((pointsEquivScheme B S hS W).symm w))
  obtain ⟨_, K, _, _, _, A, _, _, _, _, H⟩ := H
  obtain ⟨E⟩ := nonempty_adicCompletion_etaleLocalRing_ringEquiv hX ha x (h.trans hx.symm) K A
  let R := 𝒪[W, w]
  have : IsNoetherianRing R := isNoetherianRing_stalk_of_isEtale hX hb w
  let K' := SeparableClosure (ResidueField (AdicCompletion (maximalIdeal R) R))
  obtain ⟨A', _, _, _, _⟩ := exists_isHenselization_adicCompletion R K'
  obtain ⟨E'⟩ := nonempty_adicCompletion_etaleLocalRing_ringEquiv hX hb x hx.symm K' A'
  exact .of_completion_strictHenselization K' (H.of_ringEquiv (E.symm.trans E'))

/-! ### Property (FF) for the completed étale local ring -/

/-- Property (FF) for the completion of `𝒪_{X,x}` does not depend on the copy `A` of the completion
in the universe of the schemes. -/
theorem hasFullyFaithfulDirectImagesAt_iff {x : GeometricPoint B S hS X.1} {A : Type u} [CommRing A]
    (E : AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+* A) :
    HasFullyFaithfulDirectImagesAt x ↔ HasFullyFaithfulDirectImages B S hS A :=
  ⟨fun ⟨_, _, h, ⟨e⟩⟩ ↦ h.of_ringEquiv (e.symm.trans E), fun h ↦ ⟨A, _, h, ⟨E⟩⟩⟩

/-- Property (FF) for the completion of `𝒪_{X,x}` depends only on the point of `X` under the
geometric point `x`. -/
theorem hasFullyFaithfulDirectImagesAt_iff_of_image_eq {x x' : GeometricPoint B S hS X.1}
    (h : x.image = x'.image) :
    HasFullyFaithfulDirectImagesAt x ↔ HasFullyFaithfulDirectImagesAt x' :=
  have ⟨E⟩ := nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq h
  exists₂_congr fun _ _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨E.symm.trans e⟩, fun ⟨e⟩ ↦
    ⟨E.trans e⟩⟩

/-- Let `a : U ⟶ X` be an étale morphism from a scheme to a Noetherian algebraic space, `u` a point
of `U` and `x` a geometric point of `X` over the image of `u`.  The completion of `𝒪_{X,x}` has
property (FF) if and only if the completed strict henselization of the completion of `𝒪_{U,u}` has
it, which is the hypothesis of [Lan26m, Theorem 5.10]. -/
theorem hasFullyFaithfulDirectImagesAt_iff_afterCompletion (hX : IsNoetherianSpace X)
    (ha : Space.IsEtale B S hS a.hom) {u : (toScheme B S hS).obj U} {x : GeometricPoint B S hS X.1}
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) :
    HasFullyFaithfulDirectImagesAt x ↔
      HasFullyFaithfulDirectImagesAfterCompletion B S hS 𝒪[U, u] := by
  have hR := isNoetherianRing_stalk_of_isEtale hX ha u
  refine ⟨fun H ↦ ?_, fun ⟨_, K, _, _, _, A, _, _, _, _, H⟩ ↦ ?_⟩
  · let K := SeparableClosure (ResidueField (AdicCompletion (maximalIdeal 𝒪[U, u]) 𝒪[U, u]))
    obtain ⟨A, _, _, _, _⟩ := exists_isHenselization_adicCompletion 𝒪[U, u] K
    obtain ⟨E⟩ := nonempty_adicCompletion_etaleLocalRing_ringEquiv hX ha x hu K A
    exact ⟨hR, K, _, _, inferInstance, A, _, _, _, ‹_›, (hasFullyFaithfulDirectImagesAt_iff E).1 H⟩
  · obtain ⟨E⟩ := nonempty_adicCompletion_etaleLocalRing_ringEquiv hX ha x hu K A
    exact (hasFullyFaithfulDirectImagesAt_iff E).2 H

/-- Let `x` be a geometric point of a Noetherian algebraic space `X`.  The completion of `𝒪_{X,x}`
is isomorphic to a ring in the universe of the schemes whose spectrum lies in the site. -/
theorem exists_ringEquiv_adicCompletion_etaleLocalRing (hX : IsNoetherianSpace X)
    (x : GeometricPoint B S hS X.1) :
    ∃ (A : Type u) (_ : CommRing A), B.Contains (Spec (.of A)) ∧
      Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
        (etaleLocalRing B S hS X.1 x) ≃+* A) := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  let a : Space.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk b
  have ha : Space.IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  obtain ⟨u, hu⟩ : ∃ u, ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image :=
    ⟨pointsEquivScheme B S hS U w, (congrArg _ (Equiv.symm_apply_apply _ _)).trans hw⟩
  have := isNoetherianRing_stalk_of_isEtale hX ha u
  obtain ⟨K, _, _, _, A, _, _, _, _, hA⟩ := exists_isHenselization_and_contains 𝒪[U, u]
    (B.contains_spec_stalk_of_contains U.left.property u)
  exact ⟨_, _, hA, nonempty_adicCompletion_etaleLocalRing_ringEquiv hX ha x hu K A⟩

/-! ### The base change to the local ring of a chart -/

/-- Let `a : U ⟶ X` be an étale morphism from a scheme to an algebraic space, and `Y ⟶ X` a morphism
from a regular algebraic space.  Then `Y ×_X Spec 𝒪_{U,u}` is regular. -/
theorem isRegularSpace_pullback_stalkHom_comp {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hY : IsRegularSpace Y) (ha : Space.IsEtale B S hS a.hom) (u : (toScheme B S hS).obj U) :
    IsRegularSpace (pullback f (stalkHom U u ≫ a)) := by
  have h₁ : IsRegularSpace (pullback f a) :=
    hasEtaleLocalProperty_of_isEtale B S hS (pullback f a).2 Y.2 (h := (pullback.fst f a).hom)
      (isEtale_of_isPullback B S hS (pullback.snd f a) (pullback.fst f a) a f
        (IsPullback.of_hasPullback f a).flip ha) hY
  exact hasEtaleLocalProperty_of_iso B S hS _
    ((ObjectProperty.ι _).mapIso (pullbackLeftPullbackSndIso f a (stalkHom U u)))
    (isRegularSpace_pullback_stalkHom (pullback.snd f a) u h₁)

/-- Let `f : Y ⟶ X` be a proper morphism from a regular algebraic space with `𝒪 ≅ Rf_*𝒪_Y`, and
`U ⟶ X` an étale morphism from a scheme.  If `𝒪_{U,u}` has property (FF), then `Φ` is fully faithful
for the projection `Y ×_X Spec 𝒪_{U,u} ⟶ Spec 𝒪_{U,u}` over the closed point.  This is a step of the
proof of [Lan26m, Theorem 5.10]. -/
theorem HasFullyFaithfulDirectImages.full_and_faithful_quotientPush_stalkHom_comp
    {Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsProperHom f) (hY : IsRegularSpace Y)
    (h : IsStructureUnitIso f) (ha : Space.IsEtale B S hS a.hom) {u : (toScheme B S hS).obj U}
    (H : HasFullyFaithfulDirectImages B S hS 𝒪[U, u])
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS (stalkObject U u)))
    (hp : IsProperHom (pullback.snd f (stalkHom U u ≫ a)))
    {x : Pts (Space.yonedaSpace B S hS (stalkObject U u))} (hx : IsClosedPt x) :
    (quotientPush (pullback.snd f (stalkHom U u ≫ a)) hT hp hx).Full ∧
      (quotientPush (pullback.snd f (stalkHom U u ≫ a)) hT hp hx).Faithful :=
  H (Iso.refl _) _ hT hp hx (isRegularSpace_pullback_stalkHom_comp f hY ha u)
    (h.pullback_snd hf (isFlat_comp B S hS (Space.yonedaSpace B S hS _).2
      (Space.yonedaSpace B S hS _).2 X.2 _ _ (isFlat_stalkHom U u) (isFlat_of_isEtale B S hS ha)))

end DCAG.DirectImageLocalization
