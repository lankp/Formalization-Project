/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularSpaceStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import SchemeTheory.EtaleCohomology.Curves.GenericFibreStalk
public import SchemeTheory.PropertiesOfSchemes.NoetherianFromSpecStalk
public import SchemeTheory.PropertiesOfSchemes.Normal
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat

/-!
# Birational morphisms over the spectrum of a local ring

Let $f \colon Y \to T$ be a morphism from an algebraic space to a scheme and let $p$ be a point of
$T$.  The local rings of $Y \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$ are local rings of $Y$,
so that this fibre product is reduced, normal or regular if $Y$ is.  If $T$ is Noetherian and $f$ is
proper and birational, then so is its base change to $\operatorname{Spec}(\mathcal{O}_{T,p})$.

## Main results

* `DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_stalkHom`: birationality.
* `DCAG.AlgebraicSpace.hasEtaleLocalProperty_pullback_stalkHom`: properties of local rings
  pass to the fibre product, with the cases `isReduced_pullback_stalkHom` and
  `isNormal_pullback_stalkHom`; `isRegularSpace_pullback_stalkHom` is the regular case.
* `DCAG.AlgebraicSpace.exists_iso_yonedaSpace_pullback_stalkHom`: the local rings if $Y$ is
  a scheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 8.4 (1).

## Tags

algebraic space, birational morphism, local ring, localization
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 8.4 (1), third claim** (`lem:birational-basic-restrict`).  The base change of a proper
birational morphism to a Noetherian scheme along the spectrum of a local ring is proper and
birational.

Source statement: If $X$ is a scheme and $x \in X$, then the projection
$\widetilde{X} \times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to
\operatorname{Spec}(\mathcal{O}_{X,x})$ is proper and birational. -/
@[paper Lan26m "lem:birational-basic-restrict" "(local rings)"]
theorem IsBirationalHom.pullback_snd_stalkHom {T : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ Space.yonedaSpace B S hS T} (h : IsBirationalHom f) (hf : IsProperHom f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsProperHom (pullback.snd f (stalkHom T p)) ∧
      IsBirationalHom (pullback.snd f (stalkHom T p)) :=
  h.pullback_snd hf hT (stalkHom T p) (isFlat_stalkHom T p)

attribute [local instance] preservesLimitsOfShape_walkingCospan_toScheme

variable {T T' : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}

/-- **Étale-local properties under base change along a morphism of schemes.**  Let $i \colon T' \to
T$ be a morphism of schemes such that $W = V \times_T T'$ has the property $Q$ for every scheme $V$
over $T$ with the property $P$.  If an algebraic space $Y$ over $T$ has a surjective étale morphism
from a scheme with the property $P$, then $Y \times_T T'$ has one from a scheme with the property
$Q$. -/
theorem hasEtaleLocalProperty_pullback_of_forall_isPullback (f : Y ⟶ Space.yonedaSpace B S hS T)
    (i : T' ⟶ T) {P Q : ObjectProperty Scheme.{u}}
    (h : ∀ {V W : Scheme.{u}} {a : W ⟶ V} {b : W ⟶ (BigFppfOver.toScheme B S hS).obj T'}
      {c : V ⟶ (BigFppfOver.toScheme B S hS).obj T},
      IsPullback a b c ((BigFppfOver.toScheme B S hS).map i) → P V → Q W)
    (hY : HasEtaleLocalProperty B S hS Y.1 P) :
    HasEtaleLocalProperty B S hS (pullback f (representedSpaceMap B S hS i)).1 Q := by
  obtain ⟨V, a₀, hsurj, het, hV⟩ := hY
  let a : Space.yonedaSpace B S hS V ⟶ Y := ObjectProperty.homMk a₀
  obtain ⟨c, hc⟩ := yoneda.map_surjective (a₀ ≫ f.hom)
  have hc' : representedSpaceMap B S hS c = a ≫ f := ObjectProperty.hom_ext _ hc
  have sq := IsPullback.of_hasPullback f (representedSpaceMap B S hS i)
  have sqV : IsPullback (representedSpaceMap B S hS (pullback.fst c i))
      (representedSpaceMap B S hS (pullback.snd c i)) (a ≫ f) (representedSpaceMap B S hS i) :=
    hc' ▸ IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((IsPullback.of_hasPullback c i).map yoneda)
  let b := sq.lift (representedSpaceMap B S hS (pullback.fst c i) ≫ a)
    (representedSpaceMap B S hS (pullback.snd c i)) ((Category.assoc _ _ _).trans sqV.w)
  have sqb : IsPullback (representedSpaceMap B S hS (pullback.fst c i)) b a (pullback.fst f _) :=
    IsPullback.of_bot (by rwa [sq.lift_snd]) (sq.lift_fst _ _ _).symm sq
  refine ⟨pullback c i, b.hom,
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ (pullback f _).2 _ b.hom).2
      (isSurjective_of_isPullback B S hS sqb
        ((presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 V a₀).1 hsurj)),
    (isEtale_iff_presheaf_of_yoneda B S hS b.hom).1
      (isEtale_of_isPullback B S hS _ _ _ _ sqb
        ((isEtale_iff_presheaf_of_yoneda B S hS a₀).2 het)),
    h ((IsPullback.of_hasPullback c i).map (BigFppfOver.toScheme B S hS)) hV⟩

/-- The local rings of $V \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$ are local rings of $V$:
the projection to $V$ is flat and a preimmersion. -/
theorem isIso_stalkMap_of_isPullback_fromSpecStalk {T V W : Scheme.{u}} {p : T} {a : W ⟶ V}
    {b : W ⟶ Spec (T.presheaf.stalk p)} {c : V ⟶ T} (sq : IsPullback a b c (T.fromSpecStalk p))
    (w : W) : IsIso (a.stalkMap w) := by
  have : Flat (T.fromSpecStalk p) := flat_fromSpecStalk T p
  have : Flat a := MorphismProperty.of_isPullback sq.flip ‹_›
  have : IsPreimmersion a := MorphismProperty.of_isPullback sq.flip inferInstance
  exact isIso_stalkMap_of_flat_of_isPreimmersion a w

variable (f : Y ⟶ Space.yonedaSpace B S hS T) (p : (BigFppfOver.toScheme B S hS).obj T)

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), for a property of local
rings. Let $Y$ be an algebraic space over a scheme $T$ and let $p$ be a point of $T$.  A property of
rings, stable under isomorphisms, which the local rings of $Y$ have in the étale topology is had by
those of $Y \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$. -/
theorem hasEtaleLocalProperty_pullback_stalkHom (P : ObjectProperty CommRingCat.{u})
    [P.IsClosedUnderIsomorphisms]
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ ∀ v, P (V.presheaf.stalk v))) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ ∀ v, P (V.presheaf.stalk v)) :=
  hasEtaleLocalProperty_pullback_of_forall_isPullback f (stalkObjectHom T p)
    (fun {_ _ a _ _} sq hV w ↦
      have := isIso_stalkMap_of_isPullback_fromSpecStalk sq w
      P.prop_of_iso (asIso (a.stalkMap w)) (hV (a w))) h

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), reduced algebraic spaces.

Source statement: In this case, if $\widetilde{X}$ is reduced (resp.\ normal, regular), then so is
$\widetilde{X} \times_X \operatorname{Spec}(\mathcal{O}_{X,x})$. [...] The last two claims hold for
every morphism $h$ from a Noetherian algebraic space to a Noetherian scheme.

The hypotheses that the spaces are Noetherian are not needed. -/
@[paper Lan26m "lem:birational-basic-restrict" "(reduced)"]
theorem isReduced_pullback_stalkHom
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsReduced V) :=
  hasEtaleLocalProperty_pullback_of_forall_isPullback f (stalkObjectHom T p)
    (fun {_ W a _ _} sq (_ : IsReduced _) ↦
      have (w : W) : _root_.IsReduced (W.presheaf.stalk w) :=
        have := isIso_stalkMap_of_isPullback_fromSpecStalk sq w
        isReduced_of_injective _
          (asIso (a.stalkMap w)).commRingCatIsoToRingEquiv.symm.injective
      isReduced_of_isReduced_stalk W) h

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), normal algebraic spaces.

Source statement: In this case, if $\widetilde{X}$ is reduced (resp.\ normal, regular), then so is
$\widetilde{X} \times_X \operatorname{Spec}(\mathcal{O}_{X,x})$. [...] The last two claims hold for
every morphism $h$ from a Noetherian algebraic space to a Noetherian scheme.

The hypotheses that the spaces are Noetherian are not needed. -/
@[paper Lan26m "lem:birational-basic-restrict" "(normal)"]
theorem isNormal_pullback_stalkHom
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsNormal V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsNormal V) :=
  hasEtaleLocalProperty_pullback_of_forall_isPullback f (stalkObjectHom T p)
    (fun {V W a _ _} sq hV ↦ (isNormal_iff_stalk_normal W).2 fun w ↦ by
      have := isIso_stalkMap_of_isPullback_fromSpecStalk sq w
      let e := (asIso (a.stalkMap w)).commRingCatIsoToRingEquiv
      obtain ⟨_, _⟩ := (isNormal_iff_stalk_normal V).1 hV (a w)
      exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩) h

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), regular algebraic spaces.

Source statement: In this case, if $\widetilde{X}$ is reduced (resp.\ normal, regular), then so is
$\widetilde{X} \times_X \operatorname{Spec}(\mathcal{O}_{X,x})$. [...] The last two claims hold for
every morphism $h$ from a Noetherian algebraic space to a Noetherian scheme.

The algebraic space $\widetilde{X}$ is locally Noetherian because it is regular; no hypothesis on
$X$ is needed. -/
@[paper Lan26m "lem:birational-basic-restrict" "(regular)"]
theorem isRegularSpace_pullback_stalkHom (h : IsRegularSpace Y) :
    IsRegularSpace (pullback f (stalkHom T p)) :=
  hasEtaleLocalProperty_pullback_of_forall_isPullback f (stalkObjectHom T p)
    (fun {_ _ a _ _} sq (hV : IsRegular _) ↦
      have := isLocallyNoetherian_of_isRegular hV
      isRegular_of_isIso_stalkMap a (isIso_stalkMap_of_isPullback_fromSpecStalk sq)
        (Scheme.isLocallyNoetherian_of_isPullback_fromSpecStalk sq) hV) h

/-- **Lemma 8.4 (1), fifth claim** (`lem:birational-basic-restrict`).  Let $V \to T$ be a morphism
of schemes and $p$ a point of $T$.  Then $V \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$ is a
scheme and each of its local rings is isomorphic to a local ring of $V$.

Source statement: Moreover, if $\widetilde{X}$ is a scheme, then every local ring of
$\widetilde{X} \times_X \operatorname{Spec}(\mathcal{O}_{X,x})$ is isomorphic to a local ring of
$\widetilde{X}$. -/
@[paper Lan26m "lem:birational-basic-restrict" "(schemes)"]
theorem exists_iso_yonedaSpace_pullback_stalkHom {V : BigFppfOver B S hS}
    (f : Space.yonedaSpace B S hS V ⟶ Space.yonedaSpace B S hS T) :
    ∃ W : BigFppfOver B S hS, Nonempty (pullback f (stalkHom T p) ≅ Space.yonedaSpace B S hS W) ∧
      ∀ w : (BigFppfOver.toScheme B S hS).obj W, ∃ v : (BigFppfOver.toScheme B S hS).obj V,
        Nonempty (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w ≅
          ((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
  obtain ⟨c, hc⟩ := yoneda.map_surjective f.hom
  have hc' : representedSpaceMap B S hS c = f := ObjectProperty.hom_ext _ hc
  have sq : IsPullback (representedSpaceMap B S hS (pullback.fst c (stalkObjectHom T p)))
      (representedSpaceMap B S hS (pullback.snd c (stalkObjectHom T p))) f (stalkHom T p) :=
    hc' ▸ IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((IsPullback.of_hasPullback c (stalkObjectHom T p)).map yoneda)
  refine ⟨pullback c (stalkObjectHom T p), ⟨sq.isoPullback.symm⟩, fun w ↦ ?_⟩
  have := isIso_stalkMap_of_isPullback_fromSpecStalk
    ((IsPullback.of_hasPullback c (stalkObjectHom T p)).map (BigFppfOver.toScheme B S hS)) w
  exact ⟨_, ⟨(asIso (((BigFppfOver.toScheme B S hS).map
    (pullback.fst c (stalkObjectHom T p))).stalkMap w)).symm⟩⟩

end DCAG.AlgebraicSpace
