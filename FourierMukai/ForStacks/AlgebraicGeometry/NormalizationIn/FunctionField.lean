/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.Topology.Sober.Generization

/-!
# Finite normal covers are normalizations in their function fields

Let `W` be an integral Noetherian scheme and `g : V ⟶ W` be a finite morphism from a normal scheme
which maps generic points to generic points.  Then `V` is the normalization of `W` in the ring of
rational functions of `V`, the product of the local rings at the generic points.

## Main results

* `AlgebraicGeometry.Scheme.exists_section_of_isIntegralElem`: on a normal scheme a rational
  function which is integral over the sections on an open subset is a section there.
* `AlgebraicGeometry.Scheme.exists_iso_normalizationIn`: the statement above.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (1).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {V : Scheme.{u}}

/-- **The sections of a normal scheme are integrally closed in the rational functions**: a rational
function whose values at the generic points of `U` are integral over the sections on `U` is a
section on `U`. -/
theorem exists_section_of_isIntegralElem [IsNormal V] [IsLocallyNoetherian V] {U : V.Opens}
    (f : V.GenericFunctions) (hf : ∀ (η : genericPoints V) (hη : η.1 ∈ U),
      (V.presheaf.germ U η.1 hη).hom.IsIntegralElem (f η)) :
    ∃ s : Γ(V, U), ∀ (η : genericPoints V) (hη : η.1 ∈ U), V.presheaf.germ U η.1 hη s = f η := by
  refine (exists_section_iff_forall_orderAt_nonneg U f).2 fun x hx h1 ↦ ?_
  have h := V.componentGenericPoint_specializes x
  by_cases h0 : f (V.componentGenericPoint x) = 0
  · exact (orderAt_eq_zero_of_apply_eq_zero h0).ge
  refine (orderAt_nonneg_iff h1 h h0).2 ?_
  let : Algebra (V.presheaf.stalk x) (V.presheaf.stalk (V.componentGenericPoint x).1) :=
    (V.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints (V.componentGenericPoint x).2 h
  refine IsIntegrallyClosed.isIntegral_iff.1 ?_
  obtain ⟨p, hp, hp0⟩ := hf _ (h.mem_open U.isOpen hx)
  refine ⟨p.map (V.presheaf.germ U x hx).hom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← hp0]
  congr 1
  exact congr($(V.presheaf.germ_stalkSpecializes hx h).hom)

/-- The ring of rational functions of a normal scheme is reduced. -/
theorem isReduced_genericFunctions (V : Scheme.{u}) [IsNormal V] :
    _root_.IsReduced V.GenericFunctions := by
  have (η : genericPoints V) := (isNormal_iff_stalk_normal V).1 ‹_› η.1 |>.choose
  infer_instance

section

variable [Finite (genericPoints V)]

/-- The morphism from the spectrum of the ring of rational functions, on the factor of a generic
point. -/
theorem SpecMap_eval_fromSpecGenericFunctions (η : genericPoints V) :
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η))
      ≫ V.fromSpecGenericFunctions = V.fromSpecStalk η.1 := by
  rw [← ι_sigmaSpec, fromSpecGenericFunctions, Category.assoc, IsIso.hom_inv_id_assoc,
    Sigma.ι_comp_desc]

variable {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] (g : V ⟶ W)
  (hg : Set.MapsTo g (genericPoints V) (genericPoints W))

/-- The morphism from the spectrum of the ring of rational functions of `V` to `W`. -/
theorem fromSpecGenericFunctions_comp :
    V.fromSpecGenericFunctions ≫ g = specOfFunctionField (g.functionFieldPullback hg) := by
  rw [← cancel_epi (sigmaSpec fun η : genericPoints V ↦ V.presheaf.stalk η.1)]
  refine Sigma.hom_ext _ _ fun η ↦ ?_
  rw [ι_sigmaSpec_assoc, ι_sigmaSpec_assoc]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [SpecMap_eval_fromSpecGenericFunctions, specOfFunctionField, ← Spec.map_comp_assoc]
  have h : g.functionFieldPullback hg ≫ CommRingCat.ofHom
      (Pi.evalRingHom (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η) =
      W.presheaf.stalkSpecializes (x := g η.1) (y := genericPoint W)
        (specializes_of_eq (by simpa [genericPoints_eq_singleton] using hg η.2)) ≫
          g.stalkMap η.1 := rfl
  rw [h, Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk,
    SpecMap_stalkMap_fromSpecStalk]

/-- The morphism from the spectrum of the ring of rational functions to the scheme is dominant. -/
theorem isDominant_fromSpecGenericFunctions : IsDominant V.fromSpecGenericFunctions := by
  refine ⟨fun x ↦ ?_⟩
  have h : (V.componentGenericPoint x).1 ∈ Set.range V.fromSpecGenericFunctions := by
    have hc := congr($(SpecMap_eval_fromSpecGenericFunctions (V.componentGenericPoint x))
      (IsLocalRing.closedPoint (V.presheaf.stalk (V.componentGenericPoint x).1)))
    exact ⟨_, hc.trans fromSpecStalk_closedPoint⟩
  exact closure_mono (Set.singleton_subset_iff.2 h)
    (specializes_iff_mem_closure.1 (V.componentGenericPoint_specializes x))

/-- The points of the spectrum of the ring of rational functions lie over the generic points. -/
theorem fromSpecGenericFunctions_mem_genericPoints (p : Spec (.of V.GenericFunctions)) :
    V.fromSpecGenericFunctions p ∈ genericPoints V := by
  obtain ⟨q, rfl⟩ := (sigmaSpec fun η : genericPoints V ↦ V.presheaf.stalk η.1).surjective p
  obtain ⟨⟨η, y⟩, rfl⟩ := (sigmaMk fun η : genericPoints V ↦
    Spec (V.presheaf.stalk η.1)).surjective q
  rw [sigmaMk_mk]
  have h : V.fromSpecGenericFunctions (sigmaSpec (fun η : genericPoints V ↦
      V.presheaf.stalk η.1) (Sigma.ι (fun η : genericPoints V ↦
        Spec (V.presheaf.stalk η.1)) η y)) = V.fromSpecStalk η.1 y := by
    have h₁ := SpecMap_eval_fromSpecGenericFunctions η
    rw [← ι_sigmaSpec (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η] at h₁
    exact congr($h₁ y)
  rw [h]
  have hy : V.fromSpecStalk η.1 y ⤳ η.1 := by
    have := Set.mem_range_self (f := V.fromSpecStalk η.1) y
    rwa [range_fromSpecStalk] at this
  have he : V.fromSpecStalk η.1 y = η.1 :=
    forall_specializes_eq_of_mem_genericPoints η.2 _ hy
  rw [he]
  exact η.2

/-- The elements of a commutative ring as sections over an open subscheme of its spectrum. -/
private noncomputable def toSectionsSpec (R : CommRingCat.{u}) (O : (Spec R).Opens) :
    R ⟶ Γ(Spec R, O) :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op

private theorem isIso_toSectionsSpec {R : CommRingCat.{u}} {O : (Spec R).Opens} (hO : O = ⊤) :
    IsIso (toSectionsSpec R O) := by
  subst hO
  have : (homOfLE le_top : (⊤ : (Spec R).Opens) ⟶ ⊤) = 𝟙 _ := rfl
  rw [toSectionsSpec, this]
  infer_instance

private theorem toSectionsSpec_app {R S : CommRingCat.{u}} (f : R ⟶ S) (O : (Spec R).Opens) :
    toSectionsSpec R O ≫ (Spec.map f).app O = f ≫ toSectionsSpec S (Spec.map f ⁻¹ᵁ O) := by
  simp only [toSectionsSpec, Category.assoc, Scheme.Hom.naturality,
    Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

omit [Finite (genericPoints V)] in
private theorem preimage_eq_top_of_eq_fromSpecStalk {x : V} {f : Spec (V.presheaf.stalk x) ⟶ V}
    (hf : f = V.fromSpecStalk x) {U : V.Opens} (hx : x ∈ U) : f ⁻¹ᵁ U = ⊤ := by
  subst hf
  refine Opens.ext (Set.eq_univ_of_forall fun p ↦ ?_)
  have := Set.mem_range_self (f := V.fromSpecStalk x) p
  rw [range_fromSpecStalk] at this
  exact this.mem_open U.isOpen hx

omit [Finite (genericPoints V)] in
private theorem app_eq_of_eq_fromSpecStalk {x : V} {f : Spec (V.presheaf.stalk x) ⟶ V}
    (hf : f = V.fromSpecStalk x) {U : V.Opens} (hx : x ∈ U) :
    f.app U = V.presheaf.germ U x hx ≫ toSectionsSpec (V.presheaf.stalk x) (f ⁻¹ᵁ U) := by
  subst hf
  exact fromSpecStalk_app hx

private theorem fromSpecGenericFunctions_app {j : Spec (.of V.GenericFunctions) ⟶ V}
    (hj : j = V.fromSpecGenericFunctions) {U : V.Opens} (hU : ∀ η : genericPoints V, η.1 ∈ U) :
    j.app U = CommRingCat.ofHom (RingHom.pi fun η : genericPoints V ↦
      (V.presheaf.germ U η.1 (hU η)).hom) ≫
        toSectionsSpec (.of V.GenericFunctions) (j ⁻¹ᵁ U) := by
  have hr : IsIso (toSectionsSpec (.of V.GenericFunctions) (j ⁻¹ᵁ U)) :=
    isIso_toSectionsSpec (Opens.ext (Set.eq_univ_of_forall fun p ↦
      hU ⟨_, hj ▸ fromSpecGenericFunctions_mem_genericPoints p⟩))
  rw [← IsIso.comp_inv_eq]
  refine CommRingCat.hom_ext (RingHom.ext fun s ↦ funext fun η ↦ ?_)
  let e : Spec (V.presheaf.stalk η.1) ⟶ Spec (.of V.GenericFunctions) := Spec.map
    (CommRingCat.ofHom (Pi.evalRingHom (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η))
  have he : e ≫ j = V.fromSpecStalk η.1 := hj ▸ SpecMap_eval_fromSpecGenericFunctions η
  have := isIso_toSectionsSpec (R := V.presheaf.stalk η.1) (O := e ⁻¹ᵁ j ⁻¹ᵁ U)
    (preimage_eq_top_of_eq_fromSpecStalk he (hU η))
  refine (ConcreteCategory.bijective_of_isIso
    (toSectionsSpec (V.presheaf.stalk η.1) (e ⁻¹ᵁ j ⁻¹ᵁ U))).1 ?_
  have h₁ : j.app U ≫ e.app _ = _ := app_eq_of_eq_fromSpecStalk he (hU η)
  have h₂ : (j.app U ≫ inv (toSectionsSpec (.of V.GenericFunctions) (j ⁻¹ᵁ U))) ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η) ≫
        toSectionsSpec (V.presheaf.stalk η.1) (e ⁻¹ᵁ j ⁻¹ᵁ U) = j.app U ≫ e.app _ := by
    refine (congrArg (_ ≫ ·) (toSectionsSpec_app _ (j ⁻¹ᵁ U)).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (IsIso.inv_hom_id_assoc _ _))
  exact congr($(h₂.trans h₁) s)

end

variable {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] (g : V ⟶ W)
  (hg : Set.MapsTo g (genericPoints V) (genericPoints W))

/-- **Over an affine open subset the coordinate ring is the integral closure.**  Let `V` be a normal
scheme and `n : X ⟶ V` be an integral morphism from a reduced scheme such that the morphism from the
spectrum of the rational functions of `V` factors through a dominant morphism to `X`. Then `n` is an
isomorphism on the sections over every affine open subset which contains the generic points: a
section of `X` is a rational function on `V` which is integral over the sections of `V`, hence one
of them. -/
theorem isIso_app_normalizationDesc [Finite (genericPoints V)] [IsNormal V]
    [IsLocallyNoetherian V] {X : Scheme.{u}} [IsReduced X] {t : Spec (.of V.GenericFunctions) ⟶ X}
    [IsDominant t] [QuasiCompact t] {n : X ⟶ V} [IsIntegralHom n]
    (hn : t ≫ n = V.fromSpecGenericFunctions) {U : V.Opens} (hU : IsAffineOpen U)
    (hη : ∀ η : genericPoints V, η.1 ∈ U) : IsIso (n.app U) := by
  have : IsReduced V := isReduced_of_isNormal V
  have := isDominant_fromSpecGenericFunctions (V := V)
  have : IsDominant n := by
    have : IsDominant (t ≫ n) := hn ▸ this
    exact .of_comp t n
  have : IsSchemeTheoreticallyDominant n := .of_isDominant n
  have : IsSchemeTheoreticallyDominant t := .of_isDominant t
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨n.app_injective U, fun x ↦ ?_⟩
  have h := fromSpecGenericFunctions_app hn hη
  have hr : IsIso (toSectionsSpec (.of V.GenericFunctions) ((t ≫ n) ⁻¹ᵁ U)) := by
    exact isIso_toSectionsSpec (Opens.ext (Set.eq_univ_of_forall fun p ↦
      hη ⟨_, hn ▸ fromSpecGenericFunctions_mem_genericPoints p⟩))
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
    (toSectionsSpec (.of V.GenericFunctions) ((t ≫ n) ⁻¹ᵁ U))).2 (t.app (n ⁻¹ᵁ U) x)
  obtain ⟨s, hs⟩ := exists_section_of_isIntegralElem (U := U) z fun η hη' ↦ by
    obtain ⟨p, hp, hp0⟩ := IsIntegralHom.isIntegral_app n U hU x
    have hz₀ : p.eval₂ ((t ≫ n).app U).hom (t.app (n ⁻¹ᵁ U) x) = 0 :=
      (Polynomial.hom_eval₂ p (n.app U).hom (t.app (n ⁻¹ᵁ U)).hom x).symm.trans
        ((congrArg _ hp0).trans (map_zero _))
    have h' : ((t ≫ n).app U).hom = (toSectionsSpec (.of V.GenericFunctions)
        ((t ≫ n) ⁻¹ᵁ U)).hom.comp (RingHom.pi fun η : genericPoints V ↦
          (V.presheaf.germ U η.1 (hη η)).hom) := congr($(h).hom)
    rw [h', ← hz, ← Polynomial.hom_eval₂] at hz₀
    have hz₁ := (ConcreteCategory.bijective_of_isIso (toSectionsSpec (.of V.GenericFunctions)
      ((t ≫ n) ⁻¹ᵁ U))).1 (hz₀.trans (map_zero _).symm)
    refine ⟨p, hp, ?_⟩
    have := congr(Pi.evalRingHom (fun η : genericPoints V ↦ V.presheaf.stalk η.1) η $hz₁)
    rwa [Polynomial.hom_eval₂, map_zero] at this
  refine ⟨s, t.app_injective _ (.trans ?_ hz)⟩
  refine (ConcreteCategory.congr_hom h s).trans ?_
  exact congrArg (toSectionsSpec (.of V.GenericFunctions) ((t ≫ n) ⁻¹ᵁ U)).hom
    (funext fun η ↦ hs η (hη η))

/-- A finite morphism `g : V ⟶ W` from a normal scheme which maps generic points to generic points
is the normalization of `W` in the ring of rational functions of `V`.  For an integral scheme `V`
this is the last claim of [Lan26m, Lemma 9.16 (1)]:
`AlgebraicGeometry.Scheme.exists_iso_normalizationIn_dominantFunctionFieldMap`. -/
theorem exists_iso_normalizationIn [IsNoetherian W] [IsNormal V] [IsFinite g] :
    ∃ e : V ≅ normalizationIn (g.functionFieldPullback hg), e.hom ≫ fromNormalizationIn _ = g := by
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian V := ⟨⟩
  have : Finite (genericPoints V) :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have := isReduced_genericFunctions V
  let n := (specOfFunctionField (g.functionFieldPullback hg)).normalizationDesc
    V.fromSpecGenericFunctions g (fromSpecGenericFunctions_comp g hg).symm
  have hn : IsIso n := by
    have hc : ⨆ U : {U : W.affineOpens // genericPoint W ∈ U.1}, g ⁻¹ᵁ U.1.1 = ⊤ := by
      refine Opens.ext (Set.eq_univ_of_forall fun v ↦ ?_)
      obtain ⟨_, ⟨U, hU, rfl⟩, hv, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (g v)) isOpen_univ
      exact Opens.mem_iSup.2 ⟨⟨⟨U, hU⟩, ((genericPoint_spec W).mem_open_set_iff U.isOpen).2
        ⟨_, trivial, hv⟩⟩, hv⟩
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms _) _ hc).2 fun U ↦ ?_
    refine (isIso_morphismRestrict_iff_isIso_app n (U.1.2.preimage g)).2 ?_
    exact isIso_app_normalizationDesc (t := toNormalizationIn _)
      (Scheme.Hom.toNormalization_normalizationDesc ..) (U.1.2.preimage g) fun η ↦ by
        have h : g η.1 = genericPoint W := by simpa [genericPoints_eq_singleton] using hg η.2
        exact show g η.1 ∈ U.1.1 from h.symm ▸ U.2
  exact ⟨(asIso n).symm, (IsIso.inv_comp_eq n).2 (Scheme.Hom.normalizationDesc_comp ..).symm⟩

end AlgebraicGeometry.Scheme
