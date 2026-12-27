/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
public import FourierMukai.Tags.Attribute
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.FunctionField
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.GenericFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange
import StacksFrontier.Topology.Sober.Generization

/-!
# Finite covers by integral normal schemes and the components of a normalization

Let `W` be an integral scheme with function field `K`.  A finite dominant morphism from an integral
normal scheme to `W` is the normalization of `W` in the function field of its source.  Therefore,
the connected components of the normalization of `W` in a product of fields are the normalizations
of `W` in these fields.

## Main results

* `AlgebraicGeometry.Scheme.specOfFunctionField_comp`: the morphisms from the spectrum of `L`
  attached to a dominant morphism.
* `AlgebraicGeometry.Scheme.exists_iso_normalizationIn_dominantFunctionFieldMap`: integral covers.
* `AlgebraicGeometry.Scheme.exists_iso_normalizationIn_connectedComponent`: the components.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (1).
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {W V : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] {L L' : CommRingCat.{u}}

/-- Isomorphic algebras over the function field have isomorphic normalizations. -/
theorem exists_iso_normalizationIn_of_iso (φ : W.functionField ⟶ L) (θ : L ≅ L') :
    ∃ e : normalizationIn φ ≅ normalizationIn (φ ≫ θ.hom),
      e.hom ≫ fromNormalizationIn _ = fromNormalizationIn φ := by
  have sq : Spec.map θ.inv ≫ specOfFunctionField (φ ≫ θ.hom) = specOfFunctionField φ ≫ 𝟙 W := by
    have h : (φ ≫ θ.hom) ≫ θ.inv = φ := by simp
    rw [Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ W.fromSpecStalk (genericPoint W))
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map h))
  have := Hom.isIso_normalizationMap _ _ _ _ sq
  exact ⟨asIso (Hom.normalizationMap _ _ _ _ sq),
    (Hom.normalizationMap_fromNormalization _ _ _ _ sq).trans (Category.comp_id _)⟩

/-- A homomorphism from the function field is determined by the morphism from the spectrum. -/
theorem specOfFunctionField_injective {φ ψ : W.functionField ⟶ L}
    (h : specOfFunctionField φ = specOfFunctionField ψ) : φ = ψ :=
  Spec.map_injective ((cancel_mono (W.fromSpecStalk (genericPoint W))).1 h)

/-- An isomorphism with the normalization in `L` gives one with the normalization in an isomorphic
algebra. -/
private theorem exists_iso_of_comp_eq {φ : W.functionField ⟶ L} {g : V ⟶ W}
    (e : V ≅ normalizationIn φ) (he : e.hom ≫ fromNormalizationIn φ = g) (θ : L ≅ L')
    {ψ : W.functionField ⟶ L'} (h : φ ≫ θ.hom = ψ) :
    ∃ e' : V ≅ normalizationIn ψ, e'.hom ≫ fromNormalizationIn ψ = g := by
  subst h
  obtain ⟨e', he'⟩ := exists_iso_normalizationIn_of_iso φ θ
  exact ⟨e ≪≫ e', by rw [Iso.trans_hom, Category.assoc, he', he]⟩

variable [AlgebraicGeometry.IsIntegral V]

/-- A dominant morphism of integral schemes maps the generic point to the generic point. -/
private theorem apply_genericPoint_of_isDominant (h : V ⟶ W) [hd : IsDominant h] :
    h (genericPoint V) = genericPoint W :=
  ((tfae_isDominant_of_isIntegral h).out 1 2).1 hd

/-- The morphism $\operatorname{Spec}(L) \to V \to W$ is the one given by $K \to K(V) \to L$. -/
theorem specOfFunctionField_comp (h : V ⟶ W) [IsDominant h] (ψ : V.functionField ⟶ L) :
    specOfFunctionField ψ ≫ h =
      specOfFunctionField (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ) := by
  have key : ∀ (z : W) (hz : h (genericPoint V) = z),
      Spec.map (CommRingCat.ofHom (hz ▸ h.stalkMap (genericPoint V)).hom) ≫ W.fromSpecStalk z =
        V.fromSpecStalk (genericPoint V) ≫ h := by
    rintro _ rfl
    exact SpecMap_stalkMap_fromSpecStalk h
  have hz := apply_genericPoint_of_isDominant h
  exact (Category.assoc _ _ _).trans <| (congrArg (Spec.map ψ ≫ ·) (key _ hz).symm).trans <|
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ W.fromSpecStalk (genericPoint W)) (Spec.map_comp _ ψ).symm)

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the last claim: a finite dominant morphism from an
integral normal scheme is the normalization of `W` in the function field of its source.

Source statement: "Moreover, every finite surjective morphism from a normal integral scheme to $W$
is the normalization of $W$ in the function field of its source."

A surjective morphism is dominant.  The scheme `W` need not be normal or excellent. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, finite covers)"]
theorem exists_iso_normalizationIn_dominantFunctionFieldMap [IsNoetherian W] [IsNormal V]
    (g : V ⟶ W) [IsFinite g] [IsDominant g] :
    ∃ e : V ≅ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap g)),
      e.hom ≫ fromNormalizationIn _ = g := by
  have hg : Set.MapsTo g (genericPoints V) (genericPoints W) := by
    intro η hη
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη ⊢
    exact hη ▸ apply_genericPoint_of_isDominant g
  have : Finite (genericPoints V) := by rw [genericPoints_eq_singleton]; infer_instance
  let θ : CommRingCat.of V.GenericFunctions ≅ V.functionField :=
    V.genericFunctionsEquiv.toCommRingCatIso
  obtain ⟨e, he⟩ := exists_iso_normalizationIn g hg
  refine exists_iso_of_comp_eq e he θ (specOfFunctionField_injective ?_)
  refine (congrArg (· ≫ W.fromSpecStalk (genericPoint W)) (Spec.map_comp _ _)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (Spec.map θ.hom ≫ ·)
      (fromSpecGenericFunctions_comp g hg).symm).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ g) (SpecMap_eval_fromSpecGenericFunctions
          ⟨genericPoint V, genericPoint_mem_genericPoints V⟩)).trans ?_
  refine .trans ?_ ((specOfFunctionField_comp g (𝟙 V.functionField)).trans
    (congrArg specOfFunctionField (Category.comp_id _)))
  exact congrArg (· ≫ g) (((congrArg (· ≫ V.fromSpecStalk (genericPoint V)) (Spec.map_id _)).trans
    (Category.id_comp _)).symm)

/-- A morphism which induces an isomorphism on the local rings at `p` gives an isomorphism of local
rings which is compatible with the morphisms from the spectra. -/
private theorem exists_iso_stalk {X V : Scheme.{u}} (t : X ⟶ V) (p : X) [IsIso (t.stalkMap p)]
    (v : V) (hv : t p = v) : ∃ θ : V.presheaf.stalk v ≅ X.presheaf.stalk p,
      Spec.map θ.hom ≫ V.fromSpecStalk v = X.fromSpecStalk p ≫ t := by
  subst hv
  exact ⟨asIso (t.stalkMap p), SpecMap_stalkMap_fromSpecStalk t⟩

/-- An integral open subscheme of the normalization of `W` in `L` which contains the image of a
point `p` of $\operatorname{Spec}(L)$ has the function field $L_p$. -/
private theorem exists_iso_functionField (φ : W.functionField ⟶ L) (hφ : φ.hom.Finite) (p : Spec L)
    (U : (normalizationIn φ).Opens) [AlgebraicGeometry.IsIntegral U]
    (hp : toNormalizationIn φ p ∈ U) :
    ∃ θ : U.toScheme.functionField ≅ (Spec L).presheaf.stalk p,
      specOfFunctionField θ.hom ≫ U.ι = (Spec L).fromSpecStalk p ≫ toNormalizationIn φ := by
  have hs : genericPoint U.toScheme ⤳ (⟨_, hp⟩ : U.toScheme) := genericPoint_specializes _
  have hv : U.ι (genericPoint U.toScheme) = toNormalizationIn φ p :=
    ((mem_genericPoints_iff_forall_specializes_eq _).1
      ((bijOn_toNormalizationIn φ hφ).mapsTo (Set.mem_univ p)) _
        (hs.map U.ι.continuous))
  have := isIso_stalkMap_toNormalizationIn φ hφ p
  obtain ⟨θ₁, h₁⟩ := exists_iso_stalk U.ι (genericPoint U.toScheme) _ hv
  obtain ⟨θ₂, h₂⟩ := exists_iso_stalk (toNormalizationIn φ) p _ rfl
  have h₃ : Spec.map θ₁.inv ≫ U.toScheme.fromSpecStalk (genericPoint U.toScheme) ≫ U.ι =
      (normalizationIn φ).fromSpecStalk _ := by
    rw [← h₁, ← Spec.map_comp_assoc, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  refine ⟨θ₁.symm ≪≫ θ₂, ?_⟩
  refine (Category.assoc _ _ _).trans <| (congrArg (· ≫ _) (Spec.map_comp θ₁.inv θ₂.hom)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (Spec.map θ₂.hom ≫ ·) h₃).trans h₂

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the components of `V`: there is exactly one
connected component `U` for each point `p` of $\operatorname{Spec}(L)$; it is an integral open
subscheme, it maps onto `W`, and it is the normalization of `W` in the local ring $L_p$.

Source statement: "The connected components of $V$ are the schemes $V_1, \ldots, V_e$.  For every
$i$, the scheme $V_i$ is integral with function field $L_i$, and it maps onto $W$."

If `L` is the product of the fields $L_1, \ldots, L_e$, then the local rings $L_p$ are the fields
$L_i$, and $V_i$ is the normalization of `W` in $L_i$.  The function field of $V_i$ is
`AlgebraicGeometry.Scheme.isIso_stalkMap_toNormalizationIn`. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, connected components)"]
theorem exists_iso_normalizationIn_connectedComponent [IsNoetherian W]
    (hW : IsQuasiExcellentScheme W) [_root_.IsReduced L] (φ : W.functionField ⟶ L)
    (hφ : φ.hom.Finite) :
    Function.Bijective (fun p : Spec L ↦ (ConnectedComponents.mk (toNormalizationIn φ p) :
      _root_.ConnectedComponents (normalizationIn φ))) ∧
      ∀ p : Spec L, ∃ U : (normalizationIn φ).Opens,
        (U : Set (normalizationIn φ)) = _root_.connectedComponent (toNormalizationIn φ p) ∧
          AlgebraicGeometry.IsIntegral U ∧ fromNormalizationIn φ '' U = Set.univ ∧
            ∃ e : U.toScheme ≅ normalizationIn (φ ≫ StructureSheaf.toStalk L p),
              e.hom ≫ fromNormalizationIn _ = U.ι ≫ fromNormalizationIn φ := by
  obtain ⟨hb, hU⟩ := isIntegral_connectedComponent_normalizationIn φ hφ hW
  refine ⟨hb, fun p ↦ ?_⟩
  obtain ⟨U, hUp, _, hUW⟩ := hU p
  refine ⟨U, hUp, inferInstance, hUW, ?_⟩
  have := isNormal_normalizationIn φ hφ
  have := isFinite_fromNormalizationIn φ hφ hW
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    simpa [hUp] using isClosed_connectedComponent)
  have : Surjective (U.ι ≫ fromNormalizationIn φ) := ⟨fun w ↦ by
    obtain ⟨x, hx, rfl⟩ := hUW.ge (Set.mem_univ w)
    exact ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_iso_normalizationIn_dominantFunctionFieldMap
    (U.ι ≫ fromNormalizationIn φ)
  obtain ⟨θ, hθ⟩ := exists_iso_functionField φ hφ p U (hUp.ge mem_connectedComponent)
  refine exists_iso_of_comp_eq e he θ (specOfFunctionField_injective ?_)
  refine (specOfFunctionField_comp _ θ.hom).symm.trans ?_
  rw [← Category.assoc, hθ, Category.assoc, Hom.toNormalization_fromNormalization,
    Spec.fromSpecStalk_eq']
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ W.fromSpecStalk (genericPoint W)) (Spec.map_comp _ _).symm)

end AlgebraicGeometry.Scheme
