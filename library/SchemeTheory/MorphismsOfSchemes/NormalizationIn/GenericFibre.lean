/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.Attribute
import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeGenericPoints
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# The generic points of the normalization in an algebra over the function field

Let `W` be an integral scheme with function field `K`, let `L` be a finite `K`-algebra and `V` be
the normalization of `W` in `L`.  The ring `L` is a localization of the coordinate rings of `V`.
Therefore, the generic points of `V` are the points of $\operatorname{Spec}(L)$, with the same local
rings.

## Main results

* `AlgebraicGeometry.Scheme.isLocalization_integralClosure`: `L` is a localization of the integral
  closure in `L` of the coordinate ring of an affine open subscheme of `W`.
* `AlgebraicGeometry.Scheme.bijOn_toNormalizationIn`: the generic points of `V`.
* `AlgebraicGeometry.Scheme.isIso_stalkMap_toNormalizationIn`: the local rings of `V` at them.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (1).
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

/-- Let `A` be a commutative ring with fraction field `K` and `E` be an integral `K`-algebra.  Then
`E` is the localization of the integral closure of `A` in `E` at the nonzero elements of `A`.  For a
field `E` this is Mathlib's `IsIntegralClosure.isLocalization`. -/
theorem integralClosure.isLocalization_of_isIntegral (A K E : Type*) [CommRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing E] [Algebra K E] [Algebra A E]
    [IsScalarTower A K E] [Algebra.IsIntegral K E] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A E) (nonZeroDivisors A)) E := by
  refine ⟨?_, fun z ↦ ?_, fun {x y} h ↦ ⟨1, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K E]
    exact (IsLocalization.map_units K ⟨x, hx⟩).map _
  · obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (nonZeroDivisors A) z (Algebra.IsIntegral.isIntegral (R := K) z)
    refine ⟨⟨⟨m • z, hm⟩, _, m, m.2, rfl⟩, ?_⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact (mul_comm _ _).trans (Algebra.smul_def (m : A) z).symm
  · rw [Subtype.ext h]

namespace AlgebraicGeometry.Scheme

/-- Let `X` be an affine scheme and `f : X ⟶ Y` be a morphism with image in an affine open subscheme
`U` of `Y`.  If the ring of functions of `X` is a localization of the integral closure of
$\Gamma(U, \mathcal{O}_Y)$ in it, then the morphism from `X` to the normalization of `Y` in `X` is a
flat preimmersion. -/
theorem Hom.isPreimmersion_and_flat_toNormalization {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {U : Y.Opens} (hU : IsAffineOpen U) (hf : f ⁻¹ᵁ U = ⊤)
    (M : letI := (f.app U).hom.toAlgebra; Submonoid (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)))
    (hM : letI := (f.app U).hom.toAlgebra; IsLocalization M Γ(X, f ⁻¹ᵁ U)) :
    IsPreimmersion f.toNormalization ∧ Flat f.toNormalization := by
  let := (f.app U).hom.toAlgebra
  have hι : IsIso (f ⁻¹ᵁ U).ι := by
    rw [hf]
    exact X.topIso.isIso_hom
  have hS : IsIso (f ⁻¹ᵁ U).toSpecΓ := by
    have hA : IsAffineOpen (f ⁻¹ᵁ U) := hf ▸ isAffineOpen_top _
    exact hA.isoSpec_hom ▸ inferInstance
  have hq : IsPreimmersion (Spec.map (CommRingCat.ofHom
      (algebraMap (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) Γ(X, f ⁻¹ᵁ U)))) :=
    IsPreimmersion.of_isLocalization M
  have hf : Flat (Spec.map (CommRingCat.ofHom
      (algebraMap (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) Γ(X, f ⁻¹ᵁ U)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _ M
  obtain ⟨c, _, h⟩ : ∃ c : Spec (.of (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) ⟶ f.normalization,
      IsOpenImmersion c ∧ f.toNormalization = inv (f ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ U).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) Γ(X, f ⁻¹ᵁ U))) ≫ c :=
    ⟨f.normalizationOpenCover.f ⟨U, hU⟩, f.normalizationOpenCover.map_prop _,
      (IsIso.eq_inv_comp _).2 (f.ι_toNormalization ⟨U, hU⟩)⟩
  rw [h]
  exact ⟨inferInstance, inferInstance⟩

variable {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] {L : CommRingCat.{u}}
  (φ : W.functionField ⟶ L)

/-- The morphism $\operatorname{Spec}(L) \to W$ maps every point to the generic point of `W`. -/
theorem specOfFunctionField_apply (p : Spec L) : specOfFunctionField φ p = genericPoint W := by
  have h : specOfFunctionField φ p = W.fromSpecStalk (genericPoint W) (Spec.map φ p) := rfl
  let : Field W.functionField := inferInstance
  have : Subsingleton (Spec W.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum W.functionField))
  rw [h, Subsingleton.elim (Spec.map φ p) (IsLocalRing.closedPoint W.functionField),
    fromSpecStalk_closedPoint]

theorem specOfFunctionField_preimage {U : W.Opens} (hU : genericPoint W ∈ U) :
    specOfFunctionField φ ⁻¹ᵁ U = ⊤ := by
  ext p
  simpa [specOfFunctionField_apply] using hU

/-- The points of $\operatorname{Spec}(L)$ are mapped to points of the normalization over the
generic point of `W`. -/
theorem fromNormalizationIn_toNormalizationIn_apply (p : Spec L) :
    fromNormalizationIn φ (toNormalizationIn φ p) = genericPoint W := by
  rw [← specOfFunctionField_apply φ p]
  exact congr($((specOfFunctionField φ).toNormalization_fromNormalization) p)

/-- $\operatorname{Spec}(L) \to W$ is the composite of $\operatorname{Spec}(L) \to
\operatorname{Spec}(K)$ and the inclusion of the generic point. -/
theorem specOfFunctionField_eq :
    specOfFunctionField φ = Spec.map φ ≫ W.fromSpecStalk (genericPoint W) := rfl

/-- The morphism $\operatorname{Spec}(L) \to W$ on sections over an open subset with the generic
point: a section goes to the image in `L` of its germ at the generic point. -/
theorem specOfFunctionField_app {U : W.Opens} (hU : genericPoint W ∈ U) :
    (specOfFunctionField φ).app U =
      W.presheaf.germ U (genericPoint W) hU ≫ φ ≫ (Scheme.ΓSpecIso L).inv ≫
        (Spec L).presheaf.map (homOfLE le_top).op := by
  rw [specOfFunctionField_eq, Scheme.Hom.comp_app, fromSpecStalk_app hU]
  simp only [Category.assoc, Scheme.Hom.naturality, Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg (fun ψ ↦ _ ≫ _ ≫ (Spec.map φ).appTop ≫ ψ) (congrArg (Spec L).presheaf.map
    (Subsingleton.elim _ _))

/-- **`L` is a localization of the coordinate rings of the normalization of `W` in `L`**: for every
nonempty affine open subscheme $\operatorname{Spec}(B_0)$ of `W`, the ring `L` is the localization
of the integral closure of $B_0$ in `L` at the nonzero elements of $B_0$. -/
theorem isLocalization_integralClosure {U : W.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint W ∈ U) (hφ : φ.hom.Finite) :
    letI := ((specOfFunctionField φ).app U).hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid
      (integralClosure Γ(W, U) Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U)) (nonZeroDivisors Γ(W, U)))
      Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) := by
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  let := ((specOfFunctionField φ).app U).hom.toAlgebra
  let r : L ⟶ Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso L).inv ≫ (Spec L).presheaf.map (homOfLE le_top).op
  have hr : IsIso r := by
    have : IsIso ((homOfLE le_top : specOfFunctionField φ ⁻¹ᵁ U ⟶ ⊤)) :=
      ⟨homOfLE (specOfFunctionField_preimage φ hη).ge, rfl, rfl⟩
    infer_instance
  let := (φ ≫ r).hom.toAlgebra
  let : Field W.functionField := inferInstance
  have := functionField_isFractionRing_of_isAffineOpen W U hU
  have : IsScalarTower Γ(W, U) W.functionField Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) :=
    .of_algebraMap_eq' congr($(specOfFunctionField_app φ hη).hom)
  have : Module.Finite W.functionField Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) :=
    (RingHom.Finite.of_surjective r.hom (ConcreteCategory.bijective_of_isIso r).2).comp hφ
  exact integralClosure.isLocalization_of_isIntegral _ W.functionField _

/-- A finite algebra over the function field of `W` is Artinian. -/
theorem isArtinianRing_of_finite (hφ : φ.hom.Finite) : IsArtinianRing L := by
  let : Field W.functionField := inferInstance
  let := φ.hom.toAlgebra
  have : Module.Finite W.functionField L := hφ
  exact IsArtinianRing.of_finite W.functionField L

/-- The morphism from $\operatorname{Spec}(L)$ to the normalization of `W` in `L` is a flat
preimmersion. -/
theorem isPreimmersion_and_flat_toNormalizationIn (hφ : φ.hom.Finite) :
    IsPreimmersion (toNormalizationIn φ) ∧ Flat (toNormalizationIn φ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hη, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint W)) isOpen_univ
  exact Hom.isPreimmersion_and_flat_toNormalization (specOfFunctionField φ) hU
    (specOfFunctionField_preimage φ hη) _ (isLocalization_integralClosure φ hU hη hφ)

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the function fields of `V`: the local ring of the
normalization of `W` in `L` at the image of a point `p` of $\operatorname{Spec}(L)$ is the local
ring $L_p$ of $\operatorname{Spec}(L)$.

Source statement: "For every $i$, the scheme $V_i$ is integral with function field $L_i$ [...]."

If `L` is the product of the fields $L_1, \ldots, L_e$, then the local rings $L_p$ are the fields
$L_i$, and the image of `p` is the generic point of $V_i$, by
`AlgebraicGeometry.Scheme.bijOn_toNormalizationIn`. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, function fields)"]
theorem isIso_stalkMap_toNormalizationIn (hφ : φ.hom.Finite) (p : Spec L) :
    IsIso ((toNormalizationIn φ).stalkMap p) := by
  obtain ⟨_, _⟩ := isPreimmersion_and_flat_toNormalizationIn φ hφ
  let := ((toNormalizationIn φ).stalkMap p).hom.toAlgebra
  have : Module.Flat ((normalizationIn φ).presheaf.stalk (toNormalizationIn φ p))
    ((Spec L).presheaf.stalk p) := Flat.stalkMap (toNormalizationIn φ) p
  have : IsLocalHom (algebraMap ((normalizationIn φ).presheaf.stalk (toNormalizationIn φ p))
    ((Spec L).presheaf.stalk p)) :=
    inferInstanceAs (IsLocalHom ((toNormalizationIn φ).stalkMap p).hom)
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom
    (A := (normalizationIn φ).presheaf.stalk (toNormalizationIn φ p))
    (B := (Spec L).presheaf.stalk p)
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨FaithfulSMul.algebraMap_injective _ _, (toNormalizationIn φ).stalkMap_surjective p⟩

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the generic points of `V`: they are the images of
the points of $\operatorname{Spec}(L)$, each of exactly one. -/
theorem bijOn_toNormalizationIn (hφ : φ.hom.Finite) :
    Set.BijOn (toNormalizationIn φ) Set.univ (genericPoints (normalizationIn φ)) := by
  obtain ⟨_, _⟩ := isPreimmersion_and_flat_toNormalizationIn φ hφ
  have := isArtinianRing_of_finite φ hφ
  refine ⟨fun p _ ↦ mem_genericPoints_of_generalizingMap
    (Flat.generalizingMap (toNormalizationIn φ)) ?_,
    (toNormalizationIn φ).isEmbedding.injective.injOn, fun x hx ↦ ?_⟩
  · refine (mem_genericPoints_iff_forall_specializes_eq p).2 fun q hq ↦ ?_
    have : T1Space (Spec L) := inferInstanceAs (T1Space (PrimeSpectrum L))
    exact hq.eq
  · obtain ⟨y, _, _, _, rfl⟩ := exists_genericPoint_irreducibleComponent_mapping_to
      (specOfFunctionField φ) hx (isGenericPoint_closure)
    exact ⟨y, trivial, rfl⟩

end AlgebraicGeometry.Scheme
