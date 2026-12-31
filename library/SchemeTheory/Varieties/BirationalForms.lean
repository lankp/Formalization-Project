/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.BirationalForms.Basic
public import SchemeTheory.Varieties.BirationalForms.Defs
public import SchemeTheory.Varieties.BirationalForms.FunctionField
public import SchemeTheory.Varieties.BirationalForms.Pushforward.Defs
public import SchemeTheory.Varieties.CanonicalForms
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Preliminaries.CommutativeAlgebra.DeRham.WeightComparison
import SchemeTheory.AlgebraicCurves.InseparableGenusChangeCurveDimension
import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
import SchemeTheory.PropertiesOfSchemes.NormalCodimensionOne
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.Varieties.Curve.ModificationCurve

/-!
# Canonical forms and birational morphisms

Let `g : Z' ⟶ Z` be a dominant morphism of integral schemes over a field `k`.  Pullback of forms is
a map `Ω^d_{k(Z)/k} → Ω^d_{k(Z')/k}`, and the pushforward of the canonical forms of `Z'` is the
subsheaf of the constant sheaf `Ω^d_{k(Z)/k}` on `Z` of the forms whose pullback is a canonical
form of `Z'`.
For a birational morphism, pullback is the identification of the forms of the two function fields.

## Main results

* `AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff`: for a proper birational morphism to a
  normal scheme, the test at the points of codimension one of the source for the equality of the
  canonical forms with the pushforward.
* `AlgebraicGeometry.Scheme.hasPseudoRationalSingularities_of_isRegular`: a regular variety over a
  perfect field has pseudo-rational singularities.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- The pullback of a form at the point `g y` is a form at `y`. -/
theorem pullbackForms_mem_integralForms [IsDominant g] (y : Z') :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI := algebraStalkOfField k f (g y)
    letI := algebraStalkOfField k (g ≫ f) y
    haveI := isScalarTower_algebraStalkOfField k f (g y)
    haveI := isScalarTower_algebraStalkOfField k (g ≫ f) y
    ∀ β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk (g y)) Z.functionField d,
      pullbackForms k f g d β ∈
        KaehlerDifferential.integralForms k (Z'.presheaf.stalk y) Z'.functionField d := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let := algebraStalkOfField k f (g y)
  let := algebraStalkOfField k (g ≫ f) y
  have := isScalarTower_algebraStalkOfField k f (g y)
  have := isScalarTower_algebraStalkOfField k (g ≫ f) y
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  have := isScalarTower_functionFieldMap k f g
  let : Algebra (Z.presheaf.stalk (g y)) (Z'.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
  let : Algebra (Z.presheaf.stalk (g y)) Z'.functionField :=
    (g.functionFieldMap.hom.comp (algebraMap _ Z.functionField)).toAlgebra
  have : IsScalarTower k (Z.presheaf.stalk (g y)) (Z'.presheaf.stalk y) :=
    .of_algebraMap_eq' (stalkMap_comp_algebraMap k f g y).symm
  have : IsScalarTower (Z.presheaf.stalk (g y)) Z.functionField Z'.functionField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower (Z.presheaf.stalk (g y)) (Z'.presheaf.stalk y) Z'.functionField :=
    .of_algebraMap_eq (functionFieldMap_algebraMap g y)
  have : IsScalarTower k (Z.presheaf.stalk (g y)) Z'.functionField := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (Z'.presheaf.stalk y) Z'.functionField,
      IsScalarTower.algebraMap_apply k (Z.presheaf.stalk (g y)) (Z'.presheaf.stalk y),
      ← IsScalarTower.algebraMap_apply _ (Z'.presheaf.stalk y) Z'.functionField]
  rintro _ ⟨x, rfl⟩
  exact ⟨KaehlerDifferential.mapExteriorPower k _ (Z'.presheaf.stalk y) d x,
    (KaehlerDifferential.mapExteriorPower_mapExteriorPower k _ _ Z'.functionField d x).trans
      (KaehlerDifferential.mapExteriorPower_mapExteriorPower k _ Z.functionField _ d x).symm⟩

/-- For a birational morphism, pullback identifies the forms of the function field of `Z` with those
of the function field of `Z'`. -/
theorem bijective_pullbackForms [IsDominant g] (hg : IsBirational g) :
    Function.Bijective (pullbackForms k f g d) := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  have := isScalarTower_functionFieldMap k f g
  have hsurj : Function.Surjective (algebraMap Z.functionField Z'.functionField) :=
    hg.surjective_functionFieldMap
  have : IsFractionRing Z.functionField Z'.functionField :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofBijective (Algebra.ofId Z.functionField Z'.functionField)
        ⟨g.functionFieldMap.hom.injective, hsurj⟩)
  exact ⟨KaehlerDifferential.injective_mapExteriorPower k _ _ d,
    KaehlerDifferential.surjective_mapExteriorPower k _ _ d hsurj⟩

/-- The sections over `U` of the pushforward of the canonical forms are the forms whose pullback is
a canonical form over the preimage of `U`. -/
theorem genericSection_mem_pushforwardCanonicalForms_iff [IsDominant g] (U : Z.Opens) [Nonempty U] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    ∀ β, genericSection Z _ U β ∈ (pushforwardCanonicalForms k f g d).obj (op U) ↔
      genericSection Z' _ (g ⁻¹ᵁ U) (pullbackForms k f g d β) ∈
        (canonicalForms k (g ≫ f) d).obj (op (g ⁻¹ᵁ U)) := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  intro β
  obtain ⟨y, hy⟩ := g.denseRange.exists_mem_open U.isOpen (Set.nonempty_coe_sort.mp ‹Nonempty U›)
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨y, hy⟩⟩
  rw [pushforwardCanonicalForms, canonicalForms, genericSection_mem_stalkwiseSubmodule_iff,
    genericSection_mem_stalkwiseSubmodule_iff]
  constructor
  · exact fun h y hy hyU ↦ (AddSubgroup.mem_iInf.mp (h (g y) trivial hyU)) ⟨y, rfl, hy⟩
  · intro h z _ hz
    rw [AddSubgroup.mem_iInf]
    rintro ⟨y, rfl, hy⟩
    exact h y hy hz

/-- The valuative criterion at a point `z` of codimension one of `Z`: the homomorphism from
`𝒪_{Z,z}` to `k(Z')` extends to a homomorphism from the local ring at a point `y` of `Z'` over
`z`. -/
private theorem exists_stalkHom_comp_eq [IsNormal Z] [IsLocallyNoetherian Z] [IsProper g]
    [IsDominant g] (hg : IsBirational g) (z : Z) (hz : Order.coheight z = 1) :
    ∃ (y : Z') (ψ : Z'.presheaf.stalk y ⟶ Z.presheaf.stalk z), g y = z ∧
      ψ ≫ Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes trivial) ≫
        g.functionFieldMap =
          Z'.presheaf.stalkSpecializes ((genericPoint_spec Z').specializes trivial) := by
  have : IsDiscreteValuationRing (Z.presheaf.stalk z) :=
    DCAG.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk hz
  let φ : Z.presheaf.stalk z ⟶ Z'.functionField :=
    Z.presheaf.stalkSpecializes ((genericPoint_spec Z).specializes trivial) ≫ g.functionFieldMap
  let : Algebra (Z.presheaf.stalk z) Z'.functionField := φ.hom.toAlgebra
  let e : Z.functionField ≃ₐ[Z.presheaf.stalk z] Z'.functionField :=
    .ofBijective ⟨g.functionFieldMap.hom, fun _ ↦ rfl⟩
      ⟨g.functionFieldMap.hom.injective, hg.surjective_functionFieldMap⟩
  have : IsFractionRing (Z.presheaf.stalk z) Z'.functionField :=
    IsLocalization.isLocalization_of_algEquiv _ e
  have hcomm : Z'.fromSpecStalk (genericPoint Z') ≫ g = Spec.map φ ≫ Z.fromSpecStalk z := by
    simp only [φ, Scheme.Hom.functionFieldMap, Spec.map_comp, Category.assoc,
      SpecMap_stalkSpecializes_fromSpecStalk, SpecMap_stalkMap_fromSpecStalk]
  have hval : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) g :=
    IsProper.eq_valuativeCriterion ▸ ‹IsProper g›
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := hval.1.1.1.existence
      { R := Z.presheaf.stalk z, K := Z'.functionField, i₁ := _, i₂ := _, commSq := ⟨hcomm⟩ }
  let y := l (IsLocalRing.closedPoint (Z.presheaf.stalk z))
  let ψ : Z'.presheaf.stalk y ⟶ Z.presheaf.stalk z := stalkClosedPointTo l
  have hψ : ψ ≫ φ = Z'.presheaf.stalkSpecializes ((genericPoint_spec Z').specializes trivial) := by
    refine Spec.map_injective ((cancel_mono (Z'.fromSpecStalk y)).mp ?_)
    rw [Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk]
    exact (congrArg (Spec.map φ ≫ ·) (Spec_stalkClosedPointTo_fromSpecStalk l)).trans hl₁
  have hy : g y = z := by
    have h := congr($hl₂ (IsLocalRing.closedPoint (Z.presheaf.stalk z)))
    exact h.trans (Z.fromSpecStalk_closedPoint (x := z))
  exact ⟨y, ψ, hy, hψ⟩

/-- **Lemma 4.7 (1)** (`lem:pushforward1`).

Source statement: "For every point `z` of codimension one of `Z`, there exists a point `z'` of
codimension one of `Z'` with `g(z') = z` and `𝒪_{Z',z'} = 𝒪_{Z,z}` as subrings of `k(Z)`."

Here `Z` and `Z'` are integral schemes, `Z` is normal and locally Noetherian, and the equality is
one of subrings of `k(Z')`, with which `k(Z)` is identified by `g`. -/
@[paper Lan26n "lem:pushforward" "(1)"]
theorem exists_range_algebraMap_stalk_eq [IsNormal Z] [IsLocallyNoetherian Z] [IsProper g]
    [IsDominant g] (hg : IsBirational g) (z : Z) (hz : Order.coheight z = 1) :
    ∃ y : Z', Order.coheight y = 1 ∧ g y = z ∧
      (algebraMap (Z'.presheaf.stalk y) Z'.functionField).range =
        (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)).range := by
  obtain ⟨y, ψ, hy, hψ⟩ := exists_stalkHom_comp_eq g hg z hz
  have hφ : Function.Injective
      (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)) :=
    g.functionFieldMap.hom.injective.comp (IsFractionRing.injective _ _)
  have hle : (algebraMap (Z'.presheaf.stalk y) Z'.functionField).range =
      (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)).range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨r, rfl⟩
      exact ⟨ψ r, congr($hψ r)⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨c', hc'⟩ := range_algebraMap_stalk_le_of_specializes
        (specializes_of_eq hy) ⟨c, rfl⟩
      exact ⟨g.stalkMap y c', (functionFieldMap_algebraMap g y c').symm.trans
        (congrArg g.functionFieldMap hc')⟩
  have hbij : Function.Bijective ψ.hom := by
    refine ⟨fun r r' h ↦ IsFractionRing.injective (Z'.presheaf.stalk y) Z'.functionField ?_,
      fun c ↦ ?_⟩
    · exact congr($hψ r).symm.trans ((congrArg (g.functionFieldMap.hom.comp
        (algebraMap _ Z.functionField)) h).trans congr($hψ r'))
    · obtain ⟨r, hr⟩ : g.functionFieldMap (algebraMap _ Z.functionField c) ∈
          (algebraMap (Z'.presheaf.stalk y) Z'.functionField).range :=
        hle ▸ ⟨c, rfl⟩
      exact ⟨r, hφ (congr($hψ r).trans hr)⟩
  refine ⟨y, ?_, hy, hle⟩
  have h := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective ψ.hom hbij)
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hz] at h
  exact_mod_cast h

/-- **Lemma 4.7 (2)** (`lem:pushforward2`).

Source statement: "We have `g_* ω_{Z'} ⊆ ω_Z`."

Here `ω_Z` is `canonicalForms`, as in Notation 4.6, for `Z` normal and locally of finite type over
an arbitrary field, and the inclusion of subsheaves is stated on the sections over every open
subset. -/
@[paper Lan26n "lem:pushforward" "(2)"]
theorem pushforwardCanonicalForms_le [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    ∀ U, (pushforwardCanonicalForms k f g d).obj U ≤ (canonicalForms k f d).obj U := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  have := isScalarTower_functionFieldMap k f g
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  refine obj_le_of_forall_genericSection_mem fun U _ β hβ ↦ ?_
  rw [pushforwardCanonicalForms, genericSection_mem_stalkwiseSubmodule_iff] at hβ
  rw [canonicalForms, genericSection_mem_stalkwiseSubmodule_iff]
  intro z hz hzU
  obtain ⟨y, hy, hyz, hrange⟩ := exists_range_algebraMap_stalk_eq g hg z hz
  have hβ := AddSubgroup.mem_iInf.mp (hβ z trivial hzU) ⟨y, hyz, hy⟩
  let := algebraStalkOfField k f z
  let := algebraStalkOfField k (g ≫ f) y
  have := isScalarTower_algebraStalkOfField k f z
  have := isScalarTower_algebraStalkOfField k (g ≫ f) y
  let : Algebra (Z.presheaf.stalk z) Z'.functionField :=
    (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)).toAlgebra
  have : IsScalarTower (Z.presheaf.stalk z) Z.functionField Z'.functionField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower k (Z.presheaf.stalk z) Z'.functionField := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k Z.functionField Z'.functionField,
      IsScalarTower.algebraMap_apply k (Z.presheaf.stalk z) Z.functionField,
      ← IsScalarTower.algebraMap_apply (Z.presheaf.stalk z) Z.functionField Z'.functionField]
  obtain ⟨x, hx⟩ := (KaehlerDifferential.integralForms_congr k Z'.functionField d
    (R := Z'.presheaf.stalk y) (R' := Z.presheaf.stalk z) (congrArg SetLike.coe hrange)).subset hβ
  refine ⟨x, (bijective_pullbackForms k f g d hg).1 (.trans ?_ hx)⟩
  exact KaehlerDifferential.mapExteriorPower_mapExteriorPower k (Z.presheaf.stalk z)
    Z.functionField Z'.functionField d x

/-- **Lemma 4.7 (3)** (`lem:pushforward3`).

Source statement: "We have $g_* \omega_{Z'} = \omega_Z$ if, and only if,
$\omega_{Z,g(z')} \subseteq \Omega^d_{\mathcal{O}_{Z',z'}/k}$ for every point $z'$ of codimension
one of $Z'$."

An element of the stalk `ω_{Z,z}` is a form that is a section of `ω_Z` over a neighbourhood of
`z`. -/
@[paper Lan26n "lem:pushforward" "(3)"]
theorem pushforwardCanonicalForms_eq_iff [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI (y : Z') : Algebra k (Z'.presheaf.stalk y) := algebraStalkOfField k (g ≫ f) y
    haveI (y : Z') := isScalarTower_algebraStalkOfField k (g ≫ f) y
    pushforwardCanonicalForms k f g d = canonicalForms k f d ↔
      ∀ y : Z', Order.coheight y = 1 →
        ∀ (U : Z.Opens) (β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
        g y ∈ U → genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) →
          pullbackForms k f g d β ∈
            KaehlerDifferential.integralForms k (Z'.presheaf.stalk y) Z'.functionField d := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  constructor
  · intro h y hy U β hyU hβ
    have : Nonempty U := ⟨⟨g y, hyU⟩⟩
    rw [← h, pushforwardCanonicalForms, genericSection_mem_stalkwiseSubmodule_iff] at hβ
    exact AddSubgroup.mem_iInf.mp (hβ (g y) trivial hyU) ⟨y, rfl, hy⟩
  · intro h
    refine submodule_ext_of_forall_genericSection_mem_iff fun U _ β ↦
      ⟨fun hβ ↦ pushforwardCanonicalForms_le k f g d hg _ hβ, fun hβ ↦ ?_⟩
    rw [pushforwardCanonicalForms, genericSection_mem_stalkwiseSubmodule_iff]
    intro z _ hz
    rw [AddSubgroup.mem_iInf]
    rintro ⟨y, rfl, hy⟩
    exact h y hy U β hz hβ

omit [IsIntegral Z'] in
/-- A regular integral scheme of dimension `d`, locally of finite type over a perfect field, has
pseudo-rational singularities. -/
theorem hasPseudoRationalSingularities_of_isRegular [PerfectField k] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) (hZ : IsRegular Z) :
    HasPseudoRationalSingularities k f d where
  isCohenMacaulay := isCohenMacaulay_of_isRegular hZ
  pushforwardCanonicalForms_eq Y g _ _ _ _ hg := by
    have : IsNormal Z := isNormal_of_isRegular Z hZ
    refine (pushforwardCanonicalForms_eq_iff k f g d hg).mpr fun y _ U β hy hβ ↦ ?_
    have := (((isRegular_tfae Z).out 1 2 rfl rfl).mp hZ).2 (g y)
    exact pullbackForms_mem_integralForms k f g d y β
      ((exists_genericSection_mem_canonicalForms_iff k f hd (g y) β).mp ⟨U, hy, hβ⟩)

end AlgebraicGeometry.Scheme
