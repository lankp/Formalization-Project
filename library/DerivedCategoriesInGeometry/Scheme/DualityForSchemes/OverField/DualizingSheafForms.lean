/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingSheafProper
public import SchemeTheory.Schemes.Modules.GenericSheafPushforward
public import SchemeTheory.Varieties.BirationalForms

import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ReflexiveDualizingModule
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SmoothOpen
import SchemeTheory.Divisors.Reflexive.CodimensionTwo
import SchemeTheory.Varieties.CanonicalFormsRestrict
import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage
import SchemeTheory.Varieties.Curve.ModificationCurve
import SchemeTheory.Varieties.SmoothLocusOfNormal

/-!
# The dualizing sheaf of a normal variety as a sheaf of forms

Let `Z` be a normal proper variety of dimension `d` over a perfect field `k`.  The dualizing sheaf
`ω_Z` is isomorphic to the subsheaf of canonical forms of the constant sheaf `Ω^d_{k(Z)/k}`.

## Main definitions

* `DCAG.FieldKernels.dualizingSheafIsoCanonicalForms`: a fixed isomorphism from `ω_Z` to the
  sheaf of canonical forms.
* `DCAG.FieldKernels.pushforwardDualizingSheafIso`: for a proper birational morphism
  `g : Z' ⟶ Z`, the isomorphism from the pushforward of `ω_{Z'}` to a subsheaf of `Ω^d_{k(Z)/k}`.

## Main results

* `DCAG.FieldKernels.exists_dualizingSheaf_hom_genericSheaf`: `ω_Z` is a subsheaf of the
  constant sheaf `Ω^d_{k(Z)/k}`, with image the canonical forms.
* `DCAG.FieldKernels.injective_stalkSpecializes_dualizingSheaf`: the stalks of `ω_Z` are
  submodules of the stalk at the generic point.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open DCAG.AlgebraicGeometry DCAG.AlgebraicGeometry.ReflexiveModules DCAG.Duality

-- The files of AxiomMath on the twisted inverse image use this locally small derived category.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
  [IsProper f] {d : ℕ}

omit [IsIntegral Z] in
/-- Let `Z` be proper of dimension `d` over a field and `h : V ⟶ Z` an open immersion such that `V`
is smooth of relative dimension `d` over the field.  Then the restriction to `V` of the dualizing
sheaf of `Z` is the restriction of `Ω^d_{Z/k}`. -/
theorem nonempty_pullback_relativeDualizingModule_iso (hd : topologicalKrullDim Z = d)
    {V : Scheme.{u}} (h : V ⟶ Z) [IsOpenImmersion h] [SmoothOfRelativeDimension d (h ≫ f)] :
    Nonempty ((Scheme.Modules.pullback h).obj (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) ≅
      (Scheme.Modules.pullback h).obj (f.relativeDifferentialForms (d : ℤ))) := by
  have hn : natDim Z = d := by exact_mod_cast (topologicalKrullDim_eq_natDim hd).symm.trans hd
  have : Flat f := DCAG.KunnethLowDegree.flat_of_spec_field f
  have : Limits.PreservesFiniteLimits (Scheme.Modules.pullback h) :=
    Limits.preservesFiniteLimits_of_natIso (Scheme.Modules.restrictFunctorIsoPullback h)
  have e := homologyDerivedPullbackIso h ((twistedInverseImage f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj (-(d : ℤ)) ≪≫
    (DerivedCategory.homologyFunctor V.Modules (-(d : ℤ))).mapIso
      (derivedPullbackRelativeDualizingComplexIso h f d) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso V.Modules (-(d : ℤ))).app _
  rw [← hn] at e ⊢
  exact ⟨e⟩

/-- The dualizing sheaf of a normal proper variety `Z` of dimension `d` over a perfect field is
isomorphic to the sheaf of canonical forms of `Z`. -/
theorem nonempty_dualizingSheaf_iso_canonicalForms [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) :
    Nonempty (dualizingSheaf f ≅ genericSubsheaf (canonicalForms k f d)) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, _, _, hreg, hcodim⟩ := exists_opens_smoothOfRelativeDimension_of_isNormal f hd
  obtain ⟨e₁⟩ := nonempty_dualizingSheaf_iso_relativeDualizingModule f
  obtain ⟨e₂⟩ := nonempty_pullback_relativeDualizingModule_iso f hd V.ι
  have := isIso_restrictFunctor_map_formGermHom k f hd V hreg
  have := isIso_restrictAdjunction_unit_canonicalForms k f d V fun z hz ↦ hcodim z hz.le
  let N := genericSubsheaf (canonicalForms k f d)
  let ω := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  have := isIso_restrictAdjunction_unit_of_isReflexive hcodim ω
    (isReflexive_relativeDualizingModule f)
  let e₃ := (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm.app
      (f.relativeDifferentialForms (d : ℤ)) ≪≫
    asIso ((Scheme.Modules.restrictFunctor V.ι).map (formGermHom k f d))
  exact ⟨e₁ ≪≫ asIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app ω) ≪≫
    (Scheme.Modules.pushforward V.ι).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app ω ≪≫ e₂ ≪≫ e₃) ≪≫
    (asIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app N)).symm⟩

/-- **Lemma 4.5 (2)** (`lem:canonical-sheaf2`).

Source statement: "There exists an injective $\mathcal{O}_Z$-linear map
$\omega_Z \to \Omega^d_{k(Z)/k}$ with image $\mathcal{M}$."

Here `Z` is a normal proper variety of dimension `d` over a perfect field, and `ℳ` is the subsheaf
of canonical forms. -/
@[paper Lan26n "lem:canonical-sheaf" "(2)"]
theorem exists_dualizingSheaf_hom_genericSheaf [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ φ : dualizingSheaf f ⟶ genericSheaf Z (⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
      ∀ U : Z.Opens, Function.Injective (φ.app U) ∧
        ∀ s, s ∈ Set.range (φ.app U) ↔ s ∈ (canonicalForms k f d).obj (op U) := by
  obtain ⟨e⟩ := nonempty_dualizingSheaf_iso_canonicalForms f hd
  refine ⟨e.hom ≫ genericSubsheafι _, fun U ↦ ?_⟩
  have h : Function.Bijective (e.hom.app U) := ConcreteCategory.bijective_of_isIso (e.hom.app U)
  exact ⟨(injective_genericSubsheafι_app _ U).comp h.1,
    fun s ↦ (Set.ext_iff.mp (h.2.range_comp _) s).trans
      (mem_range_genericSubsheafι_app_iff _ U s)⟩

/-- **Notation 4.6** (`not:canonical-sheaf`): a fixed isomorphism from the dualizing sheaf of a
normal proper variety `Z` of dimension `d` to the subsheaf of canonical forms of the constant sheaf
`Ω^d_{k(Z)/k}`. -/
@[paper Lan26n "not:canonical-sheaf"]
def dualizingSheafIsoCanonicalForms [PerfectField k] [IsNormal Z] (hd : topologicalKrullDim Z = d) :
    dualizingSheaf f ≅ genericSubsheaf (canonicalForms k f d) :=
  (nonempty_dualizingSheaf_iso_canonicalForms f hd).some

/-- **Notation 4.6** (`not:canonical-sheaf`), the stalks: for a point `z` of a normal proper variety
`Z` of dimension `d`, the stalk `ω_{Z,z}` is a submodule of the stalk of `ω_Z` at the generic point,
that is, the map between them is injective. -/
@[paper Lan26n "not:canonical-sheaf" "the stalks"]
theorem injective_stalkSpecializes_dualizingSheaf [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) (z : Z) :
    Function.Injective
      ((dualizingSheaf f).presheaf.stalkSpecializes (genericPoint_specializes z)) :=
  have ⟨φ, hφ⟩ := exists_dualizingSheaf_hom_genericSheaf f hd
  injective_stalkSpecializes_of_injective_app φ (fun U ↦ (hφ U).1) z

section Birational

variable {Z' : Scheme.{u}} [IsIntegral Z'] (g : Z' ⟶ Z) [IsProper g] [IsDominant g]

omit [IsProper f] [IsDominant g] in
/-- A proper birational morphism of integral schemes over a field preserves the dimension. -/
theorem topologicalKrullDim_eq_of_isProper_of_isBirational [LocallyOfFiniteType f]
    (hg : IsBirational g) (hd : topologicalKrullDim Z = d) : topologicalKrullDim Z' = d :=
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  (hg.topologicalKrullDim_eq_of_isClosedMap g.isClosedMap).trans hd

/-- **Notation 4.6** (`not:canonical-sheaf`), the pushforward: for a proper birational morphism
`g : Z' ⟶ Z` from a normal variety to a proper variety of dimension `d`, the pushforward of `ω_{Z'}`
is identified with the subsheaf of the constant sheaf `Ω^d_{k(Z)/k}` on `Z` whose sections over a
nonempty open subset `U` are the forms whose pullback is a section of `ω_{Z'}` over `g⁻¹(U)`. -/
@[paper Lan26n "not:canonical-sheaf" "the pushforward"]
theorem genericSection_mem_pushforwardCanonicalForms_iff_mem_range [PerfectField k] [IsNormal Z']
    (hg : IsBirational g) (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (pushforwardCanonicalForms k f g d).obj (op U) ↔
        genericSection Z' _ (g ⁻¹ᵁ U) (pullbackForms k f g d β) ∈
          Set.range (((dualizingSheafIsoCanonicalForms (g ≫ f)
            (topologicalKrullDim_eq_of_isProper_of_isBirational f g hg hd)).hom ≫
              genericSubsheafι _).app (g ⁻¹ᵁ U)) := by
  intro β
  let e := dualizingSheafIsoCanonicalForms (g ≫ f)
    (topologicalKrullDim_eq_of_isProper_of_isBirational f g hg hd)
  have h : Function.Bijective (e.hom.app (g ⁻¹ᵁ U)) :=
    ConcreteCategory.bijective_of_isIso (e.hom.app (g ⁻¹ᵁ U))
  rw [genericSection_mem_pushforwardCanonicalForms_iff]
  exact ((Set.ext_iff.mp (h.2.range_comp _) _).trans
    (mem_range_genericSubsheafι_app_iff _ (g ⁻¹ᵁ U) _)).symm

/-- **Notation 4.6** (`not:canonical-sheaf`), the pushforward as a module: for a proper birational
morphism `g : Z' ⟶ Z` from a normal variety to a proper variety of dimension `d`, the pushforward of
`ω_{Z'}` is isomorphic to the subsheaf `pushforwardCanonicalForms` of the constant sheaf
`Ω^d_{k(Z)/k}`, by pullback of forms and the fixed isomorphism for `Z'`. -/
@[paper Lan26n "not:canonical-sheaf" "the pushforward as a module"]
def pushforwardDualizingSheafIso [PerfectField k] [IsNormal Z'] (hg : IsBirational g)
    (hd : topologicalKrullDim Z = d) :
    (Scheme.Modules.pushforward g).obj (dualizingSheaf (g ≫ f)) ≅
      genericSubsheaf (pushforwardCanonicalForms k f g d) :=
  (Scheme.Modules.pushforward g).mapIso (dualizingSheafIsoCanonicalForms (g ≫ f)
    (topologicalKrullDim_eq_of_isProper_of_isBirational f g hg hd)) ≪≫
  (genericSubsheafPushforwardIso g (pullbackForms k f g d) (pullbackForms_smul k f g d)
    (bijective_pullbackForms k f g d hg)
    fun U _ ↦ genericSection_mem_pushforwardCanonicalForms_iff k f g d U).symm

end Birational

end DCAG.FieldKernels
