/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Kaehler.RegularInHeightOne
public import SchemeTheory.Varieties.CanonicalForms

import SchemeTheory.Divisors.Norm.NonvanishingLocus

/-!
# Canonical forms on an affine open subscheme

Let `Z` be an integral scheme over a field `k`.  On an affine open subscheme `U` the canonical forms
are the forms of the function field that are regular in height one on the ring of functions of `U`.
If `Z` is locally Noetherian, they generate the canonical forms at every point of `U`.

## Main definitions

* `AlgebraicGeometry.Scheme.algebraSectionsOfField`: the `k`-algebra of the functions on `U`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.genericSection_mem_canonicalForms_iff`: the canonical forms on
  `U`.
* `AlgebraicGeometry.IsAffineOpen.exists_genericSection_mem_canonicalForms_iff_mem_span`: the
  canonical forms at a point of `U`.

## Tags

canonical module, differential form, quasi-coherent sheaf
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- The functions on an open subscheme of a scheme over a field `k` form a `k`-algebra. -/
noncomputable abbrev Scheme.algebraSectionsOfField (U : Z.Opens) : Algebra k Γ(Z, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Z.presheaf.map (homOfLE le_top).op).hom.toAlgebra

/-- The map from the functions on an open subscheme to the local ring at a point is `k`-linear. -/
theorem Scheme.isScalarTower_algebraSectionsOfField_stalk (U : Z.Opens) (z : U) :
    letI := Scheme.algebraSectionsOfField k f U
    letI := Scheme.algebraStalkOfField k f z.1
    IsScalarTower k Γ(Z, U) (Z.presheaf.stalk z.1) := by
  let := Scheme.algebraSectionsOfField k f U
  let := Scheme.algebraStalkOfField k f z.1
  have h : fieldToStalk f z.1 = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      Z.presheaf.map (homOfLE le_top).op) ≫ Z.presheaf.germ U z.1 z.2 := by
    simp only [fieldToStalk, Category.assoc, TopCat.Presheaf.germ_res]
  exact .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h)

variable [IsIntegral Z]

/-- The map from the functions on an open subscheme to the function field is `k`-linear. -/
theorem Scheme.isScalarTower_algebraSectionsOfField (U : Z.Opens) [Nonempty U] :
    letI := Scheme.algebraSectionsOfField k f U
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    IsScalarTower k Γ(Z, U) Z.functionField :=
  Scheme.isScalarTower_algebraSectionsOfField_stalk k f U ⟨genericPoint Z,
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).2 (by simpa using ‹Nonempty U›)⟩

namespace IsAffineOpen

variable {U : Z.Opens} (hU : IsAffineOpen U) [Nonempty U] (d : ℕ)

include hU

/-- On an affine open subscheme `U` the canonical forms are the forms of the function field that are
regular in height one on the ring of functions of `U`. -/
theorem genericSection_mem_canonicalForms_iff :
    letI := Scheme.algebraSectionsOfField k f U
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    haveI := Scheme.isScalarTower_algebraSectionsOfField k f U
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      Scheme.genericSection Z _ U ω ∈ (Scheme.canonicalForms k f d).obj (op U) ↔
        KaehlerDifferential.IsRegularInHeightOne k Γ(Z, U) ω := by
  let := Scheme.algebraSectionsOfField k f U
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  have := Scheme.isScalarTower_algebraSectionsOfField k f U
  let (z : Z) : Algebra k (Z.presheaf.stalk z) := Scheme.algebraStalkOfField k f z
  have (z : Z) := Scheme.isScalarTower_algebraStalkOfField k f z
  intro ω
  have key (z : U) : ω ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z.1)
      Z.functionField d ↔ ∃ s ∉ (hU.primeIdealOf z).asIdeal,
        s • ω ∈ KaehlerDifferential.integralForms k Γ(Z, U) Z.functionField d := by
    have := Scheme.isScalarTower_algebraSectionsOfField_stalk k f U z
    have : IsScalarTower Γ(Z, U) (Z.presheaf.stalk z.1) Z.functionField :=
      functionField_isScalarTower Z U z
    have := hU.isLocalization_stalk z
    exact KaehlerDifferential.mem_integralForms_iff_exists_smul_mem k Γ(Z, U)
      Z.functionField d (hU.primeIdealOf z).asIdeal.primeCompl (Z.presheaf.stalk z.1)
  have hht (z : U) : Order.coheight z.1 = (hU.primeIdealOf z).asIdeal.height := by
    have := hU.isLocalization_stalk z
    have h := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf z).asIdeal
      (Z.presheaf.stalk z.1)
    rw [ringKrullDim_stalk_eq_coheight] at h
    exact_mod_cast h
  rw [Scheme.canonicalForms, Scheme.genericSection_mem_stalkwiseSubmodule_iff]
  refine ⟨fun h q hq hq1 ↦ ?_, fun h z hz hzU ↦ ?_⟩
  · let z : U := ⟨hU.fromSpec ⟨q, hq⟩, hU.fromSpec_mem _⟩
    have hz : hU.primeIdealOf z = ⟨q, hq⟩ := hU.primeIdealOf_fromSpec _ _
    have h1 := h z.1 (by rw [Set.mem_ofPred_eq, hht, hz]; exact hq1) z.2
    simpa only [hz] using (key z).1 h1
  · exact (key ⟨z, hzU⟩).2 (h _ inferInstance (by rw [← hht]; exact hz))

omit hU in
/-- The restriction to a basic open subset is `k`-linear. -/
private theorem isScalarTower_algebraSectionsOfField_basicOpen (g : Γ(Z, U))
    [Nonempty (Z.basicOpen g)] :
    letI := Scheme.algebraSectionsOfField k f U
    letI := Scheme.algebraSectionsOfField k f (Z.basicOpen g)
    IsScalarTower k Γ(Z, U) Γ(Z, Z.basicOpen g) := by
  let := Scheme.algebraSectionsOfField k f U
  let := Scheme.algebraSectionsOfField k f (Z.basicOpen g)
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  have := Scheme.isScalarTower_algebraSectionsOfField k f U
  have := Scheme.isScalarTower_algebraSectionsOfField k f (Z.basicOpen g)
  have : IsScalarTower Γ(Z, U) Γ(Z, Z.basicOpen g) Z.functionField :=
    .of_algebraMap_eq fun s ↦ (Z.presheaf.germ_res_apply (homOfLE (Z.basicOpen_le g)) _ _ s).symm
  refine .of_algebraMap_eq fun c ↦ Z.germToFunctionField_injective (Z.basicOpen g) ?_
  change algebraMap _ Z.functionField _ = algebraMap _ Z.functionField _
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- A canonical form on a neighbourhood of a point `z` of `U` has a multiple, by a function on `U`
that is invertible at `z`, which is a canonical form on `U`. -/
private theorem exists_smul_mem_canonicalForms [IsLocallyNoetherian Z] {z : Z} (hz : z ∈ U) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    ∀ (ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k]) (W : Z.Opens), z ∈ W →
      Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W) →
        ∃ r : Γ(Z, U), IsUnit (Z.presheaf.germ U z hz r) ∧
          Scheme.genericSection Z _ U (r • ω) ∈ (Scheme.canonicalForms k f d).obj (op U) := by
  let := Scheme.algebraSectionsOfField k f U
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  have := Scheme.isScalarTower_algebraSectionsOfField k f U
  intro ω W hzW hW
  obtain ⟨g, hgW, hzg⟩ := hU.exists_basicOpen_le ⟨z, hzW⟩ hz
  have : Nonempty (Z.basicOpen g) := ⟨⟨z, hzg⟩⟩
  have : Nonempty W := ⟨⟨z, hzW⟩⟩
  let := Scheme.algebraSectionsOfField k f (Z.basicOpen g)
  have := Scheme.isScalarTower_algebraSectionsOfField k f (Z.basicOpen g)
  have h : Scheme.genericSection Z _ (Z.basicOpen g) ω ∈
      (Scheme.canonicalForms k f d).obj (op (Z.basicOpen g)) := by
    rw [Scheme.canonicalForms, Scheme.genericSection_mem_stalkwiseSubmodule_iff] at hW ⊢
    exact fun y hy hyg ↦ hW y hy (hgW hyg)
  rw [(hU.basicOpen g).genericSection_mem_canonicalForms_iff k f d] at h
  have := hU.isLocalization_basicOpen g
  have : IsScalarTower Γ(Z, U) Γ(Z, Z.basicOpen g) Z.functionField :=
    .of_algebraMap_eq fun s ↦ (Z.presheaf.germ_res_apply (homOfLE (Z.basicOpen_le g)) _ _ s).symm
  have := isScalarTower_algebraSectionsOfField_basicOpen k f g
  have : IsNoetherianRing Γ(Z, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := functionField_isFractionRing_of_isAffineOpen Z U hU
  have hg : g ≠ 0 := by
    rintro rfl
    simp at hzg
  obtain ⟨n, hn⟩ := h.exists_pow_smul hg
  exact ⟨g ^ n, map_pow (Z.presheaf.germ U z hz).hom g n ▸
    ((Z.mem_basicOpen' g ⟨z, hz⟩).1 hzg).pow n,
    (hU.genericSection_mem_canonicalForms_iff k f d _).2 hn⟩

omit hU [Nonempty U] in
/-- The elements that are canonical forms on a neighbourhood of `z` are closed under linear
combinations over the local ring at `z`. -/
private theorem exists_genericSection_mem_of_mem_span {z : Z} (hz : z ∈ U) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    ∀ ω ∈ Submodule.span (Z.presheaf.stalk z) {η : ⋀[Z.functionField]^d Ω[Z.functionField⁄k] |
        Scheme.genericSection Z _ U η ∈ (Scheme.canonicalForms k f d).obj (op U)},
      ∃ W : Z.Opens, z ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W) := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  intro ω h
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨U, hz, hx⟩
  | zero => exact ⟨U, hz, by rw [map_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, hzW, hW⟩ := hx
    obtain ⟨W', hzW', hW'⟩ := hy
    have : Nonempty W := ⟨⟨z, hzW⟩⟩
    have : Nonempty W' := ⟨⟨z, hzW'⟩⟩
    have : Nonempty (W ⊓ W' : Z.Opens) := ⟨⟨z, hzW, hzW'⟩⟩
    refine ⟨W ⊓ W', ⟨hzW, hzW'⟩, ?_⟩
    rw [Scheme.canonicalForms, Scheme.genericSection_mem_stalkwiseSubmodule_iff] at hW hW' ⊢
    exact fun y hy hyW ↦ add_mem (hW y hy hyW.1) (hW' y hy hyW.2)
  | smul r x _ hx =>
    obtain ⟨W, hzW, hW⟩ := hx
    obtain ⟨W', hzW', t, rfl⟩ := Z.presheaf.exists_germ_eq r
    have : Nonempty W := ⟨⟨z, hzW⟩⟩
    have : Nonempty W' := ⟨⟨z, hzW'⟩⟩
    have : Nonempty (W ⊓ W' : Z.Opens) := ⟨⟨z, hzW, hzW'⟩⟩
    refine ⟨W ⊓ W', ⟨hzW, hzW'⟩, ?_⟩
    rw [Scheme.canonicalForms, Scheme.genericSection_mem_stalkwiseSubmodule_iff] at hW ⊢
    intro y hy hyW
    have h := Submodule.smul_mem _ (Z.presheaf.germ W' y hyW.2 t) (hW y hy hyW.1)
    rw [← algebraMap_smul Z.functionField, Scheme.algebraMap_germ_eq_germToFunctionField] at h ⊢
    exact h

/-- The canonical forms at a point `z` of an affine open subscheme `U` are generated by the
canonical forms on `U`, as a module over the local ring at `z`. -/
theorem exists_genericSection_mem_canonicalForms_iff_mem_span [IsLocallyNoetherian Z] {z : Z}
    (hz : z ∈ U) :
    letI : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
    ∀ ω : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ W : Z.Opens, z ∈ W ∧
        Scheme.genericSection Z _ W ω ∈ (Scheme.canonicalForms k f d).obj (op W)) ↔
      ω ∈ Submodule.span (Z.presheaf.stalk z) {η : ⋀[Z.functionField]^d Ω[Z.functionField⁄k] |
        Scheme.genericSection Z _ U η ∈ (Scheme.canonicalForms k f d).obj (op U)} := by
  let : Algebra k Z.functionField := Scheme.algebraStalkOfField k f (genericPoint Z)
  refine fun ω ↦ ⟨fun ⟨W, hzW, hW⟩ ↦ ?_, exists_genericSection_mem_of_mem_span k f d hz ω⟩
  obtain ⟨r, ⟨u, hu⟩, hr⟩ := hU.exists_smul_mem_canonicalForms k f d hz ω W hzW hW
  have h : ω = (↑u⁻¹ : Z.presheaf.stalk z) • r • ω := by
    have hu' : algebraMap Γ(Z, U) Z.functionField r =
        algebraMap (Z.presheaf.stalk z) Z.functionField u :=
      ((congrArg _ hu).trans (Z.algebraMap_germ_eq_germToFunctionField hz r)).symm
    rw [← algebraMap_smul Z.functionField r ω, hu', algebraMap_smul, smul_smul, Units.inv_mul,
      one_smul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hr)

end IsAffineOpen

end AlgebraicGeometry
