/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingSheafForms

import SchemeTheory.Schemes.Modules.GenericValue

/-!
# The stalks of the dualizing sheaf of a normal proper variety

## Main results

* `DCAG.FieldKernels.exists_stalk_dualizingSheaf_addEquiv_forms`: the stalk of the dualizing
  sheaf of a normal proper variety `Z` at the generic point is `Ω^d_{k(Z)/k}`, and the elements that
  come from the stalk at a point `z` are the canonical forms near `z`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace DCAG.FieldKernels

/-- Let `Z` be a normal proper variety of dimension `d` over a perfect field.  The stalk of the
dualizing sheaf at the generic point is `Ω^d_{k(Z)/k}`, such that an element that comes from the
stalk at a point `z` is a canonical form on a neighbourhood of `z`. -/
theorem exists_stalk_dualizingSheaf_addEquiv_forms {k : Type u} [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsProper f] [IsNormal Z] {d : ℕ}
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ ι : (dualizingSheaf f).presheaf.stalk (genericPoint Z) ≃+
        ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∀ (r : Z.presheaf.stalk (genericPoint Z)) (m), ι (r • m) =
        (show Z.functionField from r) • ι m) ∧
      ∀ (z : Z) (m : (dualizingSheaf f).presheaf.stalk z), ∃ U : Z.Opens, z ∈ U ∧
        genericSection Z _ U (ι ((dualizingSheaf f).presheaf.stalkSpecializes
          (genericPoint_specializes z) m)) ∈ (canonicalForms k f d).obj (op U) := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  obtain ⟨φ, hφ⟩ := exists_dualizingSheaf_hom_genericSheaf f hd
  have himage (z : Z) (β) : β ∈ genericStalkImage φ z ↔
      ∃ U : Z.Opens, z ∈ U ∧ genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) :=
    mem_genericStalkImage_iff_of_range_eq fun U ↦ (hφ U).2
  have hsurj : Function.Surjective (genericStalkMap φ) := fun β ↦ by
    obtain ⟨m, rfl⟩ := (formStalkEquiv k f d (genericPoint Z)).surjective β
    obtain ⟨U, hU, s, rfl⟩ := (f.relativeDifferentialForms (d : ℤ)).presheaf.exists_germ_eq m
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    obtain ⟨m, hm⟩ := (mem_genericStalkImage_iff_exists_stalk φ).mp
      ((himage (genericPoint Z) _).mpr
        ⟨U, hU, genericSection_formGerm_mem_canonicalForms k f d U s⟩)
    exact ⟨_, hm⟩
  exact ⟨AddEquiv.ofBijective (genericStalkMap φ)
      ⟨injective_genericStalkMap fun U ↦ (hφ U).1, hsurj⟩,
    genericStalkMap_smul φ,
    fun z m ↦ (himage z _).mp ((mem_genericStalkImage_iff_exists_stalk φ).mpr ⟨m, rfl⟩)⟩

end DCAG.FieldKernels
