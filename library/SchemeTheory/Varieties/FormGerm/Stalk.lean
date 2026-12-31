/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.Varieties.FormGerm.Wedge.Defs
public import SchemeTheory.Varieties.RegularForms.Defs
import SchemeTheory.MorphismsOfSchemes.DeRham.Gysin.FormRestrictionStalk
import SchemeTheory.Varieties.RegularForms

/-!
# The stalks of the sheaf of differential forms
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open DCAG.RelativeDifferentialStalkMap

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (d : ℕ)

/-- The stalk at `z` of the sheaf of differential forms `Ω^d_{Z/k}` is `Ω^d_{𝒪_{Z,z}/k}`. -/
theorem exists_formStalkEquiv (z : Z) :
    letI := algebraStalkOfField k f z
    ∃ e : (f.relativeDifferentialForms (d : ℤ)).presheaf.stalk z ≃+
        ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k],
      (∀ (r : Z.presheaf.stalk z) (s : (f.relativeDifferentialForms (d : ℤ)).presheaf.stalk z),
        e (r • s) = r • e s) ∧
      ∀ (U : Z.Opens) (hz : z ∈ U) (b : Fin d → Γ(Z, U)),
        e ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U z hz (formWedge k f d U b)) =
          exteriorPower.ιMulti _ d fun j ↦
            KaehlerDifferential.D k _ (Z.presheaf.germ U z hz (b j)) := by
  classical
  let := algebraStalkOfField k f z
  let := (f.stalkMap z).hom.toAlgebra
  let := moduleStalkRelativeDifferentialForms f z d
  obtain ⟨e, he⟩ := exists_kaehlerDifferentialStalkEquiv k f z
  let E := (relativeDifferentialFormsStalkKaehlerEquiv f z d).trans
    (Koszul.exteriorPowerLinearEquiv d e.symm)
  refine ⟨E.toAddEquiv, fun r s ↦ map_smul E r s, fun U hz b ↦ ?_⟩
  refine (congrArg (Koszul.exteriorPowerLinearEquiv d e.symm)
    (relativeDifferentialFormsStalkKaehlerEquiv_germ f z d U hz b)).trans ?_
  refine (exteriorPower.map_apply_ιMulti _ _).trans (congrArg _ (funext fun j ↦ ?_))
  exact e.symm_apply_eq.mpr (he _).symm

end AlgebraicGeometry.Scheme
