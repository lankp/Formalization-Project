/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms
public import SchemeTheory.Varieties.FormGerm.Stalk

/-!
# Germs of differential forms at the generic point

## Main definitions

* `AlgebraicGeometry.Scheme.formGerm`: the germ of a form at the generic point.
* `AlgebraicGeometry.Scheme.formStalkEquiv`: the stalk at $z$ of the sheaf of differential forms is
  $\Omega^d_{\mathcal{O}_{Z,z}/k}$.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (d : ℕ)

/-- The stalk at `z` of the sheaf of differential forms `Ω^d_{Z/k}` is `Ω^d_{𝒪_{Z,z}/k}`, by the
isomorphism sending the germ of `d b₁ ∧ ⋯ ∧ d b_d` to the same expression in the germs. -/
noncomputable def formStalkEquiv (z : Z) :
    letI := algebraStalkOfField k f z
    (f.relativeDifferentialForms (d : ℤ)).presheaf.stalk z ≃+
      ⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k] :=
  (exists_formStalkEquiv k f d z).choose

variable [IsIntegral Z]

/-- The germ at the generic point of a differential form over a nonempty open subset, as an element
of `Ω^d_{k(Z)/k}`. -/
noncomputable def formGerm (U : Z.Opens) [Nonempty U] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Γ(f.relativeDifferentialForms (d : ℤ), U) →+ ⋀[Z.functionField]^d Ω[Z.functionField⁄k] :=
  letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  (formStalkEquiv k f d (genericPoint Z)).toAddMonoidHom.comp
    ((f.relativeDifferentialForms (d : ℤ)).presheaf.germ U (genericPoint Z)
      (((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr
        (by simpa using ‹Nonempty U›))).hom

end AlgebraicGeometry.Scheme
