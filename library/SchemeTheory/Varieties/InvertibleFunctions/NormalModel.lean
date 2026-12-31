/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleFunctions/NormalModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.NormalProperModel.Basic
public import SchemeTheory.Varieties.InvertibleFunctions.ProperVariety

/-!
# Invertible functions on a normal open subscheme of a proper variety

Let `k` be an algebraically closed field and let `X` be a normal open subscheme of a proper variety
over `k`.  The group of invertible functions on `X` modulo `k^*` is finitely generated.

## Main results

* `AlgebraicGeometry.fg_units_quotient_of_isOpenImmersion_into_properVariety`

## References

* [Stacks Project, Tag 04L4](https://stacks.math.columbia.edu/tag/04L4)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 04L4.** Let `k` be an algebraically closed field, let `Xbar` be a proper
variety over `k` and let `X` be a normal open subscheme of `Xbar`.  The group of invertible global
functions on `X` modulo `k^*` is finitely generated. -/
@[stacks 04L4]
theorem fg_units_quotient_of_isOpenImmersion_into_properVariety
    (k : Type u) [Field k] [IsAlgClosed k] {X Xbar : Scheme.{u}}
    (f : Xbar ⟶ Spec (.of k)) [IsProperVariety k f]
    (i : X ⟶ Xbar) [IsOpenImmersion i] [IsNormal X] :
    let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ f).appTop).hom
    Group.FG (Units Γ(X, ⊤) ⧸ (Units.map φ.toMonoidHom).range) := by
  obtain ⟨Z, g, _, hnorm, j, _, hj⟩ := exists_normal_properVariety_model k f i
  rw [← hj]
  exact fg_units_quotient_of_isOpenImmersion_into_normal_properVariety k g hnorm j

end AlgebraicGeometry

end
