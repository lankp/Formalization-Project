/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/Normalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.HopkinsLevitzki
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme

/-!
# Irreducible components of a scheme locally of finite type over a field

Every quasi-compact open subset of a scheme locally of finite type over a field has finitely many
irreducible components. This is the condition under which the scheme has a normalization.

## Main definitions

* `AlgebraicGeometry.normalizationSchemeOverField` is the normalization of a scheme locally of
  finite type over a field.
* `AlgebraicGeometry.normalizationOverField` is its normalization morphism.

## Main results

* `AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType`: the finiteness of the set
  of irreducible components.

## References

* [Stacks Project, Section 33.27 (Normalization)](https://stacks.math.columbia.edu/tag/0BXQ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Every quasi-compact open of a scheme locally of finite type over a field has finitely many
irreducible components. See also [EGA, IV 4.4.1]. -/
theorem finite_irreducibleComponents_of_locallyOfFiniteType
    (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] :
    ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  intro U hU
  have : CompactSpace U := (isCompact_iff_compactSpace).mp (by simpa using hU)
  have : IsNoetherian U := IsNoetherian.mk
  exact finite_irreducibleComponents_of_isNoetherian (X := U)

/-- The normalization scheme of a scheme locally of finite type over a field. -/
public noncomputable abbrev normalizationSchemeOverField
    (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] : Scheme.{u} :=
  X.normalizationScheme (finite_irreducibleComponents_of_locallyOfFiniteType k p)

/-- The normalization morphism of a scheme locally of finite type over a field. -/
public noncomputable abbrev normalizationOverField
    (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] : normalizationSchemeOverField k p ⟶ X :=
  X.normalization (finite_irreducibleComponents_of_locallyOfFiniteType k p)

end AlgebraicGeometry
