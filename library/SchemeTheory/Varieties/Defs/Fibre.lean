/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Fibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute

/-!
# Fibres of morphisms locally of finite type

The fibres of a morphism locally of finite type are locally of finite type over the residue fields
of their base points, hence locally Noetherian. This applies to every morphism over a field whose
source is locally of finite type over that field.

## Main results

* `AlgebraicGeometry.Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField`: the fibres of a
  morphism locally of finite type are locally of finite type over the residue fields.
* `AlgebraicGeometry.locallyOfFiniteType_fiberToSpecResidueField`: the same for a morphism over a
  field whose source is locally of finite type over that field.
* `AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFiniteType`: every fibre of a
  morphism locally of finite type is locally Noetherian.
* `AlgebraicGeometry.finite_irreducibleComponents_fiber`: a fibre of a quasi-compact morphism
  locally of finite type has finitely many irreducible components.

## References

* [Stacks Project, Tag 0B2L](https://stacks.math.columbia.edu/tag/0B2L)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The fibre at `y` of a morphism locally of finite type is locally of finite type over the
residue field of `y`. -/
@[ega "I 6.4.11" "partial"]
instance Scheme.Hom.locallyOfFiniteType_fiberToSpecResidueField {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) :
    LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField y)))

/-- Let `f : X ⟶ Y` be a morphism of schemes over a field, with `X` locally of finite type over
that field. Each fibre of `f` is locally of finite type over the residue field of its base
point. -/
@[stacks 0B2L "locally_algebraic_fibre"]
theorem locallyOfFiniteType_fiberToSpecResidueField
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType pX]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (y : Y) :
    LocallyOfFiniteType (f.fiberToSpecResidueField y) := by
  subst hf
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f pY
  infer_instance

/-- The fibres of a morphism locally of finite type are locally Noetherian. -/
theorem isLocallyNoetherian_fiber_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (y : Y) : IsLocallyNoetherian (f.fiber y) :=
  have : IsLocallyNoetherian (Spec (Y.residueField y)) :=
    isLocallyNoetherian_Spec.mpr inferInstance
  LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField y)

/-- A fibre of a quasi-compact morphism locally of finite type has finitely many irreducible
components. -/
theorem finite_irreducibleComponents_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (y : Y) :
    (irreducibleComponents (f.fiber y)).Finite :=
  have : IsLocallyNoetherian (f.fiber y) := isLocallyNoetherian_fiber_of_locallyOfFiniteType f y
  have : AlgebraicGeometry.IsNoetherian (f.fiber y) := ⟨⟩
  finite_irreducibleComponents_of_isNoetherian

end AlgebraicGeometry

end
