/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.Normalization.Functorial
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.Varieties.Curve.Normalization
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Irreducible.GenericPoints

/-!
# Normalization and extension of the ground field

Let `X` be a scheme locally of finite type over a field `k` and let `K/k` be an extension of
fields.  The normalization of the base change `X_K` maps canonically to the base change of the
normalization of `X`.

The construction is the one of the source: a flat morphism carries generic points to generic
points, so it induces a morphism on the coproducts of the generic-point residue spectra, and
functoriality of relative normalization then supplies a morphism of normalizations over it.
Applying this to the projection `X_K ⟶ X`, which is flat because `Spec K ⟶ Spec k` is, and
pairing the result with the structure morphism of `X_K` gives the comparison morphism into the
fibre product.

## Main definitions

* `AlgebraicGeometry.baseChangeNormalization` is the base change to `K` of the normalization
  morphism of `X`.

## Main results

* `AlgebraicGeometry.mem_genericPoints_of_generalizingMap`: a map along which generalizations
  lift carries generic points to generic points.

## Implementation notes

Schemes over a field are represented as objects of the over category, and base change is the
pullback functor on that category.  Local finite type over a field implies local
Noetherianness, which supplies the finiteness of irreducible components of quasi-compact opens
required to normalize; this is
`AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType`.

The source deduces that the projection `X_K ⟶ X` carries generic points to generic points from
the fact that it is surjective, open and generizing.  Openness is not needed: lifting
generalizations alone gives the conclusion, and a flat morphism lifts generalizations by
`AlgebraicGeometry.Flat.generalizingMap`.  Flatness of the projection is base change from
`Spec K ⟶ Spec k`, which is flat because every module over a field is flat.

The two remaining assertions of Tag 0C3N — that the comparison is a universal homeomorphism in
general, and an isomorphism for a separable extension — are not proved here.

## References

* [Stacks Project, Tag 0C3N](https://stacks.math.columbia.edu/tag/0C3N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Generic points and lifting of generalizations -/

/-- A map along which generalizations lift carries generic points of irreducible components to
generic points of irreducible components. -/
theorem mem_genericPoints_of_generalizingMap
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T0Space S] [T0Space T]
    [QuasiSober S] [QuasiSober T] {f : S → T} (hf : GeneralizingMap f)
    {x : S} (hx : x ∈ genericPoints S) : f x ∈ genericPoints T := by
  refine (mem_genericPoints_iff_forall_specializes_eq (f x)).2 fun y hy ↦ ?_
  obtain ⟨x', hx', rfl⟩ := hf hy
  simp [(mem_genericPoints_iff_forall_specializes_eq x).1 hx x' hx']

namespace Scheme

variable {X Y : Scheme.{u}}

/-- A flat morphism of schemes carries generic points of irreducible components to generic
points of irreducible components. -/
@[ega "IV 2.3.4" "(iii), special case", sga "3 X 5.14.0" "more general"]
theorem Hom.mem_genericPoints_of_flat (f : X ⟶ Y) [Flat f]
    {x : X} (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y :=
  mem_genericPoints_of_generalizingMap (Flat.generalizingMap f) hx

end Scheme

end AlgebraicGeometry

end
