/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/NonFlatLocusFibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# The transcendence degree at a generic point of a fibre

## Main results

* `AlgebraicGeometry.toENat_trdeg_eq_topologicalKrullDim_fiber`: let `f : X ⟶ S` be locally of
  finite type and `x` the generic point of its fibre. The transcendence degree of `κ(x)` over
  `κ(f x)` is the dimension of the fibre.

## References

* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The residue field of the fibre through `x` at the point given by `x` has the same transcendence
degree over `κ(f x)` as `κ(x)`. -/
private theorem toENat_trdeg_fiber_asFiber_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    letI : Algebra (S.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) :=
      ((Scheme.ΓSpecIso (.of (S.residueField (f x)))).inv ≫
        (f.fiberToSpecResidueField (f x)).appTop ≫
        (f.fiber (f x)).Γevaluation (f.asFiber x)).hom.toAlgebra
    letI : Algebra (S.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg (S.residueField (f x))
        ((f.fiber (f x)).residueField (f.asFiber x))) : WithBot ℕ∞) =
      (Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) :
        WithBot ℕ∞) := by
  let : Algebra (S.residueField (f x)) ((f.fiber (f x)).residueField (f.asFiber x)) :=
    ((Scheme.ΓSpecIso (.of (S.residueField (f x)))).inv ≫
      (f.fiberToSpecResidueField (f x)).appTop ≫
      (f.fiber (f x)).Γevaluation (f.asFiber x)).hom.toAlgebra
  let : Algebra (S.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f (f x)
  have h := (topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk (S.residueField (f x))
    (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) (f.asFiber x)).symm.trans
      (topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f x)
  exact DCAG.RegularSequence.FibrewiseLocus.add_right_cancel_of_ne_bot_of_ne_top
    (c := ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
    (ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _)) ringKrullDim_ne_top
    (h.trans (add_comm _ _))

/-- Let `x` be the generic point of the fibre of `f` through `x`.  The transcendence degree of
`κ(x)` over `κ(f x)` is the dimension of the fibre.  See also [EGA, IV 10.6.1]. -/
theorem toENat_trdeg_eq_topologicalKrullDim_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (hx : IsGenericPoint (f.asFiber x) Set.univ) :
    letI : Algebra (S.residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    (Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) :
      WithBot ℕ∞) = topologicalKrullDim (f.fiber (f x)) := by
  rw [← toENat_trdeg_fiber_asFiber_eq f x, ← topologicalKrullDim_closure_singleton_eq_trdeg
    (S.residueField (f x)) (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) (f.asFiber x),
    hx.def]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ _).isHomeomorph

end AlgebraicGeometry
