/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/NonFlatLocusFibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.Varieties.Defs.Dimension.Formula
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# The dimension of the non-flat locus in the fibres

Let `f : X ⟶ S` be a morphism of schemes locally of finite type, let `F` be a quasi-coherent
`𝒪_X`-module of finite type and let `n` be a natural number. The closed subset of the fibre
`X_s` of points where `F` is not flat over `S` has dimension less than `n` for every point `s`
of `S` if and only if `trdeg_{κ(f x)} κ(x) < n` for every point `x` of `X` at which `F` is not
flat over `S`; and this condition is preserved by an arbitrary base change.

The equivalence is proved fibre by fibre. A fibre of a morphism locally of finite type is
locally of finite type over the residue field of the base point, the dimension of a closed
subset of such a scheme is the supremum of the transcendence degrees of the residue fields at
the generic points of its irreducible components, and the dimension at any of its points is at
least the transcendence degree there. Stability under base change holds because the
transcendence degree of the residue field extension can only drop under base change, while
non-flatness at a point of the base-changed family forces non-flatness at its image.

## Main results

* `AlgebraicGeometry.toENat_trdeg_eq_topologicalKrullDim_fiber`: at the generic point of a fibre
  it is that dimension.

## Implementation notes

The non-flat locus in a fibre is the complement of the flat locus of
`AlgebraicGeometry.isOpen_isFlatOverAt_fiber_of_locallyOfFiniteType` (Stacks 05M9), a set of
points of the scheme-theoretic fibre `AlgebraicGeometry.Scheme.Hom.fiber`; its dimension is the
dimension of that set as a subspace. A closed subset is given the reduced induced structure
`AlgebraicGeometry.Scheme.IdealSheafData.subscheme` of its vanishing ideal sheaf, whose
underlying space is the subset itself, so the dimension theory of schemes locally of finite type
over a field applies to it.

Transcendence degree is cardinal-valued while dimensions take values in `WithBot ℕ∞`, so the two
are compared through `Cardinal.toENat`; for a natural number `n` this loses nothing, since an
infinite transcendence degree is not less than `n` on either side. The residue field of a fibre
carries two algebra structures over the residue field of the base point, one coming from the
structure morphism of the fibre to the spectrum of that field and one from the residue field map
of the morphism; the transcendence degrees they define agree, which is read off here from the
two dimension formulas for a fibre at a point.

Base-change stability is stated for the fibrewise dimension condition; by the dimension
criterion applied to both families it is equally the stability of the pointwise transcendence
degree condition.

## References

* [Stacks Project, Tag 0CWF](https://stacks.math.columbia.edu/tag/0CWF)
* [Stacks Project, Tag 05M9](https://stacks.math.columbia.edu/tag/05M9)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The residue field of a fibre at the point through `x` has the same transcendence degree over
the residue field of `f x`, computed through the structure morphism of the fibre, as the residue
field of `x` has through the residue field map of `f`. -/
private lemma toENat_trdeg_fiber_asFiber_eq {X S : Scheme.{u}} (f : X ⟶ S)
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
  have h1 : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      (Cardinal.toENat (Algebra.trdeg (S.residueField (f x))
          ((f.fiber (f x)).residueField (f.asFiber x))) : WithBot ℕ∞) +
        ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk (S.residueField (f x)) (f.fiber (f x))
      (f.fiberToSpecResidueField (f x)) (f.asFiber x)
  have h2 : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) +
        (Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) :
          WithBot ℕ∞) :=
    topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f x
  exact add_right_cancel_of_ne_top_of_ne_bot
    (c := ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x))) ringKrullDim_ne_top
    (ringKrullDim_eq_bot_iff_subsingleton.not.mpr (not_subsingleton _))
    (h1.symm.trans (h2.trans (add_comm _ _)))

/-- At a point which is generic in the fibre through it, the transcendence degree of the residue
field over the residue field of its image is the dimension of that fibre. -/
@[ega "IV 10.6.1" "more general"]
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

end
