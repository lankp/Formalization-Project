/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/QuasiFiniteSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnMorphisms.Locus
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Locus
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint

/-!
# Locally quasi-finite slices at a point of fibre dimension zero

## Main definitions

* `AlgebraicGeometry.HasQuasiFiniteSlice`: there is an immersion `Z ⟶ X` through `x` such that `Z ⟶
  S` is flat, locally of finite presentation and locally quasi-finite.

## Main results

* `AlgebraicGeometry.hasQuasiFiniteSlice_of_fiberDimensionAt_eq_zero`: such an immersion exists if
  `X ⟶ S` is flat at `x` and the fibre has dimension zero there.
* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk`: at a closed point of a
  fibre, the local dimension of the fibre is the dimension of its local ring.

## References

* [Stacks Project, Tag 0570](https://stacks.math.columbia.edu/tag/0570)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- There is an immersion `i : Z ⟶ X` through `x` such that `i ≫ f` is flat, locally of finite
presentation and locally quasi-finite. -/
def HasQuasiFiniteSlice {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (z : Z), IsImmersion i ∧ i z = x ∧
    Flat (i ≫ f) ∧ LocallyOfFinitePresentation (i ≫ f) ∧ LocallyQuasiFinite (i ≫ f)

/-- Let `f` be locally of finite presentation, and flat at `x` with a fibre of dimension zero there.
Then an open neighbourhood of `x` is flat, locally of finite presentation and locally quasi-finite
over `S`. -/
theorem hasQuasiFiniteSlice_of_fiberDimensionAt_eq_zero {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (x : X) (hflat : IsFlatAt f.toLRSHom.toShHom x)
    (hdim : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = 0) :
    HasQuasiFiniteSlice f x := by
  have hqf : quasiFiniteAt f x := (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f x).mpr hdim
  let Q : X.Opens := quasiFiniteLocus f
  let F : X.Opens := ⟨{y : X | IsFlatAt f.toLRSHom.toShHom y}, isOpen_setOf_isFlatAt f⟩
  let Z : X.Opens := Q ⊓ F
  have hxZ : x ∈ Z := ⟨(mem_quasiFiniteLocus_iff f x).mpr hqf, hflat⟩
  have hqfZ : LocallyQuasiFinite (Z.ι ≫ f) := by
    rw [← X.homOfLE_ι (inf_le_left : Z ≤ Q), Category.assoc]
    infer_instance
  exact ⟨Z.toScheme, Z.ι, ⟨x, hxZ⟩, inferInstance, rfl,
    flat_of_subset_setOf_isFlatAt f Z fun y hy ↦ hy.2, inferInstance, hqfZ⟩

/-- Let `f` be locally of finite type and `x` closed in its fibre.  Then the local dimension of the
fibre at `x` is the dimension of the local ring of the fibre. -/
theorem topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X)
    (hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x)))) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) =
      ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) := by
  have hft : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  exact topologicalKrullDimAt_eq_krullDimOfRing_stalk (S.residueField (f x)) (f.fiber (f x))
    (f.fiberToSpecResidueField (f x)) (f.asFiber x) hclosed

end AlgebraicGeometry
