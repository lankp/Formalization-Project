/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/Equidimensional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Tags.StacksAttribute

/-!
# Equidimensional fibres and relative dimension

A scheme locally of finite type over a field is equidimensional of dimension `d` exactly when its
local dimension is `d` at every point: the local dimension at a point is the largest dimension of
an irreducible component through that point (Tag 0A21), so constancy of the local dimension and
equality of the dimensions of all the components determine each other.

This gives the two stability properties of the relative dimension of Tag 02NJ used when a
morphism is cut down to an open subscheme of its source or factored through an open subscheme of
its target: the fibres only get replaced by open subspaces, respectively by homeomorphic copies.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_eq_of_equidimensional` and
  `AlgebraicGeometry.equidimensional_of_topologicalKrullDimAt_eq` are the two directions of the
  comparison for a scheme locally of finite type over a field.
* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_relativeDimension`: on an open subscheme
  of constant relative dimension `d` the fibre has local dimension `d`.
* `AlgebraicGeometry.RelativeDimension.comp_isOpenImmersion` and
  `AlgebraicGeometry.RelativeDimension.of_comp_isOpenImmersion`: relative dimension is inherited
  by the restriction of the source to an open subscheme and by a factorization through an open
  subscheme of the target.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 02NJ](https://stacks.math.columbia.edu/tag/02NJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme locally of finite type over a field whose local dimension is constant is
equidimensional: at the generic point of a component the local dimension is the dimension of that
component, since no other component contains it. -/
public theorem equidimensional_of_topologicalKrullDimAt_eq (k : Type u) [Field k]
    (Z : Scheme.{u}) (q : Z ⟶ Spec (.of k)) [LocallyOfFiniteType q] {d : ℕ}
    (hd : ∀ z : Z, topologicalKrullDimAt Z z = (d : WithBot ℕ∞)) : Equidimensional Z := by
  have hcomp : ∀ W ∈ irreducibleComponents Z, topologicalKrullDim W = (d : WithBot ℕ∞) := by
    intro W hW
    have hηW : IsGenericPoint hW.1.genericPoint W :=
      hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
    have honly : ∀ V ∈ irreducibleComponents Z, hW.1.genericPoint ∈ V → V = W := by
      intro V hV hηV
      have hWV : W ⊆ V := hηW ▸ closure_minimal (Set.singleton_subset_iff.mpr hηV)
        (isClosed_of_mem_irreducibleComponents V hV)
      exact (hWV.antisymm (hW.2 hV.1 hWV)).symm
    have hlocal : topologicalKrullDimAt Z hW.1.genericPoint = topologicalKrullDim W := by
      rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k Z q hW.1.genericPoint]
      refine le_antisymm (iSup_le fun V ↦ iSup_le fun hV ↦ by rw [honly V hV.1 hV.2]) ?_
      exact le_iSup_of_le W (le_iSup_of_le ⟨hW, hηW.mem⟩ le_rfl)
    exact hlocal.symm.trans (hd _)
  exact fun C hC D hD ↦ (hcomp C hC).trans (hcomp D hD).symm

/-- The local dimension of a fibre, read at the point of the fibre determined by a point of the
source lying over its base point. -/
private theorem topologicalKrullDimAt_fiber_eq_cast {X S : Scheme.{u}} (f : X ⟶ S) {s : S}
    (w : f.fiber s) :
    topologicalKrullDimAt (f.fiber s) w =
      topologicalKrullDimAt (f.fiber (f (f.fiberι s w))) (f.asFiber (f.fiberι s w)) :=
  (Scheme.Hom.topologicalKrullDimAt_fiber_fiberι f s w).symm

/-- If `f` has relative dimension `d`, the fibre through any point `x` of the source has local
dimension `d` at `x`. -/
private theorem topologicalKrullDimAt_fiber_eq_of_relativeDimension_aux {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] {d : ℕ} (hf : RelativeDimension f d) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (d : WithBot ℕ∞) := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  obtain ⟨heq, hdim⟩ := hf (f x) ⟨f.asFiber x⟩
  exact topologicalKrullDimAt_eq_of_equidimensional (S.residueField (f x)) (f.fiber (f x))
    (f.fiberToSpecResidueField (f x)) heq hdim (f.asFiber x)

/-- Relative dimension in the sense of Tag 02NJ is inherited by the restriction of the source to
an open subscheme: the fibres of the restriction are open subspaces of the original fibres, so
their local dimensions are unchanged, and a scheme over a field with constant local dimension `d`
is equidimensional of dimension `d`. -/
public theorem RelativeDimension.comp_isOpenImmersion {U X S : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ S) [LocallyOfFiniteType f] {d : ℕ}
    (hf : RelativeDimension f d) : RelativeDimension (j ≫ f) d := by
  have : LocallyOfFiniteType (j ≫ f) := inferInstance
  intro s hs
  have hlocal : ∀ w : (j ≫ f).fiber s,
      topologicalKrullDimAt ((j ≫ f).fiber s) w = (d : WithBot ℕ∞) := by
    intro w
    set x : U := (j ≫ f).fiberι s w with hx
    rw [topologicalKrullDimAt_fiber_eq_cast (j ≫ f) w, ← hx,
      fiberDimensionAt_comp_openImmersion j f x]
    exact topologicalKrullDimAt_fiber_eq_of_relativeDimension_aux f hf (j x)
  have hFT : LocallyOfFiniteType ((j ≫ f).fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (Limits.pullback.snd (j ≫ f) (S.fromSpecResidueField s))
    infer_instance
  refine ⟨equidimensional_of_topologicalKrullDimAt_eq (S.residueField s) ((j ≫ f).fiber s)
    ((j ≫ f).fiberToSpecResidueField s) hlocal, ?_⟩
  rw [topologicalKrullDim_eq_iSup_localKrullDim]
  have hloc : ∀ w : (j ≫ f).fiber s,
      localKrullDim ((j ≫ f).fiber s) w = (d : WithBot ℕ∞) := fun w ↦ by
    rw [← topologicalKrullDimAt_eq_localKrullDim]; exact hlocal w
  simp_rw [hloc]
  have : Nonempty ((j ≫ f).fiber s) := hs
  exact iSup_const

/-- On an open subscheme over which a morphism has relative dimension `d`, the fibre has local
dimension exactly `d` at every point. -/
public theorem topologicalKrullDimAt_fiber_eq_of_relativeDimension {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] (U : X.Opens) (d : ℕ)
    (hU : RelativeDimension (U.ι ≫ f) d) (x : X) (hx : x ∈ U) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (d : WithBot ℕ∞) := by
  exact (fiberDimensionAt_comp_openImmersion U.ι f ⟨x, hx⟩).symm.trans
    (topologicalKrullDimAt_fiber_eq_of_relativeDimension_aux (U.ι ≫ f) hU ⟨x, hx⟩)

end AlgebraicGeometry

end
