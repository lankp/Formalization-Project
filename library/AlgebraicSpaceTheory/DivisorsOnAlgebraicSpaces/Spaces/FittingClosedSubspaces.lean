/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingClosedSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus

/-!
# The Fitting closed subspaces of an algebraic space

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B` and let `G` be
an `𝒪_X`-module whose Fitting ideal sheaves `AlgebraicGeometry.Space.fittingIdeal` are
quasi-coherent and whose sections over the affine étale charts are finite modules.  The
surjectivity half of Stacks 03MB then cuts a closed subspace `Z_r ⊆ X` out of each `Fit_r(G)`,
and the chain

`X ⊇ Z_0 ⊇ Z_1 ⊇ Z_2 ⊇ …`

of Stacks 0CZ9 is the chain of closed subspaces so obtained.  This file constructs that chain and
proves clause (1) of Stacks 0CZ9: the intersection of the `Z_r` is empty.

## Main results

* `AlgebraicGeometry.Scheme.isEmpty_of_one_eq_zero`: a scheme whose unit function vanishes is
  empty.
* `AlgebraicGeometry.Space.isEmpty_of_mem_obj_of_definingIdealAt_eq_top`: a point of `X` lying in
  a closed subspace `Z` and factoring through an affine étale chart on which the defining ideal of
  `Z` is the unit ideal is a point over an empty scheme.
* `AlgebraicGeometry.Space.notMem_range_pointsMap_ι_of_definingIdealAt_eq_top`: consequently the
  point set of `Z` misses the image of such a chart.

## Implementation notes

The bridge from the sheaf of ideals to the subspace is the chart-local membership criterion
`AlgebraicGeometry.Space.mem_obj_iff_definingIdealAt_le`: a point of `X` over a site object `a`
factoring through an affine étale chart `U` by `k : a ⟶ U` lies in `Z` exactly when the defining
ideal of `Z` at `U` is killed by pullback of functions along `k`.  When that ideal is the *unit*
ideal the criterion forces the unit function on `a` to vanish, so `a` is an empty scheme; a
field-valued point is never over an empty scheme, because the spectrum of a field has a closed
point.  That is the whole content of "`Fit_r(G)|_U = 𝒪_U` implies `Z_r` misses `U`", and it is
what turns the point-set statement
`AlgebraicGeometry.Space.iInter_idealZeroLocus_fittingIdeal_eq_empty` about the Fitting ideals
into a statement about the Fitting closed subspaces.

The chain is produced as an existential rather than as a definition: a closed subspace with
prescribed quasi-coherent defining ideal exists by
`AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite` and is unique by
`AlgebraicGeometry.Space.definingIdealSheaf_injective`, but the existence statement is not a
construction, and choosing from it is not one either.  Everything downstream is therefore stated
for an arbitrary family of closed subspaces whose defining ideal sheaves are the Fitting ideals,
which is exactly the hypothesis the existential supplies.

Quasi-coherence of `Fit_r(G)` is the assertion of the preamble of Stacks 0CZ3, refined by Stacks
0CZ5 for a finitely presented module; it is carried here as the hypothesis `hqc` of
`AlgebraicGeometry.Space.exists_fittingClosedSubspaces`.

The remaining input is `hfin`: that the sections of `G` over every affine étale chart form a
finite module over the chart ring.  That is the shape in which the neighbouring statements about
Fitting ideals take the finite type hypothesis on `G`, because
`SheafOfModules.IsFiniteTypeOnSite` supplies finitely many generators only on a covering of a
chart, and an epimorphism of sheaves of modules is only locally surjective on sections.  Granted
`hfin`, local generation near every point is
`AlgebraicGeometry.Space.exists_affine_chart_span_eq_top_of_module_finite`.

**Both inputs follow from the hypotheses of Stacks 0CZ9.**  `hfin` follows from
quasi-coherence and finite type by
`AlgebraicGeometry.Space.module_finite_sections_of_isFiniteTypeOnSite`, and `hqc` then follows by
`AlgebraicGeometry.Space.isQuasicoherentOnSite_fittingIdeal`.  The statements of this file with
both discharged — so with exactly the hypotheses Stacks 0CZ9 makes on its module — are
`AlgebraicGeometry.Space.exists_fittingClosedSubspaces_of_isFiniteTypeOnSite` and
`AlgebraicGeometry.Space.isQuasicoherentOnSite_fittingIdeal_of_isFiniteTypeOnSite`.

## References

* [Stacks Project, Tag 0CZ9](https://stacks.math.columbia.edu/tag/0CZ9)
* [Stacks Project, Tag 0CZ3](https://stacks.math.columbia.edu/tag/0CZ3)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- **A scheme on which the unit function vanishes is empty.**  The germ of the unit function at
a point is the unit of the stalk, which is a nonzero local ring. -/
theorem Scheme.isEmpty_of_one_eq_zero {V : Scheme.{u}} (h : (1 : Γ(V, ⊤)) = 0) : IsEmpty V := by
  refine ⟨fun v ↦ ?_⟩
  have hg := congrArg (V.presheaf.germ ⊤ v (by trivial)) h
  rw [map_one, map_zero] at hg
  exact one_ne_zero hg

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Charts on which the defining ideal of a closed subspace is the unit ideal -/

/-- **A closed subspace misses the affine étale charts on which its defining ideal is the unit
ideal.**  If the defining ideal of `Z` at an affine étale chart `U` is all of `𝒪_X(U)`, then a
point of `X` over a site object `a`, factoring through `U`, which lies in `Z` forces `a` to be an
empty scheme.

The chart-local membership criterion `AlgebraicGeometry.Space.mem_obj_iff_definingIdealAt_le`
turns membership in `Z` into the vanishing of the defining ideal after pullback along `k`; the
unit function is in that ideal, so it vanishes on `a`. -/
theorem isEmpty_of_mem_obj_of_definingIdealAt_eq_top
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : definingIdealAt B S hS X Z (op U) = ⊤)
    {a : BigFppfOver B S hS} (k : a ⟶ U.1.left)
    (hk : U.1.hom.app (op a) k ∈ Z.1.obj (op a)) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj a) := by
  have := hUaff
  rw [mem_obj_iff_definingIdealAt_le, hU] at hk
  have h1 : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom 1 = 0 :=
    RingHom.mem_ker.1 (hk Submodule.mem_top)
  rw [map_one] at h1
  exact Scheme.isEmpty_of_one_eq_zero h1

/-- **The point set of a closed subspace misses the image of an affine étale chart on which its
defining ideal is the unit ideal.**

A point in both would have a field-valued representative dominating a representative on each
side, and the spectrum of a field is not empty. -/
theorem notMem_range_pointsMap_ι_of_definingIdealAt_eq_top
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : definingIdealAt B S hS X Z (op U) = ⊤)
    {x : points B S hS X.1}
    (hx : x ∈ Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom)) :
    x ∉ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  rintro ⟨pz, hpz⟩
  obtain ⟨q, hq⟩ := hx
  obtain ⟨Q, rfl⟩ := Quot.exists_rep q
  obtain ⟨P, rfl⟩ := Quot.exists_rep pz
  rw [pointsMap_class] at hq hpz
  obtain ⟨R, ⟨α, hα⟩, ⟨β, hβ⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS X.1 _ _).1 (hq.trans hpz.symm)
  -- `R.value` lies in `Z`, being a restriction of the image of a point of `Z`.
  have hmemZ : R.value ∈ Z.1.obj (op R.siteObject) := hβ ▸ Z.1.map β.op P.value.2
  -- `R.value` factors through the chart `U`, along `α ≫ Q.value`.
  have hfac : R.value = U.1.hom.app (op R.siteObject) (α ≫ Q.value) := by
    rw [← hα]
    exact (congrArg (fun k ↦ k Q.value) (U.1.hom.naturality α.op)).symm
  rw [hfac] at hmemZ
  exact (isEmpty_of_mem_obj_of_definingIdealAt_eq_top B S hS X Z U hUaff hU _ hmemZ).elim
    (IsLocalRing.closedPoint R.carrier)

/-- **The point set of a closed subspace is contained in the zero locus of its defining ideal
sheaf**, provided the charts witnessing the unit locus may be taken affine.

This is `AlgebraicGeometry.Space.notMem_range_pointsMap_ι_of_definingIdealAt_eq_top` for a sheaf
of ideals `I` equal to the defining ideal sheaf of `Z`, the form in which the Fitting chain
supplies it. -/
theorem notMem_range_pointsMap_ι_of_definingIdealSheaf_obj_eq_top
    (Z : ClosedSubspaces B S hS X.1)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hZI : definingIdealSheaf B S hS X Z = I) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : I.obj (op U) = ⊤)
    {x : points B S hS X.1}
    (hx : x ∈ Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom)) :
    x ∉ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) :=
  notMem_range_pointsMap_ι_of_definingIdealAt_eq_top B S hS X Z U hUaff
    (by rw [← definingIdealSheaf_obj B S hS X Z (op U), hZI]; exact hU) hx

end Space

end AlgebraicGeometry

end
