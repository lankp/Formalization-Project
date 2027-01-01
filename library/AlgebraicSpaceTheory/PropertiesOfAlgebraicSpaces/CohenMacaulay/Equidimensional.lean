/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.ClosedPoints
public import Preliminaries.Topology.JacobsonSpace

/-!
# Connected Cohen–Macaulay algebraic spaces are equidimensional

Let $X$ be a decent algebraic space locally of finite type over a field, for example a finitely
presented one.  If the local rings of $X$ at the closed points all have the same dimension $e$, then
$X$ is equidimensional of dimension $e$.  This is the case if $|X|$ is connected and $X$ is
Cohen–Macaulay, because the dimension of the local ring is then locally constant on closed points.

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `dimension_eq_and_isEquidimensional`: if the dimension at all closed points is `e`, the space is
  equidimensional of dimension `e` ([Lan26k, Lemma 6.13]).
* `isEquidimensional_of_isCohenMacaulay`: a connected Cohen–Macaulay space, locally of finite type
  over a field, is equidimensional ([Lan26k, Lemma 6.14]).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Section 6.
* [Stacks] The Stacks Project, Tags 0A21, 0BA3, 0BA6 and 0BUS.

## Tags

algebraic space, Cohen–Macaulay, equidimensional, Krull dimension, closed point
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
  {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ fieldSpace hS hk σ}

/-- `X` is Cohen–Macaulay if and only if it is Cohen–Macaulay at every point. -/
theorem isCohenMacaulay_iff {X : AlgebraicSpaces B S hS} :
    IsCohenMacaulay X ↔ ∀ x : points B S hS X.1, IsCohenMacaulayAt X x :=
  Iff.rfl

/-- **Lemma 6.13** (`lem:equidimensional_closed_points`).

Source statement: "Let $X$ be a nonempty algebraic space finitely presented over a field $k$. If
there exists an integer $e$ such that $\dim_z^{\mathrm{loc}}(X) = e$ for every closed point
$z \in |X|$, then $\dim X = e$ and $X$ is equidimensional."

It holds for $X$ decent and locally of finite type over $k$.  The proof uses AxiomMath's
`AlgebraicGeometry.exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt`
(Stacks, Tag 0A21). -/
@[paper Lan26k "lem:equidimensional_closed_points"]
theorem dimension_eq_and_isEquidimensional [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) {e : ℕ∞}
    (he : ∀ z : Pts X, IsClosedPt z → localRingDimension B S hS z = e) :
    dimension B S hS X.1 X.2 = e ∧ IsEquidimensional X := by
  have h (x : Pts X) : dimensionAtPoint B S hS X.1 X.2 x = e := by
    obtain ⟨U, a, hU, ha, y, hy⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
    have hu : ChartPoint B S hS U a _ x := hy ▸ chartPoint_pointsToScheme B S hS U a y
    obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
    obtain ⟨Z, hZ, huZ, hd⟩ :=
      exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k _ g
        (schemePointsHomeomorph B S hS U y)
    obtain ⟨v, -, -, ⟨z, hz, hvz⟩, hv⟩ :=
      exists_isClosedPt_and_ringKrullDim_stalk_eq hX hf ha hZ isOpen_univ ⟨_, huZ, trivial⟩
    rw [dimensionAtPoint_eq_of_chartPoint ha hu, ← he z hz,
      localRingDimension_eq_of_chartPoint B S hS X.2 U a ha v z hvz, hv]
    exact hd.symm
  have hd : dimension B S hS X.1 X.2 = e := (iSup_congr h).trans ciSup_const
  exact ⟨hd, fun x ↦ (h x).trans hd.symm⟩

/-- A closed point of a Cohen–Macaulay algebraic space locally of finite type over a field has an
open neighborhood on whose closed points the dimension of the local ring is constant.

The proof uses that every irreducible component of an étale chart through a Cohen–Macaulay closed
point has the dimension of the local ring (Stacks, Tag 0BUS), and that the dimension at a point is
the maximum of the dimensions of the components through it (Stacks, Tag 0A21). -/
theorem exists_isOpen_forall_localRingDimension_eq (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) (hCM : IsCohenMacaulay X) {x : Pts X}
    (hx : IsClosedPt x) : ∃ V : Set (Pts X), IsOpen V ∧ x ∈ V ∧
      ∀ z ∈ V, IsClosedPt z → localRingDimension B S hS z = localRingDimension B S hS x := by
  have hN := hasEtaleLocalProperty_isLocallyNoetherian hf
  obtain ⟨U, a, hU, ha, y, rfl⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U) := {}
  let e := schemePointsHomeomorph B S hS U
  have hc (v) : ChartPoint B S hS U a (e v) (pointsMap B S hS _ a v) :=
    chartPoint_pointsToScheme B S hS U a v
  let C := {Z ∈ irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U) | e y ∉ Z}
  have hC : IsClosed (⋃₀ C) := by
    rw [Set.sUnion_eq_biUnion]
    exact (NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ ↦ hZ.1).isClosed_biUnion
      fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  refine ⟨_, AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a ha _
    (hC.isOpen_compl.preimage e.continuous), ⟨y, fun ⟨Z, hZ, hy⟩ ↦ hZ.2 hy, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩ hz
  obtain ⟨Z, hZ, hvZ, hd⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k _ g (e v)
  have hyZ : e y ∈ Z := by_contra fun h ↦ hv ⟨_, ⟨hZ, h⟩, hvZ⟩
  refine WithBot.coe_injective ?_
  rw [localRingDimension_eq_of_chartPoint B S hS X.2 U a ha _ _ (hc v),
    localRingDimension_eq_of_chartPoint B S hS X.2 U a ha _ _ (hc y),
    ← topologicalKrullDimAt_eq_krullDimOfRing_stalk k _ g _
      (isClosed_singleton_of_chartPoint hX ha (hc v) hz), ← hd]
  exact topologicalKrullDim_eq_ringKrullDim_stalk_of_isMaximalCohenMacaulay g hZ hyZ
    (isClosed_singleton_of_chartPoint hX ha (hc y) hx)
    ((isCohenMacaulayAt_iff_of_chartPoint hN ha (hc y)).1 (hCM _))

/-- **Lemma 6.14** (`lem:connected_cm_equidimensional`).

Source statement: "Let $X$ be a nonempty algebraic space finitely presented over a field $k$. If
$|X|$ is connected and $X$ is Cohen–Macaulay, then $X$ is equidimensional."

It holds for $X$ decent and locally of finite type over $k$, and for the empty space. -/
@[paper Lan26k "lem:connected_cm_equidimensional"]
theorem isEquidimensional_of_isCohenMacaulay [PreconnectedSpace (Pts X)]
    (hX : IsDecentSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hCM : IsCohenMacaulay X) : IsEquidimensional X := by
  intro x₀
  have := jacobsonSpace_pts hX hf
  have : Nonempty (Pts X) := ⟨x₀⟩
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := Pts X) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  refine (dimension_eq_and_isEquidimensional hX hf (e := localRingDimension B S hS x)
    fun z hz ↦ ?_).2 x₀
  refine JacobsonSpace.eq_of_forall_exists_isOpen (X := Pts X) (fun y hy ↦ ?_) hz hx
  obtain ⟨V, hV, hyV, h⟩ := exists_isOpen_forall_localRingDimension_eq hX hf hCM hy
  exact ⟨V, hV, hyV, fun z hz ↦ h z hz.1 hz.2⟩

end DCAG.AlgebraicSpace
