/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.LocalRingDepth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import SchemeTheory.Varieties.CohenMacaulay

/-!
# Cohen–Macaulay algebraic spaces and depths at closed points

Let $X$ be a decent algebraic space locally of finite type over a field, for example a finitely
presented one.  The set of points at which $X$ is Cohen–Macaulay is open, and $X$ is Cohen–Macaulay
if and only if it is so at every closed point of $|X|$.  If $X$ is moreover quasi-compact and not
empty, then $\dim X$ is the maximum of the depths of $X$ at its closed points.

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `isCohenMacaulayAt_iff_of_chartPoint`, `isCohenMacaulayAt_iff_hasPropertyAtPoint`: being
  Cohen–Macaulay at a point is the property of the local rings of étale charts at the points over it
  ([Lan26k, Remark 6.2]).
* `isOpen_isCohenMacaulayAt`, `isCohenMacaulay_iff_forall_isClosedPt`: the Cohen–Macaulay locus is
  open, and the space is Cohen–Macaulay if it is so at its closed points ([Lan26k, Lemma 6.3]).
* `isGreatest_localRingDepth_dimension`: the dimension is the maximum of the depths at the closed
  points ([Lan26k, Lemma 6.4]).

## Implementation notes

That a local ring is Cohen–Macaulay is stated with AxiomMath's `Module.IsMaximalCohenMacaulay` for
the ring as a module over itself: its depth is its Krull dimension.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Section 6.
* [Stacks] The Stacks Project, Tags 00LK, 00RF, 04MU, 04RC, 0BA3, 0BA6 and 0BBL.

## Tags

algebraic space, Cohen–Macaulay, depth, Krull dimension, closed point
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space IsLocalRing
  TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X.1}

/-! ### Cohen–Macaulay local rings of charts -/

/-- `X` is Cohen–Macaulay at `x` if and only if the depth of its local ring at `x` is the dimension
of that local ring. -/
theorem isCohenMacaulayAt_iff (x : Pts X) :
    IsCohenMacaulayAt X x ↔ localRingDepth B S hS x = localRingDimension B S hS x :=
  Iff.rfl

/-- **Remark 6.2** (no label), first sentence.

Source statement: "By Lemma 3.3, $X$ is Cohen–Macaulay at $x$ if, and only if, $\mathcal{O}_{U,u}$
is Cohen–Macaulay for some (equivalently, every) étale germ $(U,u) \to (X,x)$ with $U$ a scheme."

This is the statement for a given étale germ, which exists for every point. -/
@[paper Lan26k "6.2" "(first sentence)"]
theorem isCohenMacaulayAt_iff_of_chartPoint
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x) :
    IsCohenMacaulayAt X x ↔ Module.IsMaximalCohenMacaulay
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  rw [isCohenMacaulayAt_iff, Module.IsMaximalCohenMacaulay,
    ← localRingDepth_eq_of_chartPoint X.2 hN ha hu,
    ← localRingDimension_eq_of_chartPoint B S hS X.2 U a ha u x hu, WithBot.coe_inj]

/-- **Remark 6.2** (no label), second sentence.

Source statement: "Thus, Definition 6.1 coincides with the notion from [Stacks, Tags 04RC and
0BBL]."

`X` is Cohen–Macaulay at `x` if and only if the local rings of the étale charts at the points above
`x` are Cohen–Macaulay. The right side is AxiomMath's `AlgebraicGeometry.Space.HasPropertyAtPoint`
([Stacks, Tag 04RC]) for this property of a germ of schemes. -/
@[paper Lan26k "6.2" "(second sentence)"]
theorem isCohenMacaulayAt_iff_hasPropertyAtPoint
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : Pts X) : IsCohenMacaulayAt X x ↔ HasPropertyAtPoint B S hS X.1 x fun Y ↦
      Module.IsMaximalCohenMacaulay (Y.scheme.presheaf.stalk Y.point)
        (Y.scheme.presheaf.stalk Y.point) := by
  constructor
  · intro h
    obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X.1 X.2 x
    exact ⟨U, a, ha, p, hp, (isCohenMacaulayAt_iff_of_chartPoint hN ha ⟨p, rfl, hp⟩).1 h⟩
  · rintro ⟨U, a, ha, p, hp, h⟩
    exact (isCohenMacaulayAt_iff_of_chartPoint hN ha ⟨p, rfl, hp⟩).2 h

/-! ### The Cohen–Macaulay locus and the depths at closed points -/

/-- The dimension of the local ring of an algebraic space at a point is at most the dimension of the
space. -/
theorem localRingDimension_le_dimension (x : Pts X) :
    localRingDimension B S hS x ≤ dimension B S hS X.1 X.2 := by
  obtain ⟨U, a, hU, ha, y, hy⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  have hu : ChartPoint B S hS U a _ x := hy ▸ chartPoint_pointsToScheme B S hS U a y
  rw [localRingDimension_eq_of_chartPoint B S hS X.2 U a ha _ x hu]
  refine le_trans ?_ (topologicalKrullDim_le_dimension ha)
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  exact le_iSup (fun u ↦ ringKrullDim
    (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) _

section Field

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ fieldSpace hS hk σ}

/-- An algebraic space locally of finite type over a field is locally Noetherian. -/
theorem hasEtaleLocalProperty_isLocallyNoetherian (hf : IsLocallyOfFiniteType B S hS f.hom) :
    HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) := by
  obtain ⟨U, a, hs, ha⟩ := X.2.exists_atlas
  obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
  exact ⟨U, a, hs, ha, LocallyOfFiniteType.isLocallyNoetherian g⟩

/-- **Lemma 6.3** (`lem:cm_closed_points`), openness.

Source statement: "Let $X$ be an algebraic space which is finitely presented over a field $k$. Then
the set of points at which $X$ is Cohen–Macaulay is open in $|X|$."

It holds for $X$ locally of finite type over $k$. -/
@[paper Lan26k "lem:cm_closed_points" "(openness)"]
theorem isOpen_isCohenMacaulayAt (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsOpen {x : Pts X | IsCohenMacaulayAt X x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨U, a, hU, ha, y, rfl⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
  have hN := hasEtaleLocalProperty_isLocallyNoetherian hf
  have h (y) := isCohenMacaulayAt_iff_of_chartPoint hN ha (chartPoint_pointsToScheme B S hS U a y)
  refine ⟨_, ?_, AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a ha _
    ((isOpen_isMaximalCohenMacaulay_stalk g).preimage (schemePointsHomeomorph B S hS U).continuous),
    ⟨y, (h y).1 hx, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (h z).2 hz

/-- **Lemma 6.3** (`lem:cm_closed_points`), closed points.

Source statement: "Let $X$ be an algebraic space which is finitely presented over a field $k$. [...]
In particular, $X$ is Cohen–Macaulay if, and only if, it is Cohen–Macaulay at every closed point of
$|X|$."

It holds for $X$ decent and locally of finite type over $k$. -/
@[paper Lan26k "lem:cm_closed_points" "(closed points)"]
theorem isCohenMacaulay_iff_forall_isClosedPt (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsCohenMacaulay X ↔ ∀ x : Pts X, IsClosedPt x → IsCohenMacaulayAt X x := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ by_contra fun hx ↦ ?_⟩
  have := jacobsonSpace_pts hX hf
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (X := Pts X) ⟨x, hx⟩
    (isOpen_isCohenMacaulayAt hf).isClosed_compl.isLocallyClosed
  exact hy (h y hyc)

/-- **Lemma 6.4** (`lem:max_closed_depth`): the dimension and the depths at closed points.

Source statement: "Let $X$ be a nonempty algebraic space which is finitely presented over a field
$k$. Then $\dim X = \max\{\operatorname{depth}_x(X) : x \in |X| \text{ closed}\}$."

It holds for $X$ decent, quasi-compact and locally of finite type over $k$.  That the maximum is
attained is part of `IsGreatest`. -/
@[paper Lan26k "lem:max_closed_depth"]
theorem isGreatest_localRingDepth_dimension [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hXc : IsQuasiCompactSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsGreatest {d : WithBot ℕ∞ | ∃ x : Pts X, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth
      B S hS x = d}
      (dimension B S hS X.1 X.2) := by
  have hN := hasEtaleLocalProperty_isLocallyNoetherian hf
  constructor
  · obtain ⟨U, a, hU, hs, ha⟩ :=
      (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXc
    replace ha := (isEtale_iff_presheaf_of_yoneda B S hS a).1 ha
    have hs := (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 U a).1 hs
    obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
    have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
      LocallyOfFiniteType.isLocallyNoetherian g
    have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U) := {}
    obtain ⟨y, -⟩ := hs (Classical.arbitrary (Pts X))
    have : Nonempty ((BigFppfOver.toScheme B S hS).obj U) := ⟨schemePointsHomeomorph B S hS U y⟩
    obtain ⟨Z, hZ, hd⟩ := NoetherianSpace.exists_mem_irreducibleComponents_topologicalKrullDim_eq
      ((BigFppfOver.toScheme B S hS).obj U)
    rw [topologicalKrullDim_eq_dimension_of_surjective ha hs] at hd
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    obtain ⟨u, ⟨hu, -⟩, -, ⟨x, hx, hux⟩, hdu⟩ :=
      exists_isClosedPt_and_ringKrullDim_stalk_eq hX hf ha hZ
        (isOpen_isMaximalCohenMacaulay_stalk g) ⟨η, hη.mem,
          Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero
            (ringKrullDim_stalk_eq_zero_of_isGenericPoint hZ hη)⟩
    refine ⟨x, hx, ?_⟩
    rw [localRingDepth_eq_of_chartPoint X.2 hN ha hux, ← hd, ← hdu]
    exact hu
  · rintro _ ⟨x, hx, rfl⟩
    exact (WithBot.coe_le_coe.2 (localRingDepth_le_localRingDimension X.2 hN x)).trans
      (localRingDimension_le_dimension x)

end Field

end DCAG.AlgebraicSpace
