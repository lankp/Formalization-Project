/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Dimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Jacobson
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.JacobsonPointSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Preliminaries.Tags.Attribute
public import Preliminaries.Topology.Sober
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# Krull dimension on étale charts of an algebraic space

Let $X$ be an algebraic space and $a \colon U \to X$ an étale morphism from a quasi-compact scheme.
If $X$ is decent, then the points of $U$ above closed points of $|X|$ are closed.  If moreover $X$
is locally of finite type over a field, then the dimension of $X$ at a closed point is the dimension
of the local ring of $U$ at a point above it, and every irreducible component $Z$ of $U$ contains,
in every open subset around its generic point, a point $u$ above a closed point of $|X|$ with
$\dim(\mathcal{O}_{U,u}) = \dim Z$.

An algebraic space that is finitely presented over a field is decent and locally of finite type
(`isDecentSpace_and_isLocallyOfFiniteType`).

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `isClosed_singleton_of_chartPoint`: a point of a quasi-compact étale chart over a closed point is
  closed in the chart ([Lan26k, Lemma 2.1]).
* `isGreatest_dimensionAtPoint_yonedaSpace`, `isEquidimensional_yonedaSpace_iff`,
  `isEquidimensional_iff_of_isDecentSpace`: for a scheme locally of finite type over a field the
  dimension at a point is the largest dimension of an irreducible component through it, and it is
  equidimensional as an algebraic space if and only if it is as a scheme; a decent space `X` is
  equidimensional if and only if the dimension of `|X|` at every point is that of `|X|` ([Lan26k,
  Remark 2.3]).
* `topologicalKrullDim_le_dimension`, `topologicalKrullDim_eq_dimension_of_surjective`,
  `isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint`,
  `exists_isClosedPt_and_ringKrullDim_stalk_eq`: the dimension of an étale chart is at most that of
  the space, with equality if the chart is surjective; over closed points the local rings of the
  chart have the dimension of the space at the point; every nonempty open subset of an irreducible
  component of the chart has a point over a closed point whose local ring has the dimension of the
  component ([Lan26k, Lemma 2.4]).

## Implementation notes

That a point `u` of a chart `a` lies above the point `x` of $|X|$ is AxiomMath's
`AlgebraicGeometry.Space.ChartPoint`.  The field is given by a morphism from $X$ to its spectrum,
the algebraic space `DCAG.AlgebraicSpace.fieldSpace` over the base.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Section 2.
* [Stacks] The Stacks Project, Tags 03K5, 04MU, 04N5, 0A21, 0A4J, 0BA3 and 0BA6.

## Tags

algebraic space, Krull dimension, étale chart, closed point, equidimensional
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space TopologicalSpace

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X.1}

/-- `X` is equidimensional if and only if its dimension at every point is the dimension of `X`. -/
theorem isEquidimensional_iff {X : AlgebraicSpaces B S hS} :
    IsEquidimensional X ↔ ∀ x : points B S hS X.1,
      dimensionAtPoint B S hS X.1 X.2 x = dimension B S hS X.1 X.2 :=
  Iff.rfl

/-! ### Closed points -/

section ClosedPoints

/-- A point `u` of a chart lies above exactly one point of $|X|$, its image under $|a|$. -/
theorem chartPoint_iff {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} :
    ChartPoint B S hS U a u x ↔
      pointsMap B S hS _ a ((schemePointsHomeomorph B S hS U).symm u) = x := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact congrArg _ ((schemePointsHomeomorph B S hS U).symm_apply_apply
      (p.class B S hS (yoneda.obj U)))
  · rintro rfl
    have h := chartPoint_pointsToScheme B S hS U a ((schemePointsHomeomorph B S hS U).symm u)
    rwa [← schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply] at h

/-- **Lemma 2.1** (`lem:closed_points_charts`): closed points on étale charts.

Source statement: "Let $X$ be a decent algebraic space (e.g. quasi-separated [Stacks, Tag 03JX]).
Pick an étale morphism $a\colon U \to X$ with $U$ an affine scheme. If $u \in U$ maps to a closed
point of $|X|$, then $u$ is a closed point of $|U|$."

The scheme $U$ is only assumed quasi-compact. -/
@[paper Lan26k "lem:closed_points_charts"]
theorem isClosed_singleton_of_chartPoint (hX : IsDecentSpace B S hS X.1)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) : IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  let e := schemePointsHomeomorph B S hS U
  obtain ⟨u', hu', hc⟩ := (isClosed_closure (s := {u})).exists_closed_singleton
    (Set.singleton_nonempty u).closure
  have hs : e.symm u ⤳ e.symm u' := (specializes_iff_mem_closure.2 hu').map e.symm.continuous
  have h := eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS X.2
    (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hX) U a ha (e.symm u') (e.symm u)
    ?_ hs
  · rwa [← e.symm.injective h]
  · have hy := (hs.map (continuous_pointsMap B S hS a))
    rw [chartPoint_iff.1 hu] at hy
    rw [chartPoint_iff.1 hu]
    have hy' := specializes_iff_mem_closure.1 hy
    rwa [hx.closure_eq] at hy'

end ClosedPoints

/-! ### Dimension on charts -/

section Dimension

/-- The dimension of $X$ at a point is the dimension of a chart at a point above it (Stacks, Tag
04N5, AxiomMath's `AlgebraicGeometry.Space.dimensionAtPoint_eq_of_etale_chart`). -/
theorem dimensionAtPoint_eq_of_chartPoint
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x) :
    dimensionAtPoint B S hS X.1 X.2 x =
      topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U) u := by
  obtain ⟨p, rfl, hp⟩ := hu
  exact dimensionAtPoint_eq_of_etale_chart B S hS X.1 X.2 x U a ha p hp

/-- **Lemma 2.4** (`lem:dimension_charts`), (1), the inequality.

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. (1) We have $\dim U \leq \dim X$, with
equality if $a$ is surjective."

It holds for every algebraic space and every étale morphism from a scheme. -/
@[paper Lan26k "lem:dimension_charts" "(1), inequality"]
theorem topologicalKrullDim_le_dimension
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤ dimension B S hS X.1 X.2 := by
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun u ↦ ?_
  exact (dimensionAtPoint_eq_of_chartPoint ha (chartPoint_iff.2 rfl)).symm.trans_le
    (le_iSup (dimensionAtPoint B S hS X.1 X.2) _)

/-- **Lemma 2.4** (`lem:dimension_charts`), (1), the equality.

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. (1) We have $\dim U \leq \dim X$, with
equality if $a$ is surjective."

It holds for every algebraic space and every étale morphism from a scheme. -/
@[paper Lan26k "lem:dimension_charts" "(1), equality"]
theorem topologicalKrullDim_eq_dimension_of_surjective
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hs : Function.Surjective (pointsMap B S hS _ a)) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) = dimension B S hS X.1 X.2 := by
  refine (topologicalKrullDim_le_dimension ha).antisymm (iSup_le fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := hs x
  rw [dimensionAtPoint_eq_of_chartPoint ha (chartPoint_pointsToScheme B S hS U a y),
    topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  exact le_iSup (topologicalKrullDimAt _) _

end Dimension

/-! ### Algebraic spaces over a field -/

section Field

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ fieldSpace hS hk σ}

/-- A chart of an algebraic space locally of finite type over `k` is locally of finite type. -/
theorem exists_locallyOfFiniteType (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    ∃ g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k), LocallyOfFiniteType g := by
  let g : U ⟶ fieldObject hS hk σ := yoneda.preimage (a ≫ f.hom)
  refine ⟨(BigFppfOver.toScheme B S hS).map g, hf U (fieldObject hS hk σ) a (𝟙 _) g ha ?_ ?_⟩
  · exact presheaf_etale_of_iso B S hS (Iso.refl _)
  · simp [g]

/-- **Lemma 2.4** (`lem:dimension_charts`), (2).

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. [...] (2) If $u \in U$ maps to a
closed point $x \in |X|$, then $u$ is closed in $U$ and $\dim(\mathcal{O}_{U,u}) = \dim_x(X)$."

It holds for $X$ decent and locally of finite type over $k$ and $U$ quasi-compact. -/
@[paper Lan26k "lem:dimension_charts" "(2)"]
theorem isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) :
    IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) ∧
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
        dimensionAtPoint B S hS X.1 X.2 x := by
  obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
  rw [dimensionAtPoint_eq_of_chartPoint ha hu]
  have hc := isClosed_singleton_of_chartPoint hX ha hu hx
  exact ⟨hc, (topologicalKrullDimAt_eq_krullDimOfRing_stalk k _ g u hc).symm⟩

/-- If $X$ is decent and locally of finite type over a field, then $|X|$ is a Jacobson space
(Stacks, Tags 0BA3 and 0BA6). -/
theorem jacobsonSpace_pts (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) : JacobsonSpace (Pts X) := by
  refine (exists_jacobson_atlas_iff_jacobsonSpace_points B S hS X.2 hX).1
    (exists_jacobson_atlas_of_isLocallyOfFiniteType B S hS (fieldSpace hS hk σ).2 X.2 f.hom hf
      ⟨fieldObject hS hk σ, 𝟙 _, ?_,
        presheaf_etale_of_iso B S hS (Iso.refl _), ?_⟩)
  · refine (presheafSurjective_iff_isSurjective_yoneda B S hS _ (fieldSpace hS hk σ).2 _ _).2 ?_
    exact fun x ↦ ⟨x, congrFun (pointsMap_id B S hS _) x⟩
  · exact inferInstanceAs (JacobsonSpace (Spec (.of k)))

/-- The generic point of an irreducible component lies in no other irreducible component. -/
private theorem _root_.IsGenericPoint.notMem_sUnion_irreducibleComponents_diff {X : Type*}
    [TopologicalSpace X] {Z : Set X} {η : X} (hη : IsGenericPoint η Z)
    (hZ : Z ∈ irreducibleComponents X) : η ∉ ⋃₀ (irreducibleComponents X \ {Z}) := by
  rintro ⟨Z', ⟨hZ', hne⟩, hηZ'⟩
  exact hne ((hZ.eq_of_subset hZ'.1 (hη.def ▸ closure_minimal
    (Set.singleton_subset_iff.2 hηZ') (isClosed_of_mem_irreducibleComponents Z' hZ'))).symm)

/-- **Lemma 2.4** (`lem:dimension_charts`), (3).

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. [...] (3) Let $Z$ be an irreducible
component of $U$. Suppose $W \subseteq U$ is an open subset containing the generic point of $Z$.
Then there exists $u \in W \cap Z$ which lies in no other irreducible component of $U$, maps to a
closed point of $|X|$, and satisfies $\dim(\mathcal{O}_{U,u}) = \dim Z$."

It holds for $X$ decent and locally of finite type over $k$ and $U$ quasi-compact.  An open subset
contains the generic point of $Z$ if and only if it meets $Z$, which is how the hypothesis on $W$
is stated. -/
@[paper Lan26k "lem:dimension_charts" "(3)"]
theorem exists_isClosedPt_and_ringKrullDim_stalk_eq (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {Z W : Set ((BigFppfOver.toScheme B S hS).obj U)} (hZ : Z ∈ irreducibleComponents _)
    (hW : IsOpen W) (hWZ : (Z ∩ W).Nonempty) :
    ∃ u ∈ W ∩ Z, (∀ Z' ∈ irreducibleComponents _, u ∈ Z' → Z' = Z) ∧
      (∃ x : Pts X, IsClosedPt x ∧ ChartPoint B S hS U a u x) ∧
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
        topologicalKrullDim Z := by
  obtain ⟨g, hg⟩ := exists_locallyOfFiniteType hf ha
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj U) := {}
  have hZc := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 hZc
  let V := W ∩ (⋃₀ (irreducibleComponents _ \ {Z}))ᶜ
  have hV : IsOpen V := hW.inter (Set.Finite.isClosed_sUnion
    (NoetherianSpace.finite_irreducibleComponents.sdiff) fun Z' hZ' ↦
      isClosed_of_mem_irreducibleComponents Z' hZ'.1).isOpen_compl
  have hVη : η ∈ V :=
    ⟨(hη.mem_open_set_iff hW).2 hWZ, hη.notMem_sUnion_irreducibleComponents_diff hZ⟩
  have huniq {u} (hu : u ∈ V) (Z') (hZ' : Z' ∈ irreducibleComponents _) (h : u ∈ Z') : Z' = Z :=
    by_contra fun hne ↦ hu.2 ⟨Z', ⟨hZ', hne⟩, h⟩
  have := jacobsonSpace_pts hX hf
  let e := schemePointsHomeomorph B S hS U
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := dense_iff_inter_open.1
    (dense_iff_closure_eq.2 (closure_closedPoints (X := Pts X))) _
    (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a ha _
      (hV.preimage e.continuous))
    ⟨_, e.symm η, by simpa using hVη, rfl⟩
  have hu : ChartPoint B S hS U a (e y) _ := chartPoint_pointsToScheme B S hS U a y
  have huZ : e y ∈ Z := huniq hy _ (irreducibleComponent_mem_irreducibleComponents (e y))
    mem_irreducibleComponent ▸ mem_irreducibleComponent
  refine ⟨e y, ⟨hy.1, huZ⟩, huniq hy, ⟨_, hx, hu⟩, ?_⟩
  rw [(isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint hX hf ha hu hx).2,
    dimensionAtPoint_eq_of_chartPoint ha hu]
  obtain ⟨Z', hZ', h, hd⟩ :=
    exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k _ g (e y)
  rw [← hd, huniq hy Z' hZ' h]

/-- A finitely presented algebraic space over a field is decent and locally of finite type. -/
theorem isDecentSpace_and_isLocallyOfFiniteType (hf : IsFinitePresentation B S hS f.hom) :
    IsDecentSpace B S hS X.1 ∧ IsLocallyOfFiniteType B S hS f.hom := by
  refine ⟨isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2
      (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS
        (fieldObject hS hk σ) (inferInstanceAs (IsAffine (Spec (.of k))))) hf.2.2),
    isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1⟩

end Field

/-! ### Equidimensional algebraic spaces -/

section Equidimensional

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), the dimension at a point: for a scheme `U`
locally of finite type over a field and a point `u` of `U`, the dimension of the algebraic space `U`
at `u` is the maximum of the Krull dimensions of the irreducible components of `U` that contain `u`.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. For every
$x \in X$, $\dim_x(X)$ is the maximum of the Krull dimensions of the irreducible components of $X$
containing $x$ [Stacks, Tag 0A21]."

The proof uses AxiomMath's
`AlgebraicGeometry.exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt`
and `AlgebraicGeometry.topologicalKrullDimAt_eq_iSup_irreducibleComponents` (Stacks 0A21).  The
point of the algebraic space given by `u` is the point `x` that lies below `u` in the chart
`𝟙 : U ⟶ U`. -/
@[paper Lan26k "rmk:equidimensional_schemes" "(dimension at a point)"]
theorem isGreatest_dimensionAtPoint_yonedaSpace {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts (yonedaSpace B S hS U)}
    (hu : ChartPoint B S hS U (𝟙 _) u x) :
    IsGreatest {d | ∃ Z ∈ irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U),
      u ∈ Z ∧ topologicalKrullDim Z = d}
      (dimensionAtPoint B S hS (yonedaSpace B S hS U).1 (yonedaSpace B S hS U).2 x) := by
  rw [dimensionAtPoint_eq_of_chartPoint (X := yonedaSpace B S hS U)
    (presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U))) hu]
  refine ⟨exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k _ g u, ?_⟩
  rintro _ ⟨Z, hZ, huZ, rfl⟩
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k _ g u]
  exact le_iSup₂ (f := fun W (_ : W ∈ {W ∈ irreducibleComponents _ | u ∈ W}) ↦
    topologicalKrullDim W) Z ⟨hZ, huZ⟩

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), schemes.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. [...] Hence, $X$ is
equidimensional in the sense of Definition 2.2 if, and only if, all irreducible components of $X$
have the same Krull dimension."

That all irreducible components have the same dimension is AxiomMath's
`TopologicalSpace.Equidimensional`. -/
@[paper Lan26k "rmk:equidimensional_schemes" "(schemes)"]
theorem isEquidimensional_yonedaSpace_iff {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    IsEquidimensional (yonedaSpace B S hS U) ↔
      Equidimensional ((BigFppfOver.toScheme B S hS).obj U) := by
  have he := presheaf_etale_of_iso B S hS (Iso.refl (yoneda.obj U))
  have hd : dimension B S hS (yonedaSpace B S hS U).1 (yonedaSpace B S hS U).2 =
      topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) :=
    (topologicalKrullDim_eq_dimension_of_surjective (X := yonedaSpace B S hS U) he
      fun x ↦ ⟨x, congrFun (pointsMap_id B S hS _) x⟩).symm
  have h (u) : dimensionAtPoint B S hS (yonedaSpace B S hS U).1 (yonedaSpace B S hS U).2
      ((schemePointsHomeomorph B S hS U).symm u) =
        topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U) u :=
    dimensionAtPoint_eq_of_chartPoint (X := yonedaSpace B S hS U) he
      (chartPoint_iff.2 (congrFun (pointsMap_id B S hS _) _))
  refine ⟨fun H ↦ ?_, fun H x ↦ ?_⟩
  · suffices hZ : ∀ Z ∈ irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U),
        topologicalKrullDim Z = topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) from
      fun Z hZ' Z' hZ'' ↦ (hZ Z hZ').trans (hZ Z' hZ'').symm
    intro Z hZ
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    obtain ⟨Z', hZ', hηZ', hZd⟩ :=
      exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k _ g η
    obtain rfl := hη.eq_of_mem_irreducibleComponents hZ hZ' hηZ'
    rw [hZd, ← h, H, hd]
  · obtain ⟨u, rfl⟩ := (schemePointsHomeomorph B S hS U).symm.surjective x
    rw [h, hd]
    exact topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k _ g H u

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), decent algebraic spaces.

Source statement: "Moreover, if $X$ is a decent algebraic space, then [Stacks, Tag 0A4J] shows that
the condition in Definition 2.2 only depends on the topological space $|X|$."

The condition is $\dim_x(|X|) = \dim |X|$ for every $x \in |X|$. -/
@[paper Lan26k "rmk:equidimensional_schemes" "(decent spaces)"]
theorem isEquidimensional_iff_of_isDecentSpace (hX : IsDecentSpace B S hS X.1) :
    IsEquidimensional X ↔ ∀ x : Pts X, topologicalKrullDimAt (Pts X) x =
      topologicalKrullDim (Pts X) := by
  refine forall_congr' fun x ↦ ?_
  rw [← topologicalKrullDimAt_points_eq_dimensionAtPoint_of_isDecentSpace B S hS X.2 hX x,
    ← topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS X.2 hX]

end Equidimensional

end DCAG.AlgebraicSpace
