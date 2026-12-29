/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.Defs
import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# The numbered results of [Lan26k] proved in the second tier

Each numbered result of [Lan26k] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometrySpaces`
(AxiomMath's algebraic spaces), stated against the vocabulary of
`library/AlgebraicSpaceTheory/AlgebraicSpaces/Defs.lean`,
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Dimension/Defs.lean` and
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/CohenMacaulay/Defs.lean` and proved by
`sorry`: the challenge of Lake's
comparator `comparator/Spaces/Lan26k.json`, whose solution is
`test/Comparator/Spaces/Lan26k.lean`.  The results whose proofs need Mathlib alone are
stated in `Preprints/Lan26k.lean`.  A theorem is named after the label of its result.  The results
not stated are listed, with the reason, in `Preprints/Lan26k.todo`.

## Implementation notes

An algebraic space that is finitely presented over a field is decent (Stacks, Tag 03JX), locally of
finite type and quasi-compact; the statements ask only for those of these properties which they
need.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
-/

namespace Lan26k

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open IsLocalRing TopologicalSpace
open DCAG.AlgebraicSpace

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X.1}

/-- **Lemma 2.1** (`lem:closed_points_charts`): closed points on étale charts.

Source statement: "Let $X$ be a decent algebraic space (e.g. quasi-separated [Stacks, Tag 03JX]).
Pick an étale morphism $a\colon U \to X$ with $U$ an affine scheme. If $u \in U$ maps to a closed
point of $|X|$, then $u$ is a closed point of $|U|$."

The scheme $U$ is only assumed quasi-compact. -/
theorem lem_closed_points_charts (hX : IsDecentSpace B S hS X.1)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) : IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) := by
  sorry

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), the dimension at a point: for a scheme `U`
locally of finite type over a field and a point `u` of `U`, the dimension of the algebraic space `U`
at `u` is the maximum of the Krull dimensions of the irreducible components of `U` that contain `u`.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. For every
$x \in X$, $\dim_x(X)$ is the maximum of the Krull dimensions of the irreducible components of $X$
containing $x$ [Stacks, Tag 0A21]."

The point of the algebraic space given by `u` is the point `x` that lies below `u` in the chart
`𝟙 : U ⟶ U`. -/
theorem rmk_equidimensional_schemes_dimension_at_a_point {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts (yonedaSpace B S hS U)}
    (hu : ChartPoint B S hS U (𝟙 _) u x) :
    IsGreatest {d | ∃ Z ∈ irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U),
      u ∈ Z ∧ topologicalKrullDim Z = d}
      (dimensionAtPoint B S hS (yonedaSpace B S hS U).1 (yonedaSpace B S hS U).2 x) := by
  sorry

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), generic points: the generic point of an
irreducible component lies in no other irreducible component.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. [...] Note that the
generic point of an irreducible component lies in no other irreducible component."

It holds for every topological space. -/
theorem rmk_equidimensional_schemes_generic_points {T : Type*} [TopologicalSpace T] {x : T}
    {Z W : Set T} (hx : IsGenericPoint x Z) (hZ : Z ∈ irreducibleComponents T)
    (hW : W ∈ irreducibleComponents T) (hxW : x ∈ W) : W = Z := by
  sorry

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), schemes.

Source statement: "Let $X$ be a scheme locally of finite type over a field $k$. [...] Hence, $X$ is
equidimensional in the sense of Definition 2.2 if, and only if, all irreducible components of $X$
have the same Krull dimension."

That all irreducible components have the same dimension is AxiomMath's
`TopologicalSpace.Equidimensional`. -/
theorem rmk_equidimensional_schemes_schemes {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    IsEquidimensional (yonedaSpace B S hS U) ↔
      Equidimensional ((BigFppfOver.toScheme B S hS).obj U) := by
  sorry

/-- **Remark 2.3** (`rmk:equidimensional_schemes`), decent algebraic spaces.

Source statement: "Moreover, if $X$ is a decent algebraic space, then [Stacks, Tag 0A4J] shows that
the condition in Definition 2.2 only depends on the topological space $|X|$."

The condition is $\dim_x(|X|) = \dim |X|$ for every $x \in |X|$. -/
theorem rmk_equidimensional_schemes_decent_spaces (hX : IsDecentSpace B S hS X.1) :
    IsEquidimensional X ↔ ∀ x : Pts X, topologicalKrullDimAt (Pts X) x =
      topologicalKrullDim (Pts X) := by
  sorry

/-- **Lemma 2.4** (`lem:dimension_charts`), (1), the inequality.

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. (1) We have $\dim U \leq \dim X$, with
equality if $a$ is surjective."

It holds for every algebraic space and every étale morphism from a scheme. -/
theorem lem_dimension_charts1_inequality
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤ dimension B S hS X.1 X.2 := by
  sorry

/-- **Lemma 2.4** (`lem:dimension_charts`), (1), the equality.

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. (1) We have $\dim U \leq \dim X$, with
equality if $a$ is surjective."

It holds for every algebraic space and every étale morphism from a scheme. -/
theorem lem_dimension_charts1_equality
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hs : Function.Surjective (pointsMap B S hS _ a)) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) = dimension B S hS X.1 X.2 := by
  sorry

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ DCAG.AlgebraicSpace.fieldSpace hS hk σ}

/-- **Lemma 2.4** (`lem:dimension_charts`), (2).

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. [...] (2) If $u \in U$ maps to a
closed point $x \in |X|$, then $u$ is closed in $U$ and $\dim(\mathcal{O}_{U,u}) = \dim_x(X)$."

It holds for $X$ decent and locally of finite type over $k$ and $U$ quasi-compact. -/
theorem lem_dimension_charts2 (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) :
    IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) ∧
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
        dimensionAtPoint B S hS X.1 X.2 x := by
  sorry

/-- **Lemma 2.4** (`lem:dimension_charts`), (3).

Source statement: "Let $X$ be an algebraic space finitely presented over a field $k$. Suppose
$a\colon U \to X$ is an étale morphism from an affine scheme. [...] (3) Let $Z$ be an irreducible
component of $U$. Suppose $W \subseteq U$ is an open subset containing the generic point of $Z$.
Then there exists $u \in W \cap Z$ which lies in no other irreducible component of $U$, maps to a
closed point of $|X|$, and satisfies $\dim(\mathcal{O}_{U,u}) = \dim Z$."

It holds for $X$ decent and locally of finite type over $k$ and $U$ quasi-compact.  An open subset
contains the generic point of $Z$ if and only if it meets $Z$, which is how the hypothesis on $W$
is stated. -/
theorem lem_dimension_charts3 (hX : IsDecentSpace B S hS X.1)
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
  sorry

/-- **Lemma 3.3** (`lem:local-depth-dimension`): the depth and the dimension of the local rings on
étale charts.

Source statement: "Let $X$ be a locally Noetherian algebraic space.  Choose $x\in|X|$.  If
$a\colon U\to X$ is an étale morphism from a scheme and $u\in U$ maps to $x$, then
$\operatorname{depth}(\mathcal{O}_{U,u})$ and $\dim(\mathcal{O}_{U,u})$ are independent of the pair
$(U,u)$." -/
theorem lem_local_depth_dimension
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ X.1}
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    {x : Pts X} {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a u x)
    {v : (BigFppfOver.toScheme B S hS).obj V} (hv : ChartPoint B S hS V b v x) :
    Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      Module.depth (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) ∧
    ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
  sorry

/-- **Remark 6.2** (no label), first sentence.

Source statement: "By Lemma 3.3, $X$ is Cohen–Macaulay at $x$ if, and only if, $\mathcal{O}_{U,u}$
is Cohen–Macaulay for some (equivalently, every) étale germ $(U,u) \to (X,x)$ with $U$ a scheme."

This is the statement for a given étale germ, which exists for every point. -/
theorem remark_6_2_first_sentence
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x) :
    DCAG.AlgebraicSpace.IsCohenMacaulayAt X x ↔ Module.IsMaximalCohenMacaulay
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  sorry

/-- **Remark 6.2** (no label), second sentence.

Source statement: "Thus, Definition 6.1 coincides with the notion from [Stacks, Tags 04RC and
0BBL]."

The notion of Tag 04RC is AxiomMath's `AlgebraicGeometry.Space.HasPropertyAtPoint`, for the property
of a germ of schemes that its local ring is Cohen–Macaulay. -/
theorem remark_6_2_second_sentence
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : Pts X) : DCAG.AlgebraicSpace.IsCohenMacaulayAt X x ↔ HasPropertyAtPoint B S hS X.1
      x fun Y ↦
      Module.IsMaximalCohenMacaulay (Y.scheme.presheaf.stalk Y.point)
        (Y.scheme.presheaf.stalk Y.point) := by
  sorry

/-- **Lemma 6.3** (`lem:cm_closed_points`), openness.

Source statement: "Let $X$ be an algebraic space which is finitely presented over a field $k$. Then
the set of points at which $X$ is Cohen–Macaulay is open in $|X|$."

It holds for $X$ locally of finite type over $k$. -/
theorem lem_cm_closed_points_openness (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsOpen {x : Pts X | DCAG.AlgebraicSpace.IsCohenMacaulayAt X x} := by
  sorry

/-- **Lemma 6.3** (`lem:cm_closed_points`), closed points.

Source statement: "Let $X$ be an algebraic space which is finitely presented over a field $k$. [...]
In particular, $X$ is Cohen–Macaulay if, and only if, it is Cohen–Macaulay at every closed point of
$|X|$."

It holds for $X$ decent and locally of finite type over $k$. -/
theorem lem_cm_closed_points_closed_points (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) :
    DCAG.AlgebraicSpace.IsCohenMacaulay X ↔ ∀ x : Pts X, IsClosedPt x →
      DCAG.AlgebraicSpace.IsCohenMacaulayAt X x := by
  sorry

/-- **Lemma 6.4** (`lem:max_closed_depth`): the dimension and the depths at closed points.

Source statement: "Let $X$ be a nonempty algebraic space which is finitely presented over a field
$k$. Then $\dim X = \max\{\operatorname{depth}_x(X) : x \in |X| \text{ closed}\}$."

It holds for $X$ decent, quasi-compact and locally of finite type over $k$.  That the maximum is
attained is part of `IsGreatest`. -/
theorem lem_max_closed_depth [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hXc : IsQuasiCompactSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsGreatest {d : WithBot ℕ∞ | ∃ x : Pts X, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth
      B S hS x = d}
      (dimension B S hS X.1 X.2) := by
  sorry

/-- **Lemma 6.13** (`lem:equidimensional_closed_points`).

Source statement: "Let $X$ be a nonempty algebraic space finitely presented over a field $k$. If
there exists an integer $e$ such that $\dim_z^{\mathrm{loc}}(X) = e$ for every closed point
$z \in |X|$, then $\dim X = e$ and $X$ is equidimensional."

It holds for $X$ decent and locally of finite type over $k$. -/
theorem lem_equidimensional_closed_points [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) {e : ℕ∞}
    (he : ∀ z : Pts X, IsClosedPt z → localRingDimension B S hS z = e) :
    dimension B S hS X.1 X.2 = e ∧ IsEquidimensional X := by
  sorry

/-- **Lemma 6.14** (`lem:connected_cm_equidimensional`).

Source statement: "Let $X$ be a nonempty algebraic space finitely presented over a field $k$. If
$|X|$ is connected and $X$ is Cohen–Macaulay, then $X$ is equidimensional."

It holds for $X$ decent and locally of finite type over $k$, and for the empty space. -/
theorem lem_connected_cm_equidimensional [PreconnectedSpace (Pts X)]
    (hX : IsDecentSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hCM : DCAG.AlgebraicSpace.IsCohenMacaulay X) : IsEquidimensional X := by
  sorry

end

end Lan26k
