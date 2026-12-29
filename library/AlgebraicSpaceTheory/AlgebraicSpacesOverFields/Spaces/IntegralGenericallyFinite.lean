/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralGenericallyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.LargeFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FieldFibreTopologicalDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeAdditivity
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence

/-!
# Generically finite morphisms between integral algebraic spaces

Let `f : X ⟶ Y` be a dominant morphism locally of finite type of integral algebraic spaces
over a scheme `S`, and let `x` and `y` be the generic points of `|X|` and `|Y|`. Then `f` is
quasi-finite at `x` exactly when `x` is the only point of `|X|` above `y`. If moreover `f` is
proper, either condition makes `f` finite over a nonempty open subspace of `Y`.

## Main results

* `AlgebraicGeometry.Space.hasTranscendenceDegreeAt_zero_of_isQuasiFiniteAt`: condition (4)
  implies condition (1) of **Stacks 0AD5**.

## Implementation notes

A generic point is recorded as a point whose closure is the whole point space, which is
`IsGenericPoint _ Set.univ` for `AlgebraicGeometry.Space.pointTopology`; that topology is a
plain definition and is made a local instance here, as in the neighbouring files. Integrality
of the source is not used: what the comparison of conditions (4) and (5) needs of it is that
the chosen point of `|X|` be a generic point, which is part of the datum, so the statements
below ask for that and not for `AlgebraicGeometry.Space.IsIntegralSpace` on the source.

Conditions (2), (3) and (6) are *not* covered here. Conditions (1), (2) and (3) are compared at
the scheme level by Stacks 02NX, which this development now has in full —
`AlgebraicGeometry.tfae_trdeg_functionField_eq_zero` in
`StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/GenericallyFiniteDominant.lean` — but the
source's reduction of the space-level conditions to it, through the schematic loci of `X` and
`Y` (Stacks 03K6 and Stacks 086U), is not carried out here; and condition (6) is Stacks 0BBC,
which is not proved here either.

Conditions (4) and (5) are compared through condition (3) of Stacks 0ACB, which says that `f`
is quasi-finite at a point of the set-theoretic fibre `F = |f|^{-1}(\{y\})` exactly when that
point is closed in `F` and has no nontrivial generalization there. At the generic point of an
irreducible point space both halves collapse: the closure of `{x}` is everything, so `{x}` is
closed in `F` precisely when `F = \{x\}`, and then the generalization clause is automatic. The
source argues in the other direction, deducing from a second point of the fibre that `x` is
not isolated in it; the two readings of Stacks 0ACB are the same lemma.

Properness enters only to produce an open subspace of the target over which `f` becomes
finite, replacing the appeal to Stacks 0BBC in the source, which is not available here. The
locus of quasi-finiteness is open (Stacks 0ABM) and contains `x`; its complement is closed,
so its image under `|f|` is closed because a universally closed morphism is closed
(Stacks 03HI), and that image misses `y`, since every point above `y` is `x`. The open
subspace cut out by the complement of that image (Stacks 03BZ) therefore contains `y`, and
the restriction of `f` to it is quasi-finite at every point by Stacks 0ABM again, hence
locally quasi-finite by Stacks 040Z and finite by Stacks 0A4X, being also proper.

## References

* [Stacks Project, Tag 0AD5](https://stacks.math.columbia.edu/tag/0AD5)
* [Stacks Project, Tag 0ACB](https://stacks.math.columbia.edu/tag/0ACB)
* [Stacks Project, Tag 0ABM](https://stacks.math.columbia.edu/tag/0ABM)
* [Stacks Project, Tag 040Z](https://stacks.math.columbia.edu/tag/040Z)
* [Stacks Project, Tag 0A4X](https://stacks.math.columbia.edu/tag/0A4X)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 06RX](https://stacks.math.columbia.edu/tag/06RX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Condition (4) implies condition (1) of Stacks 0AD5 -/

/-- The residue field extension of a morphism of schemes which is locally of finite type and
locally quasi-finite has transcendence degree zero at every point of the source: the extension
is finite, hence algebraic. -/
private theorem toENat_trdeg_residueField_eq_zero_of_locallyQuasiFinite {U V : Scheme.{u}}
    (p : U ⟶ V) [LocallyOfFiniteType p] [LocallyQuasiFinite p] (u : U) :
    letI : Algebra (V.residueField (p u)) (U.residueField u) :=
      (p.residueFieldMap u).hom.toAlgebra
    Cardinal.toENat (Algebra.trdeg (V.residueField (p u)) (U.residueField u)) = 0 := by
  let _ : Algebra (V.residueField (p u)) (U.residueField u) :=
    (p.residueFieldMap u).hom.toAlgebra
  have : Module.Finite (V.residueField (p u)) (U.residueField u) :=
    finite_residueField_of_locallyQuasiFinite' p u
  have : Algebra.IsAlgebraic (V.residueField (p u)) (U.residueField u) :=
    Algebra.IsAlgebraic.of_finite _ _
  rw [_root_.trdeg_eq_zero (R := V.residueField (p u)) (A := U.residueField u)]
  simp

/-- **Stacks 0AD5, condition (4) implies condition (1).** A morphism of algebraic spaces over
`S` which is quasi-finite at a point of its source has transcendence degree zero there: on an
open subspace containing the point the morphism is locally quasi-finite, so contributes a
finite residue field extension in every étale chart, and an open immersion does not change the
transcendence degree (Stacks 06RX). -/
@[stacks 0AD5 "condition (4) implies condition (1)"]
theorem hasTranscendenceDegreeAt_zero_of_isQuasiFiniteAt
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    {x : points B S hS X} (h : IsQuasiFiniteAt B S hS f x) :
    HasTranscendenceDegreeAt B S hS f x 0 := by
  obtain ⟨U, hU, x', hx', hqf⟩ := h
  have hUf : HasTranscendenceDegreeAt B S hS (U.ι ≫ f) x' 0 := by
    obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hU.1 hY (U.ι ≫ f) x'
    rw [hasTranscendenceDegreeAt_iff_of_chart B S hS 0 (U.ι ≫ f) x' c]
    have hP := hqf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
    have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) := hP.1
    have : LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map c.h) := hP.2
    exact toENat_trdeg_residueField_eq_zero_of_locallyQuasiFinite _ (c.sourcePoint B S hS)
  have hx := (hasTranscendenceDegreeAt_comp_iff_of_isLocallyQuasiFinite B S hS hU.1 hX hY
    U.ι f (isLocallyQuasiFinite_of_isEtale B S hS hX (isEtale_ι_of_isOpenSubspace hU)) x' 0).1
    hUf
  rwa [hx'] at hx

end AlgebraicGeometry.Space

end
