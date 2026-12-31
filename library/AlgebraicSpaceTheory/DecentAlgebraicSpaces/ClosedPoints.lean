/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineArtinian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
import Preliminaries.Tags.Attribute

/-!
# Closed points and field-valued points of algebraic spaces

Let `X` be a quasi-compact and quasi-separated algebraic space.  Its space of points `|X|` is
spectral, so it is quasi-compact and T₀, and every nonempty closed subset contains a closed point.
A morphism from the spectrum of a field to a quasi-separated algebraic space is affine, hence
quasi-affine.  These facts serve to test complexes on the fibres over closed points.

## Main results

* `exists_isClosedPt_of_isClosed`: a nonempty closed subset of `|X|` contains a closed point.
* `exists_isClosedPt_mem_closure`: every point of `X` is a generalization of a closed point.
* `isQuasiAffineHom_of_isAffineHom`: an affine morphism is quasi-affine.
* `Representative.isQuasiAffineHom_hom`: a morphism `Spec k ⟶ X` from the spectrum of a field to
  a quasi-separated algebraic space is quasi-affine.

Every closed point of a Noetherian algebraic space has a representative of finite type; this is
`DCAG.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`.

## References

* [GL26, Remark 3.11]
* [Stacks, Tag 005E]
* [Stacks, Tag 03I7]
* [Stacks, Tag 03K3]
* [Stacks, Tag 03WF]
* [Stacks, Tag 09TF]
* [Stacks, Tag 0A4G]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Closed points -/

/-- A nonempty closed subset of `|X|`, `X` a Noetherian algebraic space, contains a closed point:
`|X|` is spectral (Stacks 0A4G), hence quasi-compact and T₀. -/
theorem exists_isClosedPt_of_isClosed
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) {Z : Set (Pts X)}
    (hZc : IsClosed Z) (hne : Z.Nonempty) : ∃ p ∈ Z, IsClosedPt p := by
  have : SpectralSpace (Pts X) :=
    spectralSpace_points_of_isQuasiCompactSpace_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hX.1
      hX.2.1
  exact hZc.exists_closed_singleton hne

/-- **Remark 3.11** (`rmk:topological_fact_for_stacks`): on a quasi-compact quasi-separated
algebraic space `X`, every point is a generalization of a closed point.  `X` is decent (Stacks 03I7,
AxiomMath's `isDecentSpace_of_isAbsolutelyQuasiSeparated`), so `|X|` is a Kolmogorov space (Stacks
03K3, AxiomMath's `t0Space_points_of_isDecentSpace`), and it is quasi-compact; so the closure of a
point contains a closed point (Stacks 005E, Mathlib's `IsClosed.exists_closed_singleton`).

Source statement: By
\cite[\href{https://stacks.math.columbia.edu/tag/03I7}{Tag 03I7}]{StacksProject}, a quasi-separated
algebraic space is decent. Moreover,
\cite[\href{https://stacks.math.columbia.edu/tag/03K3}{Tag 03K3}]{StacksProject} shows that a decent
algebraic space has a Kolmogorov underlying topological space. Also, from
\cite[\href{https://stacks.math.columbia.edu/tag/005E}{Tag 005E}]{StacksProject}, any nonempty
quasi-compact Kolmogorov topological space contains a closed point. Hence, any $p\in |X|$ is the
generalization of a closed point $p^\prime \in |X|$. -/
@[paper GL26 "rmk:topological_fact_for_stacks"]
theorem exists_isClosedPt_mem_closure
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (q : Pts X) :
    ∃ p : Pts X, IsClosedPt p ∧ p ∈ closure ({q} : Set (Pts X)) := by
  have : T0Space (Pts X) := t0Space_points_of_isDecentSpace B S hS X.2
    (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs)
  have : CompactSpace (Pts X) := compactSpace_points_of_isQuasiCompactSpace B S hS X.2 hXqc
  obtain ⟨p, hp, hcl⟩ := isClosed_closure.exists_closed_singleton
    (⟨q, subset_closure rfl⟩ : (closure ({q} : Set (Pts X))).Nonempty)
  exact ⟨p, hcl, hp⟩

/-! ### Field-valued points are quasi-affine (Stacks 09TF) -/

/-- An affine morphism of algebraic spaces (Stacks 03WF, AxiomMath's `IsAffineHom`) is
quasi-affine (Stacks 03WL): each base change to an affine scheme is an affine scheme. -/
theorem isQuasiAffineHom_of_isAffineHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : Space.IsAffineHom B S hS f.hom) : IsQuasiAffineHom f := by
  intro Z g
  obtain ⟨W, p, q, hpb⟩ := hf Z g
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj W)) :=
    W.property
  have : HasPullback g f.hom := HasLimitsOfShape.has_limit _
  exact ⟨_, inferInstance, ⟨hpb.flip.isoPullback⟩⟩

/-- **Stacks 09TF**: a representative `Spec k ⟶ X` of a point of a quasi-separated algebraic
space `X` is affine (AxiomMath's `isAffineHom_of_isArtinianRing`, a field being Artinian), hence
quasi-affine. -/
theorem Representative.isQuasiAffineHom_hom
    {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X)
    (x : Representative X) : IsQuasiAffineHom x.hom :=
  isQuasiAffineHom_of_isAffineHom _
    (isAffineHom_of_isArtinianRing B S hS X.1 X.2 hX (CommRingCat.of x.carrier)
      x.contained
      ⟨x.toBase⟩ x.hom.hom)

end DCAG.AlgebraicSpace
