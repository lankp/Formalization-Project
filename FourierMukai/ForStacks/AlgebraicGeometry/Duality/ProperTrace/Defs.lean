/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.QcqsTrace
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.TorIndependentBaseChange

/-!
# The trace map of a morphism of schemes: short names

For a morphism `f : X ⟶ Y` of quasi-compact and quasi-separated schemes, the derived direct image
$\mathbf{R}f_* \colon D_{qc}(X) \to D_{qc}(Y)$ has a right adjoint, which is $f^!$ for a proper
morphism `f` of Noetherian schemes, and the counit is the trace map (AxiomMath's
`Stacks.Duality.twistedInverseImage` and `Stacks.Duality.qcqsTrace`, [Stacks, Tags 0A9E and 0AWG]).
AxiomMath's functors take a proof that cohomology stays quasi-coherent; this file names them with
that proof filled in.

## Main definitions

* `Stacks.Duality.pushforwardQCoh`, `Stacks.Duality.pullbackQCoh`: $\mathbf{R}f_*$ and
  $\mathbf{L}f^*$ on $D_{qc}$.
* `Stacks.Duality.properShriek`: the right adjoint $f^!$ of $\mathbf{R}f_*$.
* `Stacks.Duality.pushforwardQCohComp`: $\mathbf{R}h_* \circ \mathbf{R}g_* \cong
  \mathbf{R}(h \circ g)_*$.
* `Stacks.Duality.baseChangeQCoh`: the base change map of a cartesian square.

## Implementation notes

The functors are `abbrev`s: they are notation for AxiomMath's functors, whose theorems apply to them
as they stand.  The derived categories are the locally small ones, for which AxiomMath proves
that the right adjoint exists.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A9E, 0AWG, 0D5T, 08IB.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace Stacks.Duality

variable {X Y Z : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- The derived direct image $\mathbf{R}f_* \colon D_{qc}(X) \to D_{qc}(Y)$. -/
abbrev pushforwardQCoh (f : X ⟶ Y) :
    quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y :=
  quasiCoherentDerivedPushforward f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

omit [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- The derived pullback $\mathbf{L}f^* \colon D_{qc}(Y) \to D_{qc}(X)$. -/
abbrev pullbackQCoh (f : X ⟶ Y) :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  quasiCoherentDerivedPullback f (isQuasicoherent_homology_derivedPullback' f)

/-- The adjunction of $\mathbf{L}f^*$ and $\mathbf{R}f_*$ on $D_{qc}$. -/
abbrev adjunctionQCoh (f : X ⟶ Y) : pullbackQCoh f ⊣ pushforwardQCoh f :=
  quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The right adjoint of $\mathbf{R}f_*$ on $D_{qc}$ ([Stacks, Tag 0A9E]).  For a proper morphism
`f` of Noetherian schemes it is, on bounded below complexes, the functor $f^!$. -/
abbrev properShriek (f : X ⟶ Y) :
    quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The composite of derived direct images, $\mathbf{R}h_* \circ \mathbf{R}g_* \cong
\mathbf{R}(h \circ g)_*$ ([Stacks, Tag 0D5T]). -/
abbrev pushforwardQCohComp (g : X ⟶ Y) (h : Y ⟶ Z) :
    pushforwardQCoh g ⋙ pushforwardQCoh h ≅ pushforwardQCoh (g ≫ h) :=
  quasiCoherentDerivedPushforwardCompIso g h
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ h))

/-- The base change map $\mathbf{L}p^* \mathbf{R}h_* L \to \mathbf{R}h'_* \mathbf{L}p'^* L$ of a
cartesian square ([Stacks, Tag 08IB]). -/
abbrev baseChangeQCoh {W W' V V' : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    [CompactSpace W'] [QuasiSeparatedSpace W'] [CompactSpace V] [QuasiSeparatedSpace V]
    [CompactSpace V'] [QuasiSeparatedSpace V'] {p' : V' ⟶ V} {h' : V' ⟶ W'} {h : V ⟶ W}
    {p : W' ⟶ W} (sq : IsPullback p' h' h p) (L : quasiCoherentDerivedCategory V) :
    (pullbackQCoh p).obj ((pushforwardQCoh h).obj L) ⟶
      (pushforwardQCoh h').obj ((pullbackQCoh p').obj L) :=
  (quasiCoherentDerivedBaseChange p' h' h p
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs h')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs p)
    (isQuasicoherent_homology_derivedPullback' p)
    (isQuasicoherent_homology_derivedPullback' p') sq.w).app L

end Stacks.Duality
