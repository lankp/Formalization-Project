/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.IntegralSpace
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.Sober

/-!
# The generic point of an integral Noetherian algebraic space

A Noetherian algebraic space is integral if it is reduced and its space of points is irreducible.
Its space of points is sober, so that it has exactly one generic point.

## Main results

* `FourierMukai.AlgebraicSpace.isIntegralSpace_iff`: integrality of a Noetherian algebraic space.
* `FourierMukai.AlgebraicSpace.stacksSober_pts`: the space of points is sober.
* `FourierMukai.AlgebraicSpace.existsUnique_isGenericPoint`: the generic point.

## References

* [Lan26m] P. Lank, Definition 3.5.
* [Stacks] The Stacks Project, Tags 04ZG and 0AD4.

## Tags

integral, Noetherian, generic point, algebraic space
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W : AlgebraicSpaces B S hS}

/-- **Definition 3.5** (`def:triangulated-integral`): a Noetherian algebraic space is integral, in
the sense of the Stacks Project (AxiomMath's `AlgebraicGeometry.Space.IsIntegralSpace`), if and only
if it is reduced and its space of points is irreducible.

Source statement: "An algebraic space $W$ is \textbf{integral} if it is reduced and $|W|$ is
irreducible. Let $W$ be a Noetherian algebraic space. Then $W$ is decent [...]. For such $W$, this
notion of integrality agrees with \cite[Tag 0AD4]{StacksProject}."
For Noetherian algebraic spaces the two notions agree by this statement, and the source considers
integrality for no others. -/
@[paper Lan26m "def:triangulated-integral"]
theorem isIntegralSpace_iff (hW : IsNoetherianSpace W) :
    IsIntegralSpace B S hS W.1 ↔
      HasEtaleLocalProperty B S hS W.1 (fun T : Scheme.{u} ↦ IsReduced T) ∧
        IrreducibleSpace (Pts W) :=
  isIntegralSpace_iff_of_isNoetherian hW

/-- The space of points of a Noetherian algebraic space is sober (AxiomMath's
`AlgebraicGeometry.Space.stacksSober_points_of_isDecentSpace`). -/
theorem stacksSober_pts (hW : IsNoetherianSpace W) : StacksSober (Pts W) :=
  stacksSober_points_of_isDecentSpace B S hS W.2
    (isDecentSpace_of_isNoetherian B S hS B.contains_terminal W.2 hW)

/-- **Definition 3.5** (`def:triangulated-integral`), the generic point: an integral Noetherian
algebraic space `W` has exactly one point `η` whose closure is `|W|`.

Source statement: "Moreover, $|W|$ is sober \cite[Tag 04ZG]{StacksProject}. If $W$ is integral, then
the generic point of $|W|$ is the \textbf{generic point} of $W$." -/
@[paper Lan26m "def:triangulated-integral" "(generic point)"]
theorem existsUnique_isGenericPoint (hW : IsNoetherianSpace W) (h : IsIntegralSpace B S hS W.1) :
    ∃! η : Pts W, IsGenericPoint η Set.univ := by
  obtain ⟨_, _⟩ := stacksSober_iff_t0_and_quasiSober.1 (stacksSober_pts hW)
  have : IrreducibleSpace (Pts W) := h.2.2
  exact ⟨genericPoint (Pts W), genericPoint_spec _, fun _ h ↦ h.eq (genericPoint_spec _)⟩

end FourierMukai.AlgebraicSpace
