/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType

/-!
# Graded modules of finite type on a scheme

A graded module over a graded algebra of modules on a scheme is of finite type, in the sense of
AxiomMath's `SheafOfModules.GradedModule.IsFiniteType`, if and only if every point has an affine
open neighborhood on which finitely many homogeneous sections generate it.  This is the notion
"locally finitely generated" of [Lan26l, Notation 5.1].

## Main results

* `SheafOfModules.GradedModule.isFiniteType_iff_forall_exists_isAffineOpen_generates`: finite
  type is finite generation on an affine open neighborhood of every point.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 5.1.

## Tags

graded module, finite type, scheme
-/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace SheafOfModules.GradedModule

variable {X : Scheme.{u}} {A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}

/-- A graded module `M` over a graded algebra of modules on a scheme is of finite type if and
only if every point has an affine open neighborhood `U` with finitely many homogeneous sections
of `M` over `U` which generate `M` on `U` ([Lan26l, Notation 5.1]: "a graded
$\operatorname{Sym}_{\mathcal{O}_T}(\mathcal{V})$-module […] is locally finitely generated if
every point has an affine open neighborhood on which there is a surjection
$\oplus_{j=1}^r\operatorname{Sym}_{\mathcal{O}_T}(\mathcal{V})(-d_j)\to\mathcal{M}$ for some
integers $d_1,\ldots,d_r$"; generation is AxiomMath's
`SheafOfModules.GradedModule.Generates`). -/
theorem isFiniteType_iff_forall_exists_isAffineOpen_generates (M : GradedModule.{u, u, u} A) :
    M.IsFiniteType ↔ ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∃ (n : ℕ) (d : Fin n → ℤ) (s : ∀ j, (M.piece (d j)).val.obj (op U)), M.Generates d s := by
  constructor
  · rintro ⟨I, U, hU, h⟩ x
    obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff _ U).mp hU).exists_mem x
    obtain ⟨n, d, s, hs⟩ := h i
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxi
    exact ⟨V, hV, hxV, n, d, _, hs.restrict (homOfLE hVU)⟩
  · intro h
    choose U hU hxU n d s hs using h
    exact ⟨⟨X, U, (Opens.coversTop_iff _ U).mpr (IsOpenCover.mk (top_le_iff.mp fun x _ ↦
      Opens.mem_iSup.mpr ⟨x, hxU x⟩)), fun x ↦ ⟨n x, d x, s x, hs x⟩⟩⟩

end SheafOfModules.GradedModule
