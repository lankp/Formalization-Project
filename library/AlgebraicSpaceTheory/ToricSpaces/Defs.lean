/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import SchemeTheory.ToricSchemes.Basic
public import SchemeTheory.ToricSchemes.Refinement

/-!
# Toric schemes over an algebraic space

Let `S` be a scheme over `Spec R`.  The base change to `S` of the toric scheme $X_Δ$ over `R` is an
algebraic space over `S`, and its product with an algebraic space `X` over `S` is
$X_Δ ×_{\mathrm{Spec}\,R} X$.

## Main definitions

* `DCAG.Toric.toricSpace`: the algebraic space $X_Δ ×_{\mathrm{Spec}\,R} S$ over `S`.
* `DCAG.Toric.toricObject`, `DCAG.Toric.toricObjectMap`: the same scheme and the
  morphism of a refinement in the big fppf site over `S`.
* `DCAG.Toric.toricSpaceMap`: the morphism of a refinement of `Δ`.
* `DCAG.Toric.toricProduct`: the algebraic space $X_Δ ×_{\mathrm{Spec}\,R} X$.
* `DCAG.Toric.toricProductMap`: the morphism $f × \mathrm{id}_X$ of a refinement.

## Implementation notes

The source has $R = ℤ$.  A general ring `R` with a morphism `S ⟶ Spec R` includes this case in every
universe.

## References

* [Lan26m] P. Lank, Reminder B.1 and Lemma B.6.

## Tags

toric scheme, algebraic space, refinement of a fan
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped TensorProduct

universe u v

namespace DCAG.Toric

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
  {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ]

/-- The base change $X_Δ ×_{\mathrm{Spec}\,R} S$ of a toric scheme, as an object of the big fppf
site over `S`; it is of finite type over `S`, hence belongs to the site. -/
def toricObject : BigFppfOver B S hS :=
  Over.mk (⟨pullback.snd (toricScheme.toSpec R Δ) b⟩ :
    B.obj (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (pullback.snd (toricScheme.toSpec R Δ) b) hS) ⟶ B.obj hS)

/-- The algebraic space $X_Δ ×_{\mathrm{Spec}\,R} S$ over `S`.  An abbreviation, so that the results
on algebraic spaces represented by schemes apply. -/
abbrev toricSpace : AlgebraicSpaces B S hS :=
  schemeSpace (toricObject hS b Δ)

variable {Δ} {Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ']

/-- The morphism $X_{Δ'} ×_{\mathrm{Spec}\,R} S → X_Δ ×_{\mathrm{Spec}\,R} S$ of a refinement `Δ'`
of `Δ`, as a morphism of the big fppf site over `S`. -/
def toricObjectMap (h : IsRefinement Δ' Δ) : toricObject hS b Δ' ⟶ toricObject hS b Δ :=
  Over.homMk ⟨pullback.map (toricScheme.toSpec R Δ') b (toricScheme.toSpec R Δ) b
    (toricScheme.map R h) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, toricScheme.map_toSpec])
      (by rw [Category.comp_id, Category.id_comp])⟩
    (InducedCategory.hom_ext ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- The morphism $X_{Δ'} ×_{\mathrm{Spec}\,R} S → X_Δ ×_{\mathrm{Spec}\,R} S$ of a refinement `Δ'`
of `Δ`, as a morphism of algebraic spaces over `S`.  An abbreviation, for the same reason. -/
abbrev toricSpaceMap (h : IsRefinement Δ' Δ) : toricSpace hS b Δ' ⟶ toricSpace hS b Δ :=
  schemeSpaceMap (toricObjectMap hS b h)

variable {hS} (Δ)

/-- **Reminder B.1** (`remind:cd2-toric`), the base change to an algebraic space `X` over `S`: the
product over `S` of $X_Δ ×_{\mathrm{Spec}\,R} S$ and `X`.  Since
$(X_Δ ×_{\mathrm{Spec}\,R} S) ×_S X = X_Δ ×_{\mathrm{Spec}\,R} X$, this is the algebraic space
$X_Δ ×_{\mathrm{Spec}\,R} X$; for `R = ℤ`, or its copy in the universe of `S`, it is the source's
$X_Δ ×_{\mathrm{Spec}(\mathbb{Z})} X$.  An abbreviation, so that the results on products apply. -/
abbrev toricProduct (X : AlgebraicSpaces B S hS) : AlgebraicSpaces B S hS :=
  toricSpace hS b Δ ⨯ X

variable {Δ}

/-- The morphism $f × \mathrm{id}_X$ from $X_{Δ'} ×_{\mathrm{Spec}\,R} X$ to
$X_Δ ×_{\mathrm{Spec}\,R} X$, where $f : X_{Δ'} → X_Δ$ is the morphism of a refinement `Δ'`
of `Δ`. -/
def toricProductMap (h : IsRefinement Δ' Δ) (X : AlgebraicSpaces B S hS) :
    toricProduct b Δ' X ⟶ toricProduct b Δ X :=
  prod.map (toricSpaceMap hS b h) (𝟙 X)

end DCAG.Toric
