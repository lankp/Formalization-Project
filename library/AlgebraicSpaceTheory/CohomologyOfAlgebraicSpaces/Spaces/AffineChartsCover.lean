/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineMorphismCohomologyIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import Mathlib.CategoryTheory.Sites.Sieves.Basic

/-!
# Affine charts cover a space
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The affine étale charts of an algebraic space mapping to an étale chart `V` generate a
covering sieve of `V`: the affine étale charts form a dense subsite (Stacks 04JS). -/
theorem generate_isAffineChart_mem_topology (Y : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS Y.obj) :
    Sieve.generate (fun W (_ : W ⟶ V) => IsAffineChart B S hS Y.obj W) ∈
      SmallEtale.topology B S hS Y.obj V := by
  have : (AffineEtale.inclusion B S hS Y.obj).IsCoverDense (SmallEtale.topology B S hS Y.obj) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS Y.obj Y.property).2.isCoverDense'
  refine (SmallEtale.topology B S hS Y.obj).superset_covering ?_
    ((AffineEtale.inclusion B S hS Y.obj).is_cover_of_isCoverDense
      (SmallEtale.topology B S hS Y.obj) V)
  rintro W g ⟨h⟩
  exact ⟨_, h.lift, h.map, h.obj.property, h.fac⟩

end AlgebraicGeometry.Space

end

end
