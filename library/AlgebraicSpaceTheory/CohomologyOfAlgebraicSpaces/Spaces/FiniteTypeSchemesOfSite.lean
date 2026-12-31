/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SteinConnectedFibreCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Affine schemes of finite type over a scheme of the site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An affine scheme locally of finite type over a scheme of the site is in the site. -/
theorem contains_spec_of_locallyOfFiniteType {Y : Scheme.{u}} (hY : B.Contains Y)
    {R : CommRingCat.{u}} (f : Spec R ⟶ Y) [LocallyOfFiniteType f] : B.Contains (Spec R) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_affineCover B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit f (fun _ : PUnit ↦ ⟨⊤, isAffineOpen_top (Spec R)⟩) (by simp)
    ((Cardinal.mk_le_aleph0.trans (Scheme.aleph0_le_size _)).trans
      (Cardinal.self_le_power _ Cardinal.one_le_aleph0)) hY

end AlgebraicGeometry.Space
