/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/TrivializingAffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.Laurent

/-!
# Trivializations of a line bundle on affine opens

Every point of a scheme with an invertible module has an affine open neighbourhood on which the
module is trivial.

## Main definitions

* `DCAG.SheafOfModules.isoUnitOverOfHom`: a trivialization of a sheaf of modules over an object of a
  site restricts along any morphism into that object.

## Main results

* `DCAG.LineBundle.Situation.exists_trivializing_affineOpen`: every point of the scheme on which the
  line bundle lives has an affine open neighbourhood over which the line bundle is isomorphic to the
  structure sheaf.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0FUG](https://stacks.math.columbia.edu/tag/0FUG)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u v₁ u₁

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  (M : _root_.SheafOfModules.{u} R)

/-- A trivialization of a sheaf of modules over an object of a site restricts along any morphism
into that object. -/
def isoUnitOverOfHom {W V : C} (f : W ⟶ V)
    (e : M.over V ≅ _root_.SheafOfModules.unit (R.over V)) :
    M.over W ≅ _root_.SheafOfModules.unit (R.over W) :=
  ((_root_.SheafOfModules.overFunctorMap R f).app M).symm ≪≫
    (_root_.SheafOfModules.overMap.{u} R f).mapIso e ≪≫
      _root_.SheafOfModules.overMapUnitIso f

end DCAG.SheafOfModules

namespace DCAG.LineBundle

variable (D : Situation.{u})

/-- Every point of the scheme on which the line bundle lives has an affine open neighbourhood over
which the line bundle is isomorphic to the structure sheaf. -/
@[ega "IV 21.13.16" "partial"]
theorem Situation.exists_trivializing_affineOpen (x : D.X) :
    ∃ U : D.X.affineOpens, x ∈ U.1 ∧
      Nonempty (D.L.over U.1 ≅ SheafOfModules.unit (D.X.ringCatSheaf.over U.1)) := by
  obtain ⟨I, V, hV, e⟩ :=
    DCAG.SheafOfModules.Invertible.IsLocallyTrivial.exists_trivializing_cover (M := D.L)
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff (↥D.X) V).mp hV).exists_mem x
  obtain ⟨W, hW, hxW, hWV⟩ :=
    Opens.isBasis_iff_nbhd.mp D.X.isBasis_affineOpens (show x ∈ V i from hxi)
  exact ⟨⟨W, hW⟩, hxW, ⟨DCAG.SheafOfModules.isoUnitOverOfHom D.L (homOfLE hWV) (e i).some⟩⟩

end DCAG.LineBundle
