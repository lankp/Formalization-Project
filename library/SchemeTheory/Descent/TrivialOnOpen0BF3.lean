/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/TrivialOnOpen0BF3.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import Preliminaries.SheavesOfModules.Invertible
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Triviality of a sheaf of modules under pullback, and the faces of a fibre product

Let `f : X ⟶ S` and `g : Y ⟶ S` be morphisms of schemes with sections `σ` of `f` and `τ` of
`g`, let `P = X ×_S Y`, let `p : P ⟶ S` be the structure morphism, and let `L` be a sheaf of
modules on `P`. [Stacks, Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3) asserts that `L`
is trivial over some open neighbourhood of a point `s ∈ S` as soon as `L` is invertible, `f`
and `g` are flat, proper and of finite presentation with universally invariant structure
sheaf, and the three restrictions of `L` to the face `1 × τ : X ⟶ P`, to the face
`σ × 1 : Y ⟶ P` and to the fibre `P ×_S Spec κ(s)` are trivial.

This file proves the statements around that tag which follow from the fact that pullback of
sheaves of modules carries a trivial module to a trivial module: `f^* 𝒪_Y ≅ 𝒪_X` for every
morphism of ringed spaces, which is `RingedSpaceModuleAdjunction.modulePullbackUnitIso`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback`: the pullback of a trivial sheaf
  of modules along a morphism of ringed spaces is trivial. Its scheme spelling is
  `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback_scheme`.
* `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback_of_comp` and its scheme spelling
  `AlgebraicGeometry.SheafOfModules.isTrivial_modulePullback_scheme_of_comp`: if the pullback
  of `L` along `b` is trivial and `a ≫ b = c`, then the pullback of `L` along `c` is trivial.

## Implementation notes

Triviality is `AlgebraicGeometry.SheafOfModules.IsTrivial`, which is `Nonempty` of an
isomorphism with the structure sheaf viewed as a module over itself. Pullback is
`RingedSpaceModuleAdjunction.modulePullback`, which consumes a morphism of ringed spaces; a
morphism of schemes is fed to it through `Scheme.Hom.toLRSHom` and
`LocallyRingedSpace.Hom.toShHom`. The sheaf of rings indexing the modules on a scheme `X` is
`structureSheafRing X.toRingedSpace`, which is the same term as
`DCAG.SheafOfModules.TensorSheafification.structureSheaf` at `X.presheaf`; the two spellings
are interchangeable without a cast.

`isTrivial_modulePullback_of_comp` takes the factorisation `a ≫ b = c` as a hypothesis rather
than pulling it apart, so that callers never have to produce an `eqToIso` between pullback
functors: the equation is eliminated by `subst` inside a proof of a `Prop`, and the transport
is carried by `RingedSpaceModuleAdjunction.modulePullbackComp`.

## References

* [Stacks Project, Tag 0BF3](https://stacks.math.columbia.edu/tag/0BF3)
* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- **Pullback preserves triviality.** The pullback of a sheaf of modules isomorphic to the
structure sheaf is isomorphic to the structure sheaf, for every morphism of ringed spaces. -/
theorem isTrivial_modulePullback {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)
    {L : _root_.SheafOfModules.{u} (structureSheafRing Y)}
    (hL : Nonempty (L ≅ _root_.SheafOfModules.unit (structureSheafRing Y))) :
    Nonempty ((modulePullback h).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) :=
  ⟨(modulePullback h).mapIso hL.some ≪≫
    RingedSpaceModuleAdjunction.modulePullbackUnitIso h⟩

/-- **Triviality of a restriction passes to a further restriction.** If `c` factors as
`a ≫ b` and the pullback of `L` along `b` is trivial, then so is the pullback of `L` along `c`. -/
theorem isTrivial_modulePullback_of_comp {X Y Z : RingedSpace.{u, u}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (hc : a ≫ b = c)
    {L : _root_.SheafOfModules.{u} (structureSheafRing Z)}
    (hL : Nonempty ((modulePullback b).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing Y))) :
    Nonempty ((modulePullback c).obj L ≅ _root_.SheafOfModules.unit (structureSheafRing X)) := by
  subst hc
  exact ⟨(RingedSpaceModuleAdjunction.modulePullbackComp a b).app L ≪≫
    (isTrivial_modulePullback a hL).some⟩

end AlgebraicGeometry.SheafOfModules

end
