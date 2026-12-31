/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/Trivialization/RingedToposId.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback

/-!
# The identity morphism of a ringed topos

## Main definitions

* `AlgebraicGeometry.RingedToposHom.id`: the identity morphism of a ringed topos.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback (pullbackCommRingSheafFunctorId)

universe v u w

namespace AlgebraicGeometry

namespace RingedToposHom

variable (X : RingedTopos.{v, u, w})
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The identity morphism of a ringed topos: the identity morphism of the underlying topos,
with the inverse of the comparison of the direct image along it with the identity functor as
structure map. -/
noncomputable def id : RingedToposHom X X where
  toToposHom :=
    { pushforward := 𝟭 X.Topos
      inverseImage := 𝟭 X.Topos
      adj := Adjunction.id
      preservesFiniteLimits := inferInstance }
  fSharp := (pullbackCommRingSheafFunctorId X.J).inv.app X.O

/-- The direct image of the identity morphism of a ringed topos is the identity functor. -/
@[simp]
theorem id_toToposHom_pushforward : (id X).toToposHom.pushforward = 𝟭 X.Topos := rfl

/-- The inverse image of the identity morphism of a ringed topos is the identity functor. -/
@[simp]
theorem id_toToposHom_inverseImage : (id X).toToposHom.inverseImage = 𝟭 X.Topos := rfl

end RingedToposHom

end AlgebraicGeometry

end
