/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/RingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom

/-!
# Flat morphisms of ringed topoi

A morphism `f : (Sh(C), 𝒪_X) ⟶ (Sh(D), 𝒪_Y)` of ringed topoi is flat if `f⁻¹𝒪_Y ⟶ 𝒪_X` is a flat
morphism of sheaves of rings.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.IsFlat`: flatness of a morphism of ringed topoi.

## Implementation notes

Flatness is `AlgebraicGeometry.SheafOfModules.IsFlatMapULift`, so the universe of the sections is
independent of the universes of the site.

## References

* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w v' u' w'

namespace AlgebraicGeometry.RingedToposHom

/-- A morphism of ringed topoi is flat if the inverse-image form `f⁻¹𝒪_Y ⟶ 𝒪_X` of its structure map
is flat. -/
@[stacks 04JB "flat morphisms of ringed topoi",
  sga "4 Vbis 2.4.3.1" "non-fibered case",
  sga "4 V 1.8" "left flat"]
abbrev IsFlat {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
    [X.J.HasSheafCompose (forget RingCat.{w})]
    [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    (f : RingedToposHom X Y) : Prop :=
  SheafOfModules.IsFlatMapULift f.fSharpInverseImage

end AlgebraicGeometry.RingedToposHom

end
