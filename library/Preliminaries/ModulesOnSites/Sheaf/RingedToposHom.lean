/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction

/-!
# Morphisms of ringed topoi

## Main definitions

* `AlgebraicGeometry.RingedToposHom`: a morphism of topoi `f` with a morphism of sheaves of
  commutative rings `O_D ⟶ f_*O_C`.
* `AlgebraicGeometry.RingedToposHom.fSharpInverseImage`: the adjoint morphism `f⁻¹O_D ⟶ O_C`.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe v u w v' u' w'

namespace AlgebraicGeometry

/-- A morphism of ringed topoi: a morphism of topoi with a morphism from the structure sheaf of the
target to the direct image of the structure sheaf of the source. -/
@[stacks 01D3 "part (2): morphisms of ringed topoi",
  sga "4 Vbis 1.3.2" "absolute case (D = pt)",
  sga "4 IV 13.1"]
structure RingedToposHom (X : RingedTopos.{v, u, w}) (Y : RingedTopos.{v', u', w'})
    [X.J.HasSheafCompose (forget RingCat.{w})]
    [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})] where
  /-- The underlying morphism of topoi. -/
  toToposHom : MorphismOfTopoi X.Topos Y.Topos
  /-- The direct-image form of the structure morphism, `f♯ : O_D ⟶ f_*O_C`. -/
  fSharp : Y.O ⟶ (pushforwardCommRingFunctor toToposHom).obj X.O

namespace RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The inverse-image form `f⁻¹O_D ⟶ O_C` of the structure map, obtained from `f♯` through the
adjunction between the inverse image and the direct image of sheaves of commutative rings. -/
noncomputable def fSharpInverseImage :
    (inverseImageCommRingFunctor f.toToposHom).obj Y.O ⟶ X.O :=
  ((commRingImageAdjunction f.toToposHom).homEquiv Y.O X.O).symm f.fSharp

end RingedToposHom

end AlgebraicGeometry
