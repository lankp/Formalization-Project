/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/UliftTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract

/-!
# Flatness of a morphism of sheaves of rings as flatness of a module

A morphism `f : 𝒪 ⟶ 𝒪'` of sheaves of commutative rings is flat if and only if the lift of `𝒪'` to a
universe that contains the site is flat over the lift of `𝒪`.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.uliftRestrictedUnit`: the lift of `𝒪'` as a module over the lift
  of `𝒪`.
* `AlgebraicGeometry.SheafOfModules.IsFlatULift`: flatness of a sheaf of modules over the lift of
  `𝒪`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFlatMapULift_of_isFlatULift_of_iso`: `f` is flat if
  `uliftRestrictedUnit f` is isomorphic to a flat module.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace AlgebraicGeometry.SheafOfModules

/-- The target of a morphism of sheaves of commutative rings, lifted to a universe that contains the
site, as a module over the lifted source. -/
noncomputable abbrev uliftRestrictedUnit.{w', u', v'} {C : Type u'} [Category.{v'} C]
    {J : GrothendieckTopology C} {O O' : Sheaf J CommRingCat.{w'}} (f : O ⟶ O') :
    _root_.SheafOfModules.{max w' u' v'}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', max w' u' v'}
        ((sheafULift.{w', u', v'} J).obj O)) :=
  (_root_.SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat.{max w' u' v'} RingCat.{max w' u' v'})).map
      ((sheafULift.{w', u', v'} J).map f))).obj
    (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', max w' u' v'}
        ((sheafULift.{w', u', v'} J).obj O')))

/-- Flatness of a sheaf of modules over a sheaf of commutative rings whose sections are lifted to a
universe that contains the site. -/
abbrev IsFlatULift.{w', u', v'} {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{w'}}
    (M : _root_.SheafOfModules.{max w' u' v'}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u', v', max w' u' v'}
        ((sheafULift.{w', u', v'} J).obj O))) : Prop := by
  letI : HasSheafify J AddCommGrpCat.{max w' u' v'} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max w' u' v', v', u'} J
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max w' u' v'} :=
    wEqualsLocallyBijective_addCommGrpCat.{max w' u' v', u', v'} J
  exact IsFlat.{v', u', max w' u' v', max w' u' v'} M

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O O' : Sheaf J CommRingCat.{w}}

/-- A morphism of sheaves of commutative rings is flat if its lifted target is isomorphic to a flat
module over the lifted source. -/
theorem isFlatMapULift_of_isFlatULift_of_iso (f : O ⟶ O')
    {M : _root_.SheafOfModules.{max w u v}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, max w u v} ((sheafULift.{w, u, v} J).obj O))}
    (hM : IsFlatULift.{w, u, v} M) (e : M ≅ uliftRestrictedUnit.{w, u, v} f) :
    IsFlatMapULift.{w, u, v} f := by
  let : HasSheafify J AddCommGrpCat.{max w u v} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max w u v, v, u} J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{max w u v} :=
    wEqualsLocallyBijective_addCommGrpCat.{max w u v, u, v} J
  exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _ e hM

end AlgebraicGeometry.SheafOfModules

end
