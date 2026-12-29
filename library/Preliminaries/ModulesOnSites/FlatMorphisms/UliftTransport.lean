/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/UliftTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract

/-!
# Flatness of a morphism of sheaves of rings, as flatness of one sheaf of modules

Flatness of a morphism `f : O ⟶ O'` of sheaves of commutative rings is flatness of `O'` as an
`O`-module.  When the universe of sections does not contain the site, this is asserted after the
universe lift `AlgebraicGeometry.SheafOfModules.sheafULift`, and the module in question is the
lifted `O'` restricted along the lifted `f`.  That module is named here, and flatness of a
sheaf of modules is shown to depend only on its isomorphism class, so that flatness of `f` can
be read off any module isomorphic to it — for instance the sheafification of a presheaf of
modules known to be objectwise flat.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.uliftRestrictedUnit`: the lifted target of a morphism of
  sheaves of commutative rings, as a module over the lifted source.
* `AlgebraicGeometry.SheafOfModules.IsFlatULift`: flatness of a sheaf of modules over a lifted
  sheaf of commutative rings.

## Main results

* `AlgebraicGeometry.SheafOfModules.isFlatMapULift_of_isFlatULift_of_iso`: a morphism of sheaves
  of commutative rings is flat as soon as some flat module is isomorphic to that one.

## References

* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u v

namespace AlgebraicGeometry.SheafOfModules

/-- The target of a morphism of sheaves of commutative rings, lifted into a universe containing
the site and viewed as a module over the lifted source by restriction of scalars. -/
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

/-- Flatness of a sheaf of modules over a sheaf of commutative rings whose sections have been
lifted into a universe containing the site, where the tensor product of sheaves of modules is
available. -/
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

/-- **A morphism of sheaves of commutative rings is flat as soon as some flat sheaf of modules
is isomorphic to its lifted target.**  This is the form in which objectwise flatness of a
presheaf of modules, passed through its sheafification, yields flatness of the morphism. -/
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
