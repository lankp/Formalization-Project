/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackModulesComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
import Preliminaries.Tags.StacksAttribute

/-!
# Pullbacks of modules along a composition of morphisms of ringed topoi

## References

* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.RingedToposHom

universe w w' w'' v u v' u' v'' u''

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- The pullback of modules along `g ∘ f` is `g^*` followed by `f^*`. -/
@[stacks 03D6 "part (2), pseudo-functoriality: the pullback of a composite of morphisms of
ringed topoi is the composite of the pullbacks"]
def pullbackModulesCompIso (f : RingedToposHom X Y) (g : RingedToposHom Y Z) :
    (g.comp f).toModulesHom.pullbackModules ≅
      g.toModulesHom.pullbackModules ⋙ f.toModulesHom.pullbackModules :=
  ((pullbackAdjPushforwardModules (g.comp f)).ofNatIsoRight
      (pushforwardModulesCompIso f g)).leftAdjointUniq
    ((pullbackAdjPushforwardModules g).comp (pullbackAdjPushforwardModules f))

/-- The isomorphism `(g ∘ f)^* ≅ f^* ∘ g^*` corresponds to `(g ∘ f)_* ≅ g_* ∘ f_*`. -/
@[stacks 03D8 "pullback canonicity"]
theorem conjugateEquiv_pullbackModulesCompIso_hom (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) :
    conjugateEquiv ((pullbackAdjPushforwardModules g).comp (pullbackAdjPushforwardModules f))
        (pullbackAdjPushforwardModules (g.comp f)) (pullbackModulesCompIso f g).hom =
      (pushforwardModulesCompIso f g).inv :=
  DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom _ _ _

add_to_stacks 03D8 "pushforward"
  AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso

add_to_stacks 03D8 "pushforward canonicity"
  AlgebraicGeometry.RingedToposHom.pushforwardModulesCompIso_underlying

add_to_stacks 03D8 "pullback"
  AlgebraicGeometry.RingedToposHom.pullbackModulesCompIso

end AlgebraicGeometry.RingedToposHom
