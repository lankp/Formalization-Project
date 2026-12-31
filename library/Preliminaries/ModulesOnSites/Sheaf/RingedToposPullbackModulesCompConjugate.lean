/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackModulesCompConjugate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.MateTransportedAdjunctions
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphismModules

/-!
# Pullbacks along a composition and 2-isomorphisms

## References

* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public section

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

/-- The isomorphism `f^* g^* ≅ h^*` of a 2-isomorphism `g ∘ f ≅ h` is conjugate to `h_* ≅ g_* f_*`.
-/
theorem conjugateEquiv_pullbackModulesCompIso_inv_comp (f : RingedToposHom X Y)
    (g : RingedToposHom Y Z) {h : RingedToposHom X Z} (t : TwoIso (g.comp f) h) :
    conjugateEquiv (pullbackAdjPushforwardModules h)
        ((pullbackAdjPushforwardModules g).comp (pullbackAdjPushforwardModules f))
        ((pullbackModulesCompIso f g).inv ≫ t.pullbackModulesIso.hom) =
      t.pushforwardModulesIso.inv ≫ (pushforwardModulesCompIso f g).hom := by
  rw [← conjugateEquiv_comp _ (pullbackAdjPushforwardModules (g.comp f)), TwoIso.pullbackModulesIso,
    DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom, pullbackModulesCompIso,
    Adjunction.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_inv]

end AlgebraicGeometry.RingedToposHom
