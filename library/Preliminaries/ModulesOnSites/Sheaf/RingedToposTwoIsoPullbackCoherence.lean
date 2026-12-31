/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposTwoIsoPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Localization.LocalizedRepresentableSquare
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesCompAssoc
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphismModules

/-!
# 2-isomorphisms of morphisms of ringed topoi on sheaves of modules
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom.TwoIso

universe v u w v' u' w' v'' u'' w'' v₃ u₃ w₃

section Modules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]

/-- The isomorphism of direct images of a composition of 2-isomorphisms is the composition. -/
theorem pushforwardModulesIso_trans {f g h : RingedToposHom X Y} (s : TwoIso f g)
    (s' : TwoIso g h) :
    (s.trans s').pushforwardModulesIso = s.pushforwardModulesIso ≪≫ s'.pushforwardModulesIso := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ hom_ext_moduleSheafFunctor ?_))
  exact ((Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map_comp
    (s.pushforwardModulesIso.hom.app M) (s'.pushforwardModulesIso.hom.app M)).symm

/-- The isomorphism `(g ∘ f)_* ≅ g_* f_*` is natural in `f`. -/
theorem pushforwardModulesIso_whiskerRight_inv {f₁ f₂ : RingedToposHom X Y} (s : TwoIso f₁ f₂)
    (g : RingedToposHom Y Z) :
    (s.whiskerRight g).pushforwardModulesIso.inv ≫ (pushforwardModulesCompIso f₁ g).hom =
      (pushforwardModulesCompIso f₂ g).hom ≫
        Functor.whiskerRight s.pushforwardModulesIso.inv (pushforwardModules g) := by
  refine NatTrans.ext (funext fun M ↦ hom_ext_moduleSheafFunctor ?_)
  exact ((Sheaf.moduleSheafFunctor _).map_comp _ _).trans
    ((Sheaf.moduleSheafFunctor _).map_comp _ _).symm

/-- The isomorphism `(g ∘ f)_* ≅ g_* f_*` is natural in `g`. -/
theorem pushforwardModulesIso_whiskerLeft_inv (f : RingedToposHom X Y)
    {g₁ g₂ : RingedToposHom Y Z} (s : TwoIso g₁ g₂) :
    (s.whiskerLeft f).pushforwardModulesIso.inv ≫ (pushforwardModulesCompIso f g₁).hom =
      (pushforwardModulesCompIso f g₂).hom ≫
        Functor.whiskerLeft (pushforwardModules f) s.pushforwardModulesIso.inv := by
  refine NatTrans.ext (funext fun M ↦ hom_ext_moduleSheafFunctor ?_)
  exact ((Sheaf.moduleSheafFunctor _).map_comp _ _).trans
    ((Sheaf.moduleSheafFunctor _).map_comp _ _).symm

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

omit [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The isomorphism of pullbacks of a 2-isomorphism is conjugate to the inverse of that of direct
images. -/
theorem conjugateEquiv_pullbackModulesIso_hom {f g : RingedToposHom X Y} (s : TwoIso f g) :
    conjugateEquiv (pullbackAdjPushforwardModules g) (pullbackAdjPushforwardModules f)
        s.pullbackModulesIso.hom = s.pushforwardModulesIso.inv :=
  DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom _ _ _

omit [HasWeakSheafify Y.J AddCommGrpCat] [Y.J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The isomorphism of pullbacks of a composition of 2-isomorphisms is the composition. -/
theorem pullbackModulesIso_trans {f g h : RingedToposHom X Y} (s : TwoIso f g)
    (s' : TwoIso g h) :
    (s.trans s').pullbackModulesIso = s.pullbackModulesIso ≪≫ s'.pullbackModulesIso := by
  refine Iso.ext ((conjugateEquiv (pullbackAdjPushforwardModules h)
    (pullbackAdjPushforwardModules f)).injective ?_)
  rw [Iso.trans_hom, ← conjugateEquiv_comp _ (pullbackAdjPushforwardModules g),
    conjugateEquiv_pullbackModulesIso_hom, conjugateEquiv_pullbackModulesIso_hom,
    conjugateEquiv_pullbackModulesIso_hom, pushforwardModulesIso_trans, Iso.trans_inv]

/-- The isomorphism `f^* g^* ≅ (g ∘ f)^*` is natural in `f`. -/
theorem pullbackModulesCompIso_inv_whiskerRight {f₁ f₂ : RingedToposHom X Y} (s : TwoIso f₁ f₂)
    (g : RingedToposHom Y Z) :
    (pullbackModulesCompIso f₁ g).inv ≫ (s.whiskerRight g).pullbackModulesIso.hom =
      Functor.whiskerLeft g.toModulesHom.pullbackModules s.pullbackModulesIso.hom ≫
        (pullbackModulesCompIso f₂ g).inv := by
  apply (conjugateEquiv (pullbackAdjPushforwardModules (g.comp f₂))
    ((pullbackAdjPushforwardModules g).comp (pullbackAdjPushforwardModules f₁))).injective
  rw [← conjugateEquiv_comp _ (pullbackAdjPushforwardModules (g.comp f₁)),
    ← conjugateEquiv_comp _ ((pullbackAdjPushforwardModules g).comp
      (pullbackAdjPushforwardModules f₂)),
    conjugateEquiv_pullbackModulesIso_hom, conjugateEquiv_pullbackModulesCompIso_inv,
    conjugateEquiv_pullbackModulesCompIso_inv, conjugateEquiv_whiskerLeft,
    conjugateEquiv_pullbackModulesIso_hom]
  exact pushforwardModulesIso_whiskerRight_inv s g

/-- The isomorphism `f^* g^* ≅ (g ∘ f)^*` is natural in `g`. -/
theorem pullbackModulesCompIso_inv_whiskerLeft (f : RingedToposHom X Y)
    {g₁ g₂ : RingedToposHom Y Z} (s : TwoIso g₁ g₂) :
    (pullbackModulesCompIso f g₁).inv ≫ (s.whiskerLeft f).pullbackModulesIso.hom =
      Functor.whiskerRight s.pullbackModulesIso.hom f.toModulesHom.pullbackModules ≫
        (pullbackModulesCompIso f g₂).inv := by
  apply (conjugateEquiv (pullbackAdjPushforwardModules (g₂.comp f))
    ((pullbackAdjPushforwardModules g₁).comp (pullbackAdjPushforwardModules f))).injective
  rw [← conjugateEquiv_comp _ (pullbackAdjPushforwardModules (g₁.comp f)),
    ← conjugateEquiv_comp _ ((pullbackAdjPushforwardModules g₂).comp
      (pullbackAdjPushforwardModules f)),
    conjugateEquiv_pullbackModulesIso_hom, conjugateEquiv_pullbackModulesCompIso_inv,
    conjugateEquiv_pullbackModulesCompIso_inv, conjugateEquiv_whiskerRight,
    conjugateEquiv_pullbackModulesIso_hom]
  exact pushforwardModulesIso_whiskerLeft_inv f s

end Modules

end AlgebraicGeometry.RingedToposHom.TwoIso
