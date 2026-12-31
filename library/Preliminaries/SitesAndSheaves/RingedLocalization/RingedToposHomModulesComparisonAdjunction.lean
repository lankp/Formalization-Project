/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingedLocalization/RingedToposHomModulesComparisonAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# The adjunctions of the two morphisms of ringed topoi of modules

The data `f.toModulesHom` and `f.toRingedToposModulesHom` of a morphism of ringed topoi `f` are
equal. The isomorphisms of their direct images of sheaves of modules with that of `f` agree, and
the isomorphism of their inverse images from the uniqueness of left adjoints is the one of the
equality.

## Main results

* `AlgebraicGeometry.RingedToposHom.pushforwardModulesIso_hom_app_comp_eqToHom`: the statement on
  direct images.
* `DCAG.Sheaves.RingedToposModules.leftAdjointUniq_ofNatIsoRight_eq_eqToIso`: the statement on
  inverse images.

## Implementation notes

The two data are equal, but Lean does not see it by unfolding in reasonable time. The statements
use `eqToHom` and, on sections, `HEq`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

/-- The morphism `eqToHom` of sheaves of modules is the identity on sections. -/
private theorem eqToHom_val_app_heq {Y : RingedTopos.{v', u', w'}}
    {M N : _root_.SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (p : M = N) {V : Y.Cᵒᵖ} (y : M.val.obj V) : HEq ((eqToHom p).val.app V y) y := by
  subst p; rfl

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Y.J.HasSheafCompose (forget CommRingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : RingedToposHom X Y)

omit [Y.J.HasSheafCompose (forget CommRingCat)] in
/-- The inverse of `f.toModulesPushforwardIso` is the identity on sections. -/
theorem toModulesPushforwardIso_inv_app_val_app_heq
    (F : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O))) (V : Y.Cᵒᵖ)
    (x : ((pushforwardModules f).obj F).val.obj V) :
    HEq ((f.toModulesPushforwardIso.inv.app F).val.app V x) x :=
  HEq.rfl

omit [Y.J.HasSheafCompose (forget CommRingCat)] in
/-- The isomorphism `f.pushforwardModulesIso` is the identity on sections. -/
theorem pushforwardModulesIso_hom_app_val_app_heq
    (F : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O))) (V : Y.Cᵒᵖ)
    (x : ((DCAG.Sheaves.RingedToposModules.pushforwardModules
      f.toRingedToposModulesHom).obj F).val.obj V) :
    HEq ((f.pushforwardModulesIso.hom.app F).val.app V x) x :=
  (heq_of_eq (congrArg (fun φ ↦ φ.val.app V
    (((_root_.SheafOfModules.restrictScalars
      (ringUnit f.toToposHom ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))).map
      ((pullbackRestrictScalarsIso f.toToposHom.pushforward f.ringFsharpInverseImage).hom.app
        F)).val.app V x))
    (eqToHom_app f.pushforwardModules_eq F))).trans
    (eqToHom_val_app_heq _ _)

omit [Y.J.HasSheafCompose (forget CommRingCat)] in
/-- The isomorphisms of the direct images of sheaves of modules along `f.toModulesHom` and
`f.toRingedToposModulesHom` with that along `f` agree. -/
theorem pushforwardModulesIso_hom_app_comp_eqToHom
    (F : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    f.pushforwardModulesIso.hom.app F ≫ f.toModulesPushforwardIso.inv.app F ≫
      eqToHom (congrArg (fun g : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y ↦
        (DCAG.Sheaves.RingedToposModules.pushforwardModules g).obj F)
        (toModulesHom_eq_toRingedToposModulesHom f)) = 𝟙 _ := by
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  refine ((SheafOfModules.comp_val_app_apply _ _ V x).trans
    (SheafOfModules.comp_val_app_apply _ _ V _)).trans (eq_of_heq ?_)
  exact (eqToHom_val_app_heq _ _).trans
    ((toModulesPushforwardIso_inv_app_val_app_heq f F V _).trans
      (pushforwardModulesIso_hom_app_val_app_heq f F V x))

end AlgebraicGeometry.RingedToposHom

namespace DCAG.Sheaves.RingedToposModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Let `g₁ = g₂` be morphisms of ringed topoi, and let `α` and `i` be isomorphisms of their direct
images of sheaves of modules with one functor `P` that agree up to this equality. Then the
isomorphism of the inverse images from the uniqueness of left adjoints is that of the equality. -/
theorem leftAdjointUniq_ofNatIsoRight_eq_eqToIso {g₁ g₂ : RingedToposHom X Y} (hg : g₁ = g₂)
    {P Q : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      _root_.SheafOfModules.{w'} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))}
    (α : pushforwardModules g₁ ≅ P) (i : pushforwardModules g₂ ≅ P) (p : P = Q)
    (hαi : ∀ F, i.hom.app F ≫ α.inv.app F ≫
      eqToHom (congrArg (fun g : RingedToposHom X Y ↦ (pushforwardModules g).obj F) hg) = 𝟙 _) :
    ((pullbackAdjPushforwardModules g₁).ofNatIsoRight α).leftAdjointUniq
        (((pullbackAdjPushforwardModules g₂).ofNatIsoRight (i ≪≫ eqToIso p)).ofNatIsoRight
          (eqToIso p).symm) =
      eqToIso (congrArg (fun g : RingedToposHom X Y ↦ g.pullbackModules) hg) := by
  subst hg p
  have hβ : i = α := by
    refine Iso.ext (NatTrans.ext (funext fun F ↦ ?_))
    have := hαi F
    rw [eqToHom_refl, Category.comp_id] at this
    have h' := congrArg (· ≫ α.hom.app F) this
    simp only [Category.assoc, Iso.inv_hom_id_app] at h'
    exact h'.trans (Category.id_comp _)
  subst hβ
  have hadj : ((pullbackAdjPushforwardModules g₁).ofNatIsoRight (i ≪≫ eqToIso rfl)).ofNatIsoRight
      (eqToIso rfl).symm = (pullbackAdjPushforwardModules g₁).ofNatIsoRight i := by
    refine Adjunction.ext (NatTrans.ext (funext fun G ↦ ?_))
    simp [Adjunction.ofNatIsoRight]
  rw [hadj]
  exact Iso.ext (by rw [Adjunction.leftAdjointUniq_refl, eqToIso_refl, Iso.refl_hom])

end DCAG.Sheaves.RingedToposModules
