/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaRestrictionSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaSections
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaAffineBase
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Restriction to an open subscheme on sections

Let `j : X ⟶ Y` be an open immersion of schemes. The sections of the restriction of `M` over `W` are
those of `M` over `j(W)`. The inverse image `j^*M`, a left adjoint, is isomorphic to the
restriction.

## Main definitions

* `DCAG.AlgebraicGeometry.RestrictionSections.comparisonIsoApp`: the isomorphism
  `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` of [Stacks Project, Tag 01CD].
* `DCAG.AlgebraicGeometry.RestrictionSections.restrictTensorIso`: the restriction of a tensor
  product to an open subscheme is the tensor product of the restrictions.

## Main results

* `DCAG.AlgebraicGeometry.RestrictionSections.pullbackUnit_eq`: for an open immersion `j`, the unit
  of the adjunction of `j^*` and `j_*` is the restriction of sections, followed by the isomorphism
  of the restriction with `j^*`.
* `DCAG.AlgebraicGeometry.RestrictionSections.restrictTensorIso_hom_restrictUnit_unit_tmul`: the
  isomorphism `restrictTensorIso` maps the restriction of `a ⊗ b` to the tensor of the restrictions
  of `a` and `b`.
* `DCAG.AlgebraicGeometry.RestrictionSections.restrictPushforwardIso_hom_restrictUnit`: on sections,
  the isomorphism `restrictPushforwardIso` of the restriction of `f_*M` to `V` is the restriction
  map of `M`.
* `DCAG.AlgebraicGeometry.RestrictionSections.pullbackRestrictIso_hom_restrictUnit_pullbackUnit`:
  let `η` and `η'` be the units of the adjunctions for `f` and `f ∣_ V`; the isomorphism
  `pullbackRestrictIso` maps the restriction of `η(y)` to `η'` of the restriction of `y`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PresheafOfModules DCAG.RingedSpace
open DCAG.AlgebraicGeometry.AffinePushforward
open scoped TensorProduct
open scoped CategoryTheory.Prod

universe u

namespace DCAG.AlgebraicGeometry.RestrictionSections

/-- The tensor product of modules on a scheme, as a functor of the pair. -/
local macro "tensorFunctor" T:term:max : term =>
  `(Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨($T).toRingedSpace.presheaf, ($T).toRingedSpace.IsSheaf⟩))

section Transport

variable {X : Scheme.{u}}

/-- Restriction in two steps is restriction in one step. -/
private lemma val_map_val_map {N : X.Modules} {W₁ W₂ W₃ : X.Opens} (g : W₁ ⟶ W₂) (h : W₂ ⟶ W₃)
    (k : W₁ ⟶ W₃) (z : N.val.obj (op W₃)) :
    N.val.map g.op (N.val.map h.op z) = N.val.map k.op z :=
  (PresheafOfModules.map_comp_apply N.val h.op g.op z).symm.trans
    (PresheafOfModules.congr_map_apply N.val (Subsingleton.elim _ _) z)

/-- Restrictions between two equal open sets, in both directions, compose to the identity. -/
private lemma val_map_val_map_self {N : X.Modules} {W₁ W₂ : X.Opens} (g : W₁ ⟶ W₂) (h : W₂ ⟶ W₁)
    (z : N.val.obj (op W₂)) : N.val.map h.op (N.val.map g.op z) = z :=
  (val_map_val_map h g (𝟙 _) z).trans (by simp; rfl)

/-- If `a ≫ b = c`, then `b (a x) = c x` on sections. -/
private lemma app_comp_eq {M N P : X.Modules} {a : M ⟶ N} {b : N ⟶ P} {c : M ⟶ P}
    (h : a ≫ b = c) (U : (Opens X)ᵒᵖ) (x : M.val.obj U) :
    Hom.app b.val U (Hom.app a.val U x) = Hom.app c.val U x := by
  subst h
  rfl

/-- The restriction between equal open sets has as left inverse the restriction in the other
direction. -/
lemma val_map_eqToHom_val_map (N : X.Modules) {W₁ W₂ : X.Opens} (e : W₁ = W₂) (g : W₁ ⟶ W₂)
    (z : N.val.obj (op W₂)) :
    N.val.map (eqToHom e.symm).op (N.val.map g.op z) = z :=
  val_map_val_map_self g _ z

/-- The restriction between equal open sets is injective. -/
lemma val_map_injective (N : X.Modules) {W₁ W₂ : X.Opens} (e : W₁ = W₂) (g : W₁ ⟶ W₂)
    {z z' : N.val.obj (op W₂)} (hz : N.val.map g.op z = N.val.map g.op z') : z = z' :=
  (val_map_eqToHom_val_map N e g z).symm.trans
    ((congrArg (N.val.map (eqToHom e.symm).op) hz).trans (val_map_eqToHom_val_map N e g z'))

end Transport

/-- The section `a ⊗ b` of a tensor product restricts to the tensor of the restrictions. -/
lemma tensorSheafUnit_val_map {Z : RingedSpace.{u, u}}
    (A B : SheafOfModules.{u} (structureRingSheaf Z)) {U U' : (Opens Z.carrier)ᵒᵖ} (g : U ⟶ U')
    (a : A.val.obj U) (b : B.val.obj U) :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Z.IsSheaf⟩)).obj
        (A, B)).val.map g (Hom.app
        ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)) U (a ⊗ₜ b)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)) U'
          (A.val.map g a ⊗ₜ B.val.map g b) :=
  (PresheafOfModules.naturality_apply
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)) g (a ⊗ₜ b)).symm.trans
    (congrArg (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Z.presheaf, Z.IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)) U')
        (tensorObj_restrictₛₗ_tmul g a b))

section OpenImmersion

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The unit of the adjunction of restriction and direct image along an open immersion `j` is the
restriction `M(U) ⟶ M(j(j⁻¹U))`. -/
lemma restrictUnit_eq (M : Y.Modules) (U : (Opens Y)ᵒᵖ) (x : M.val.obj U) :
    Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val U x =
      M.val.map (homOfLE (j.image_preimage_le U.unop)).op x := rfl

/-- The image of the preimage of the image of an open is the image of that open. -/
lemma image_preimage_image (W : X.Opens) : j ''ᵁ (j ⁻¹ᵁ (j ''ᵁ W)) = j ''ᵁ W := by
  rw [j.preimage_image_eq]

/-- If `U` is contained in the image of `j`, then every section of the restriction of `M` over
`j⁻¹U` is the restriction of a section over `U`. -/
lemma exists_restrictUnit_eq (M : Y.Modules) (U : Y.Opens) (hU : j ''ᵁ (j ⁻¹ᵁ U) = U)
    (x' : ((Scheme.Modules.restrictFunctor j).obj M).val.obj (op (j ⁻¹ᵁ U))) :
    ∃ x : M.val.obj (op U),
      Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val (op U) x = x' :=
  ⟨M.val.map (eqToHom hU.symm).op x', (restrictUnit_eq j M (op U) _).trans
    (val_map_val_map_self (N := M) _ _ x')⟩

/-- The restriction of sections along `j` is natural in the module. -/
lemma restrictUnit_naturality {M N : Y.Modules} (φ : M ⟶ N) (U : (Opens Y)ᵒᵖ)
    (x : M.val.obj U) :
    Hom.app ((Scheme.Modules.restrictFunctor j).map φ).val ((Opens.map j.base).op.obj U)
        (Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val U x) =
      Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app N).val U (Hom.app φ.val U x) :=
  app_comp_eq ((Scheme.Modules.restrictAdjunction j).unit.naturality φ).symm U x

/-- For an open immersion `j`, the unit of the adjunction of `j^*` and `j_*` is the restriction of
sections, followed by the isomorphism of the restriction with `j^*`. -/
lemma pullbackUnit_eq (M : Y.Modules) (U : (Opens Y)ᵒᵖ) (x : M.val.obj U) :
    pullbackUnit j.toLRSHom.toShHom M U x =
      Hom.app ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M).val
        ((Opens.map j.base).op.obj U)
        (Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val U x) :=
  (app_comp_eq (Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) M) U x).symm

/-- The isomorphism of `j^*` with the restriction maps the unit of the adjunction of `j^*` and `j_*`
to the restriction of sections. -/
lemma restrictFunctorIsoPullback_inv_pullbackUnit (M : Y.Modules) (U : (Opens Y)ᵒᵖ)
    (x : M.val.obj U) :
    Hom.app ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).val
        ((Opens.map j.base).op.obj U) (pullbackUnit j.toLRSHom.toShHom M U x) =
      Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val U x :=
  (congrArg (Hom.app ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).val
    ((Opens.map j.base).op.obj U)) (pullbackUnit_eq j M U x)).trans
    (app_comp_eq ((Scheme.Modules.restrictFunctorIsoPullback j).hom_inv_id_app M) _ _)

end OpenImmersion

/-- The isomorphism `f^*(A ⊗ B) ≅ f^*A ⊗ f^*B` of [Stacks Project, Tag 01CD]. -/
def comparisonIsoApp {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj
        ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩)).obj (A, B)) ≅
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).obj
          ((pullbackFunctor f).obj A, (pullbackFunctor f).obj B) :=
  haveI : IsIso (comparison f A B) := comparison_isIso f A B
  asIso (comparison f A B)

/-- The isomorphism `comparisonIsoApp` is the canonical map. -/
@[simp]
lemma comparisonIsoApp_hom {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (A B : SheafOfModules.{u} (structureRingSheaf Y)) :
    (comparisonIsoApp f A B).hom = comparison f A B := rfl

section Tensor

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The restriction of a tensor product to an open subscheme is the tensor product of the
restrictions. -/
def restrictTensorIso (A B : Y.Modules) :
    (Scheme.Modules.restrictFunctor j).obj
        ((tensorFunctor Y).obj (A, B)) ≅
      (tensorFunctor X).obj
        ((Scheme.Modules.restrictFunctor j).obj A, (Scheme.Modules.restrictFunctor j).obj B) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app
      ((tensorFunctor Y).obj (A, B)) ≪≫
    comparisonIsoApp j.toLRSHom.toShHom A B ≪≫
      (tensorFunctor X).mapIso (Iso.prod ((Scheme.Modules.restrictFunctorIsoPullback j).app A).symm
          ((Scheme.Modules.restrictFunctorIsoPullback j).app B).symm)

/-- The isomorphism `restrictTensorIso` maps the restriction of `a ⊗ b` to the tensor of the
restrictions of `a` and `b`. -/
lemma restrictTensorIso_hom_restrictUnit_unit_tmul (A B : Y.Modules) (U : (Opens Y)ᵒᵖ)
    (a : A.val.obj U) (b : B.val.obj U) :
    Hom.app (restrictTensorIso j A B).hom.val ((Opens.map j.base).op.obj U)
        (Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app
            ((tensorFunctor Y).obj (A, B))).val U
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
              (PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) A.val B.val)) U
              (a ⊗ₜ b))) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
          ((Scheme.Modules.restrictFunctor j).obj A).val
          ((Scheme.Modules.restrictFunctor j).obj B).val)) ((Opens.map j.base).op.obj U)
        (Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app A).val U a ⊗ₜ
          Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app B).val U b) := by
  refine Eq.trans (PresheafOfModules.comp_app_apply
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app
      ((tensorFunctor Y).obj (A, B))).val
    ((comparisonIsoApp j.toLRSHom.toShHom A B).hom ≫
      (tensorFunctor X).map (Iso.prod ((Scheme.Modules.restrictFunctorIsoPullback j).app A).symm
          ((Scheme.Modules.restrictFunctorIsoPullback j).app B).symm).hom).val _ _) ?_
  refine Eq.trans (congrArg _ (pullbackUnit_eq j
    ((tensorFunctor Y).obj (A, B)) U
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) A.val B.val)) U
        (a ⊗ₜ b))).symm) ?_
  refine Eq.trans (PresheafOfModules.comp_app_apply
    (comparisonIsoApp j.toLRSHom.toShHom A B).hom.val
    ((tensorFunctor X).map (Iso.prod ((Scheme.Modules.restrictFunctorIsoPullback j).app A).symm
        ((Scheme.Modules.restrictFunctorIsoPullback j).app B).symm).hom).val _ _) ?_
  refine Eq.trans (congrArg _ (DCAG.RingedSpace.comparison_pullbackUnit_unit_tmul
    j.toLRSHom.toShHom A B U a b)) ?_
  refine Eq.trans (tensorSheaf_map_unit_tmul X.toRingedSpace
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app A)
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app B) _ _ _) ?_
  exact congrArg₂ (fun p q ↦ Hom.app
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
      ((Scheme.Modules.restrictFunctor j).obj A).val
      ((Scheme.Modules.restrictFunctor j).obj B).val)) ((Opens.map j.base).op.obj U) (p ⊗ₜ q))
    (restrictFunctorIsoPullback_inv_pullbackUnit j A U a)
    (restrictFunctorIsoPullback_inv_pullbackUnit j B U b)

/-- The restriction maps of `M|_X` are those of `M`. -/
lemma restrictFunctor_val_map (M : Y.Modules) {W W' : X.Opens} (g : W' ⟶ W)
    (z : ((Scheme.Modules.restrictFunctor j).obj M).val.obj (op W)) :
    ((Scheme.Modules.restrictFunctor j).obj M).val.map g.op z =
      M.val.map (j.opensFunctor.map g).op z := rfl

/-- Over an open set `j(W)`, the restriction of sections along `j` is the restriction map of `M|_X`
from `W` to `j⁻¹(j(W))`. -/
lemma restrictUnit_eq_val_map (M : Y.Modules) (W : X.Opens) (z : M.val.obj (op (j ''ᵁ W))) :
    Hom.app ((Scheme.Modules.restrictAdjunction j).unit.app M).val (op (j ''ᵁ W)) z =
      ((Scheme.Modules.restrictFunctor j).obj M).val.map
        (eqToHom (j.preimage_image_eq W)).op z :=
  (restrictUnit_eq j M (op (j ''ᵁ W)) z).trans
    (PresheafOfModules.congr_map_apply M.val (Subsingleton.elim _ _) z)

/-- For sections `a` and `b` over `j(W)`, the isomorphism `restrictTensorIso` maps `a ⊗ b` to
`a ⊗ b`. -/
lemma restrictTensorIso_hom_unit_tmul (A B : Y.Modules) (W : X.Opens)
    (a : A.val.obj (op (j ''ᵁ W))) (b : B.val.obj (op (j ''ᵁ W))) :
    Hom.app (restrictTensorIso j A B).hom.val (op W)
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
            (PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) A.val B.val))
            (op (j ''ᵁ W)) (a ⊗ₜ b)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
          ((Scheme.Modules.restrictFunctor j).obj A).val
          ((Scheme.Modules.restrictFunctor j).obj B).val)) (op W) (a ⊗ₜ b) := by
  refine val_map_injective _ (j.preimage_image_eq W) (eqToHom (j.preimage_image_eq W)) ?_
  refine Eq.trans (PresheafOfModules.naturality_apply (restrictTensorIso j A B).hom.val
    (eqToHom (j.preimage_image_eq W)).op
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) A.val B.val)) (op (j ''ᵁ W))
        (a ⊗ₜ b))).symm ?_
  refine Eq.trans (congrArg (Hom.app (restrictTensorIso j A B).hom.val
      (op (j ⁻¹ᵁ (j ''ᵁ W))))
    (restrictUnit_eq_val_map j
        ((tensorFunctor Y).obj (A, B)) W
      (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).unit.app
          (PresheafOfModules.tensorObj (O := Y.toRingedSpace.presheaf) A.val B.val)) (op (j ''ᵁ W))
          (a ⊗ₜ b))).symm) ?_
  refine Eq.trans (restrictTensorIso_hom_restrictUnit_unit_tmul j A B (op (j ''ᵁ W)) a b) ?_
  refine Eq.trans (congrArg₂
      (fun p q ↦ Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf)
      ((Scheme.Modules.restrictFunctor j).obj A).val
      ((Scheme.Modules.restrictFunctor j).obj B).val)) (op (j ⁻¹ᵁ (j ''ᵁ W))) (p ⊗ₜ q))
    (restrictUnit_eq_val_map j A W a) (restrictUnit_eq_val_map j B W b)) ?_
  exact (tensorSheafUnit_val_map ((Scheme.Modules.restrictFunctor j).obj A)
    ((Scheme.Modules.restrictFunctor j).obj B) (eqToHom (j.preimage_image_eq W)).op a b).symm

end Tensor

section Restrict

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- For an open set `W` of `S`, the open set `(f ∣_ V)⁻¹(W ∩ V)` of `X` is contained in `f⁻¹(W)`. -/
lemma image_restrict_preimage_le (W : S.Opens) :
    (f ⁻¹ᵁ V).ι ''ᵁ ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W)) ≤ f ⁻¹ᵁ W := by
  rw [image_morphismRestrict_preimage f V (V.ι ⁻¹ᵁ W)]
  exact fun z hz ↦ V.ι.image_preimage_le W hz

/-- On sections, the isomorphism `restrictPushforwardIso` of the restriction of `f_*M` to `V` is the
restriction map of `M`. -/
lemma restrictPushforwardIso_hom_restrictUnit (M : X.Modules) (W : S.Opens)
    (w : ((Scheme.Modules.pushforward f).obj M).val.obj (op W)) :
    Hom.app ((restrictPushforwardIso f V).hom.app M).val (op (V.ι ⁻¹ᵁ W))
        (Hom.app ((Scheme.Modules.restrictAdjunction V.ι).unit.app
          ((Scheme.Modules.pushforward f).obj M)).val (op W) w) =
      M.val.map (homOfLE (image_restrict_preimage_le f V W)).op w :=
  val_map_val_map (N := M) _ _ _ w

/-- The inverse images of `W` under `(f⁻¹V).ι ≫ f` and `(f ∣_ V) ≫ V.ι` agree, as an inclusion. -/
lemma preimage_comp_le (W : S.Opens) :
    ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ W ≤ ((f ∣_ V) ≫ V.ι) ⁻¹ᵁ W := by
  rw [morphismRestrict_ι]

/-- Let `η` and `η'` be the units of the adjunctions for `f` and `f ∣_ V`. The isomorphism
`pullbackRestrictIso` maps the restriction of `η(y)` to `η'` of the restriction of `y`. -/
lemma pullbackRestrictIso_hom_restrictUnit_pullbackUnit (H : S.Modules) (W : S.Opens)
    (y : H.val.obj (op W)) :
    Hom.app ((pullbackRestrictIso f V).hom.app H).val (op (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ W))
        (Hom.app ((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ V).ι).unit.app
            ((Scheme.Modules.pullback f).obj H)).val (op (f ⁻¹ᵁ W))
          (pullbackUnit f.toLRSHom.toShHom H (op W) y)) =
      ((Scheme.Modules.pullback (f ∣_ V)).obj
            ((Scheme.Modules.restrictFunctor V.ι).obj H)).val.map
          (homOfLE (preimage_comp_le f V W)).op
        (pullbackUnit (f ∣_ V).toLRSHom.toShHom ((Scheme.Modules.restrictFunctor V.ι).obj H)
          (op (V.ι ⁻¹ᵁ W))
          (Hom.app ((Scheme.Modules.restrictAdjunction V.ι).unit.app H).val (op W) y)) := by
  refine (app_comp_eq (Adjunction.unit_leftAdjointUniq_hom_app (pullbackRestrictAdjunction f V)
    ((restrictPullbackAdjunction f V).ofNatIsoRight
      (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V))) H) (op W) y).trans ?_
  refine (app_comp_eq (congrFun (congrArg NatTrans.app
    (Adjunction.ofNatIsoRight_unit (restrictPullbackAdjunction f V)
      (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V)))).symm H) (op W) y).symm.trans ?_
  exact PresheafOfModules.congr_map_apply
    ((Scheme.Modules.pullback (f ∣_ V)).obj ((Scheme.Modules.restrictFunctor V.ι).obj H)).val
    (Subsingleton.elim _ _)
    (pullbackUnit (f ∣_ V).toLRSHom.toShHom ((Scheme.Modules.restrictFunctor V.ι).obj H)
      (op (V.ι ⁻¹ᵁ W)) (Hom.app ((Scheme.Modules.restrictAdjunction V.ι).unit.app H).val (op W) y))

/-- The inverse images of `W` under `(f⁻¹V).ι ≫ f` and `(f ∣_ V) ≫ V.ι` agree. -/
lemma preimage_comp_eq (W : S.Opens) :
    ((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ W = ((f ∣_ V) ≫ V.ι) ⁻¹ᵁ W := by
  rw [morphismRestrict_ι]

/-- The statement of `pullbackRestrictIso_hom_restrictUnit_pullbackUnit` for the open set
`(f ∣_ V)⁻¹(W ∩ V)`. -/
lemma pullbackRestrictIso_hom_pullbackUnit (H : S.Modules) (W : S.Opens)
    (y : H.val.obj (op W)) :
    Hom.app ((pullbackRestrictIso f V).hom.app H).val (op ((f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W)))
        (((Scheme.Modules.pullback f).obj H).val.map
            (homOfLE (image_restrict_preimage_le f V W)).op
          (pullbackUnit f.toLRSHom.toShHom H (op W) y)) =
      pullbackUnit (f ∣_ V).toLRSHom.toShHom ((Scheme.Modules.restrictFunctor V.ι).obj H)
        (op (V.ι ⁻¹ᵁ W))
        (Hom.app ((Scheme.Modules.restrictAdjunction V.ι).unit.app H).val (op W) y) := by
  refine val_map_injective _ (preimage_comp_eq f V W) (homOfLE (preimage_comp_le f V W)) ?_
  refine Eq.trans (PresheafOfModules.naturality_apply
    ((pullbackRestrictIso f V).hom.app H).val (homOfLE (preimage_comp_le f V W)).op
    (((Scheme.Modules.pullback f).obj H).val.map
        (homOfLE (image_restrict_preimage_le f V W)).op
      (pullbackUnit f.toLRSHom.toShHom H (op W) y))).symm ?_
  refine Eq.trans (congrArg (Hom.app ((pullbackRestrictIso f V).hom.app H).val
      (op (((f ⁻¹ᵁ V).ι ≫ f) ⁻¹ᵁ W))) ?_)
    (pullbackRestrictIso_hom_restrictUnit_pullbackUnit f V H W y)
  refine Eq.trans (restrictFunctor_val_map (f ⁻¹ᵁ V).ι ((Scheme.Modules.pullback f).obj H)
    (homOfLE (preimage_comp_le f V W)) _) ?_
  refine Eq.trans (val_map_val_map (N := (Scheme.Modules.pullback f).obj H) _ _
    (homOfLE ((f ⁻¹ᵁ V).ι.image_preimage_le (f ⁻¹ᵁ W))) _) ?_
  exact (restrictUnit_eq (f ⁻¹ᵁ V).ι ((Scheme.Modules.pullback f).obj H) (op (f ⁻¹ᵁ W))
    (pullbackUnit f.toLRSHom.toShHom H (op W) y)).symm

end Restrict

end DCAG.AlgebraicGeometry.RestrictionSections
