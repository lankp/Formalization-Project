/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.PropertiesOfSchemes.NormalCodimensionOne

import SchemeTheory.Divisors.GenericFunctions.CodimensionOne
import SchemeTheory.PropertiesOfSchemes.FunctionField.SectionsIntersectionStalks
import SchemeTheory.Varieties.CanonicalFormsRestrict

/-!
# Reflexive modules and open subsets of codimension two

Let `X` be a normal integral locally Noetherian scheme and `V` an open subset that contains every
point of codimension at most one.  A reflexive module on `X` is the pushforward of its restriction
to `V`.

## Main results

* `AlgebraicGeometry.Scheme.bijective_presheaf_map_inf_of_isNormal`: functions extend from `V`.
* `DCAG.AlgebraicGeometry.ReflexiveModules.bijective_dualSheaf_presheaf_map_inf`: so do the
  sections of a dual module.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isIso_restrictAdjunction_unit_dualSheaf`: a dual module
  is the pushforward of its restriction.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isIso_restrictAdjunction_unit_of_isReflexive`: a
  reflexive module is the pushforward of its restriction.

## References

* [GW23] U. Görtz, T. Wedhorn, *Algebraic Geometry II: Cohomology of Schemes*, Lemma 25.136 and
  Corollary 25.137.

## Tags

reflexive module, normal scheme, codimension two
-/

public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

/-- On a normal integral locally Noetherian scheme every function on `V ∩ U` extends uniquely to
`U`, if the open subset `V` contains every point of codimension at most one. -/
theorem AlgebraicGeometry.Scheme.bijective_presheaf_map_inf_of_isNormal {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {V : X.Opens}
    (hV : ∀ x : X, Order.coheight x ≤ 1 → x ∈ V) (U : X.Opens) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op) := by
  by_cases hU : Nonempty U
  swap
  · obtain rfl : U = ⊥ := by
      ext x
      exact ⟨fun h ↦ (hU ⟨x, h⟩).elim, fun h ↦ h.elim⟩
    have : Subsingleton Γ(X, V ⊓ ⊥) := by
      rw [inf_bot_eq]
      infer_instance
    exact ⟨Function.injective_of_subsingleton _, fun s ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hη {W : X.Opens} (h : Nonempty W) : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using h)
  have hηV : genericPoint X ∈ V := hV _
    (Scheme.coheight_le_one_of_mem_genericPoints X.genericPoint_mem_genericPoints)
  have hW : genericPoint X ∈ V ⊓ U := ⟨hηV, hη hU⟩
  have : Nonempty (V ⊓ U : X.Opens) := ⟨⟨_, hW⟩⟩
  have hres (a : Γ(X, U)) : X.germToFunctionField (V ⊓ U)
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a) = X.germToFunctionField U a :=
    X.presheaf.germ_res_apply _ _ hW a
  refine ⟨fun a b h ↦ germ_injective_of_isIntegral X _ (hη hU) ?_, fun s ↦ ?_⟩
  · exact (hres a).symm.trans ((congrArg _ h).trans (hres b))
  obtain ⟨a, ha⟩ := exists_germToFunctionField_eq_of_forall_mem_range X U
    (X.germToFunctionField _ s) fun x ↦
      Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one x.1 fun y hy hyx ↦
        ⟨X.presheaf.germ (V ⊓ U) y ⟨hV y hy.le, hyx.mem_open U.isOpen x.2⟩ s,
          X.algebraMap_germ_eq_germToFunctionField _ s⟩
  exact ⟨a, germ_injective_of_isIntegral X _ hW ((hres a).trans ha)⟩

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}} {V : X.Opens}

/-- The value of a section `s` over `V ∩ U` of the dual of `F` at the restriction to `V ∩ W` of a
section of `F` over `W ⊆ U`. -/
private noncomputable def restrictPairing (F : X.Modules) {U : X.Opens}
    (s : Γ(dualSheaf F, V ⊓ U)) (W : Over U) : Γ(F, W.left) →+ Γ(X, V ⊓ W.left) where
  toFun x := dualPairing F s (Over.mk (homOfLE (inf_le_inf_left V (leOfHom W.hom))))
    (F.presheaf.map (homOfLE inf_le_right).op x)
  map_zero' := (congrArg _ (map_zero _)).trans (map_zero (s.app _).hom)
  map_add' x y := (congrArg _ (map_add _ x y)).trans (map_add (s.app _).hom _ _)

private theorem restrictPairing_smul (F : X.Modules) {U : X.Opens} (s : Γ(dualSheaf F, V ⊓ U))
    (W : Over U) (a : Γ(X, W.left)) (x : Γ(F, W.left)) :
    restrictPairing F s W (a • x) =
      X.presheaf.map (homOfLE inf_le_right).op a * restrictPairing F s W x :=
  (congrArg _ (Scheme.Modules.map_smul F _ a x)).trans (map_smul (s.app _).hom _ _)

private theorem restrictPairing_map (F : X.Modules) {U : X.Opens} (s : Γ(dualSheaf F, V ⊓ U))
    {W W' : Over U} (g : W' ⟶ W) (x : Γ(F, W.left)) :
    restrictPairing F s W' (F.presheaf.map g.left.op x) =
      X.presheaf.map (homOfLE (inf_le_inf_left V (leOfHom g.left))).op
        (restrictPairing F s W x) := by
  refine Eq.trans ?_ (dualPairing_naturality F s (W := Over.mk (homOfLE (inf_le_inf_left V
    (leOfHom W.hom)))) (W' := Over.mk (homOfLE (inf_le_inf_left V (leOfHom W'.hom))))
    (Over.homMk (homOfLE (inf_le_inf_left V (leOfHom g.left)))) _)
  refine congrArg (dualPairing F s _) ?_
  exact (F.presheaf.map_comp_apply _ _ x).symm.trans (F.presheaf.map_comp_apply
    (homOfLE inf_le_right).op (homOfLE (inf_le_inf_left V (leOfHom g.left))).op x)

/-- Let every function on `V ∩ W` extend uniquely to `W`, for all `W`, and let `s` be a section
over `V ∩ U` of the dual of `F`.  Then `s` extends to `U`: the value of the extension at `x` is the
extension of the value of `s` at the restriction of `x`. -/
private theorem exists_dualSheaf_presheaf_map_inf_eq (F : X.Modules)
    (h : ∀ W : X.Opens, Function.Bijective
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op))
    {U : X.Opens} (s : Γ(dualSheaf F, V ⊓ U)) :
    ∃ t : Γ(dualSheaf F, U),
      (dualSheaf F).presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op t = s := by
  let r (W : Over U) := RingEquiv.ofBijective (X.presheaf.map (homOfLE inf_le_right).op).hom
    (h W.left)
  have hr (W : Over U) (b) : X.presheaf.map (homOfLE inf_le_right).op ((r W).symm b) = b :=
    (r W).apply_symm_apply b
  have hsmul (W : Over U) (a : Γ(X, W.left)) (x : Γ(F, W.left)) :
      (r W).symm (restrictPairing F s W (a • x)) = a * (r W).symm (restrictPairing F s W x) := by
    rw [restrictPairing_smul, map_mul]
    exact congrArg (· * _) ((r W).symm_apply_apply a)
  let t : Γ(dualSheaf F, U) :=
    { app W := ModuleCat.homAddEquiv.symm
        { toFun x := (r W.unop).symm (restrictPairing F s W.unop x)
          map_add' x y := (congrArg _ (map_add _ x y)).trans (map_add _ _ _)
          map_smul' := hsmul W.unop }
      naturality {W W'} g := by
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ (h W'.unop.left).1 ?_)
        refine (hr W'.unop _).trans ((restrictPairing_map F s g.unop x).trans ?_)
        rw [← hr W.unop (restrictPairing F s W.unop x)]
        exact (X.presheaf.map_comp_apply _ _ _).symm.trans (X.presheaf.map_comp_apply
          g.unop.left.op (homOfLE inf_le_right).op _) }
  refine ⟨t, dualPairing_ext fun W x ↦ (h W.left).1 ?_⟩
  exact (hr (Over.mk (W.hom ≫ homOfLE inf_le_right)) _).trans (dualPairing_naturality F s
    (W := W) (W' := Over.mk (homOfLE (inf_le_inf_left V ((leOfHom W.hom).trans inf_le_right))))
    (Over.homMk (homOfLE inf_le_right)) x)

/-- **[GW23, Lemma 25.136 (2)] for the structure sheaf.**  If every function on `V ∩ W` extends
uniquely to `W`, for all open subsets `W`, then so does every section of a dual module. -/
theorem bijective_dualSheaf_presheaf_map_inf (F : X.Modules)
    (h : ∀ W : X.Opens, Function.Bijective
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op)) (U : X.Opens) :
    Function.Bijective
      ((dualSheaf F).presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op) := by
  refine ⟨fun t t' ht ↦ dualPairing_ext fun W x ↦ (h W.left).1 ?_,
    fun s ↦ exists_dualSheaf_presheaf_map_inf_eq F h s⟩
  let W' : Over (V ⊓ U) := Over.mk (homOfLE (inf_le_inf_left V (leOfHom W.hom)))
  let g : Over.mk (W'.hom ≫ homOfLE inf_le_right) ⟶ W := Over.homMk (homOfLE inf_le_right)
  have key (t : Γ(dualSheaf F, U)) :
      X.presheaf.map (homOfLE inf_le_right).op (dualPairing F t W x) =
        dualPairing F ((dualSheaf F).presheaf.map (homOfLE inf_le_right).op t) W'
          (F.presheaf.map (homOfLE inf_le_right).op x) :=
    (dualPairing_naturality F t g x).symm.trans (dualPairing_map F inf_le_right t W' _).symm
  rw [key, key, ht]

/-- If every function on `V ∩ W` extends uniquely to `W`, for all open subsets `W`, then a dual
module is the pushforward of its restriction to `V`. -/
theorem isIso_restrictAdjunction_unit_dualSheaf (F : X.Modules)
    (h : ∀ W : X.Opens, Function.Bijective
      (X.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op)) :
    IsIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app (dualSheaf F)) :=
  Scheme.Modules.isIso_restrictAdjunction_unit V _ fun U W i hW ↦ by
    subst hW
    exact bijective_dualSheaf_presheaf_map_inf F h U

/-- **[GW23, Corollary 25.137].**  Let `X` be a normal integral locally Noetherian scheme and `V` an
open subset that contains every point of codimension at most one.  A reflexive module is the
pushforward of its restriction to `V`. -/
theorem isIso_restrictAdjunction_unit_of_isReflexive [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (hV : ∀ x : X, Order.coheight x ≤ 1 → x ∈ V) (F : X.Modules)
    (hF : IsReflexive F) :
    IsIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app F) := by
  have : IsIso (toDoubleDual F) := hF
  have := isIso_restrictAdjunction_unit_dualSheaf (dualSheaf F)
    (Scheme.bijective_presheaf_map_inf_of_isNormal hV)
  have hnat := (Scheme.Modules.restrictAdjunction V.ι).unit.naturality (toDoubleDual F)
  have : IsIso ((Scheme.Modules.restrictAdjunction V.ι).unit.app F ≫
      (Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pushforward V.ι).map
        (toDoubleDual F)) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Scheme.Modules.restrictFunctor V.ι ⋙
    Scheme.Modules.pushforward V.ι).map (toDoubleDual F))

end DCAG.AlgebraicGeometry.ReflexiveModules
