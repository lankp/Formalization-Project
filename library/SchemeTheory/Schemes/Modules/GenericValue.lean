/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth
public import SchemeTheory.Schemes.Modules.GenericSheaf
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Sections of a module with a morphism to a constant sheaf

Let `Z` be an integral scheme, `V` a vector space over its function field and `φ` a morphism from a
module `M` to the constant sheaf `V`.  A section of `M` over a nonempty open subset gives an element
of `V`.

## Main definitions

* `AlgebraicGeometry.Scheme.genericValue`: the element of `V` given by a section of `M`.
* `AlgebraicGeometry.Scheme.genericStalkMap`: the linear map from the stalk of `M` at the generic
  point to `V`.
* `AlgebraicGeometry.Scheme.genericStalkImage`: the elements of `V` given by the sections near a
  point.

## Main results

* `AlgebraicGeometry.Scheme.mem_genericStalkImage_iff`: let `M` be quasi-coherent and `z` a point
  of an affine open subset `U`.  The elements of `V` given by the sections of `M` near `z` are the
  quotients of those given by the sections over `U` by the functions on `U` invertible at `z`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DCAG.ModuleStalkSpecialization

universe u

namespace AlgebraicGeometry.Scheme

variable {Z : Scheme.{u}} [IsIntegral Z] {V : Type u} [AddCommGroup V] [Module Z.functionField V]
  {M : Z.Modules} (φ : M ⟶ genericSheaf Z V)

/-- The element of `V` which gives the image of a section of `M` in the constant sheaf `V`. -/
def genericValue (U : Z.Opens) [Nonempty U] : Γ(M, U) →+ V :=
  (AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm.toAddMonoidHom.comp (φ.app U).hom

variable {φ} in
theorem genericValue_eq_iff {U : Z.Opens} [Nonempty U] {s : Γ(M, U)} {v : V} :
    genericValue φ U s = v ↔ φ.app U s = genericSection Z V U v :=
  (AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm_apply_eq

theorem genericSection_genericValue (U : Z.Opens) [Nonempty U] (s : Γ(M, U)) :
    genericSection Z V U (genericValue φ U s) = φ.app U s :=
  (genericValue_eq_iff.1 rfl).symm

theorem genericValue_smul (U : Z.Opens) [Nonempty U] (r : Γ(Z, U)) (s : Γ(M, U)) :
    genericValue φ U (r • s) = Z.germToFunctionField U r • genericValue φ U s := by
  rw [genericValue_eq_iff, ← smul_genericSection, genericSection_genericValue]
  exact Modules.Hom.app_smul φ r s

theorem genericValue_map {U W : Z.Opens} [Nonempty U] [Nonempty W] (i : W ⟶ U) (s : Γ(M, U)) :
    genericValue φ W (M.presheaf.map i.op s) = genericValue φ U s := by
  rw [genericValue_eq_iff, ← map_genericSection Z V i, genericSection_genericValue]
  exact ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) s

variable {φ} in
theorem injective_genericValue {U : Z.Opens} [Nonempty U] (h : Function.Injective (φ.app U)) :
    Function.Injective (genericValue φ U) :=
  (AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm.injective.comp h

/-- The elements of `V` given by the sections of `M` over the neighbourhoods of the generic point,
as a cocone. -/
def genericStalkCocone :
    Limits.Cocone ((OpenNhds.inclusion (genericPoint Z)).op ⋙ M.presheaf) where
  pt := AddCommGrpCat.of V
  ι :=
    { app U := AddCommGrpCat.ofHom
        (haveI : Nonempty U.unop.1 := ⟨⟨_, U.unop.2⟩⟩; genericValue φ U.unop.1)
      naturality U W i := by
        have : Nonempty U.unop.1 := ⟨⟨_, U.unop.2⟩⟩
        have : Nonempty W.unop.1 := ⟨⟨_, W.unop.2⟩⟩
        ext s
        exact genericValue_map (U := U.unop.1) (W := W.unop.1) φ
          ((OpenNhds.inclusion _).map i.unop) s }

/-- The map from the stalk of `M` at the generic point to `V` which sends the germ of a section to
the element of `V` that it gives. -/
def genericStalkMap : M.presheaf.stalk (genericPoint Z) →+ V :=
  (Limits.colimit.desc _ (genericStalkCocone φ)).hom

theorem genericStalkMap_germ (U : Z.Opens) [Nonempty U] (hU : genericPoint Z ∈ U) (s : Γ(M, U)) :
    genericStalkMap φ (M.presheaf.germ U _ hU s) = genericValue φ U s :=
  congr($(Limits.colimit.ι_desc (genericStalkCocone φ) (op ⟨U, hU⟩)) s)

/-- The map from the stalk at the generic point is linear over the function field. -/
theorem genericStalkMap_smul (r : Z.presheaf.stalk (genericPoint Z))
    (m : M.presheaf.stalk (genericPoint Z)) :
    genericStalkMap φ (r • m) = (show Z.functionField from r) • genericStalkMap φ m := by
  obtain ⟨U, hU, a, rfl⟩ := Z.presheaf.exists_germ_eq r
  obtain ⟨W, hW, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have hUW : genericPoint Z ∈ U ⊓ W := ⟨hU, hW⟩
  have : Nonempty (U ⊓ W : Z.Opens) := ⟨⟨_, hUW⟩⟩
  rw [← Z.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ W ⟶ U) _ hUW a,
    ← M.presheaf.germ_res_apply (homOfLE inf_le_right : U ⊓ W ⟶ W) _ hUW s]
  refine (congrArg _ (PresheafOfModules.germ_smul (R := Z.presheaf) M.val _ _ hUW _ _).symm).trans
    ((genericStalkMap_germ φ (U ⊓ W) hUW _).trans ((genericValue_smul φ _ _ _).trans
      (congrArg (_ • ·) (genericStalkMap_germ φ (U ⊓ W) hUW _).symm)))

variable {φ} in
/-- If `φ` is injective on sections, then so is the map from the stalk at the generic point. -/
theorem injective_genericStalkMap (h : ∀ U : Z.Opens, Function.Injective (φ.app U)) :
    Function.Injective (genericStalkMap φ) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [genericStalkMap_germ] at hm
  rw [(injective_iff_map_eq_zero _).mp (injective_genericValue (h U)) s hm, map_zero]

/-- The elements of the vector space `V` given by the sections of `M` near `z`. -/
def genericStalkImage (z : Z) : Set V :=
  {v | ∃ (W : Z.Opens) (hW : z ∈ W) (s : Γ(M, W)),
    haveI : Nonempty W := ⟨⟨z, hW⟩⟩
    genericValue φ W s = v}

/-- The elements given by the sections near `z` are the images of the germs at `z`. -/
theorem mem_genericStalkImage_iff_exists_stalk {z : Z} {v : V} :
    v ∈ genericStalkImage φ z ↔ ∃ m : M.presheaf.stalk z,
      genericStalkMap φ (M.presheaf.stalkSpecializes (genericPoint_specializes z) m) = v := by
  constructor
  · rintro ⟨W, hW, s, rfl⟩
    have : Nonempty W := ⟨⟨z, hW⟩⟩
    refine ⟨M.presheaf.germ W z hW s, ?_⟩
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, genericStalkMap_germ]
  · rintro ⟨m, rfl⟩
    obtain ⟨W, hW, s, rfl⟩ := M.presheaf.exists_germ_eq m
    have : Nonempty W := ⟨⟨z, hW⟩⟩
    refine ⟨W, hW, s, ?_⟩
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, genericStalkMap_germ]

variable {φ} in
/-- If the image of `φ` is a submodule `N` of the constant sheaf, then the sections of `M` near `z`
give the elements of `V` that are sections of `N` over a neighbourhood of `z`. -/
theorem mem_genericStalkImage_iff_of_range_eq {N : SheafOfModules.Submodule (genericSheaf Z V)}
    (h : ∀ U s, s ∈ Set.range (φ.app U) ↔ s ∈ N.obj (op U)) {z : Z} {v : V} :
    v ∈ genericStalkImage φ z ↔
      ∃ U : Z.Opens, z ∈ U ∧ genericSection Z V U v ∈ N.obj (op U) := by
  refine exists_congr fun U ↦ ⟨fun ⟨hU, s, hs⟩ ↦ ⟨hU, ?_⟩, fun ⟨hU, hv⟩ ↦ ⟨hU, ?_⟩⟩
  · have : Nonempty U := ⟨⟨z, hU⟩⟩
    exact (h U _).1 ⟨s, genericValue_eq_iff.1 hs⟩
  · have : Nonempty U := ⟨⟨z, hU⟩⟩
    obtain ⟨s, hs⟩ := (h U _).2 hv
    exact ⟨s, genericValue_eq_iff.2 hs⟩

omit [IsIntegral Z] in
/-- A function on an affine open is invertible at the points whose prime ideal does not contain
it. -/
private theorem mem_basicOpen_of_mem_primeCompl {U : Z.Opens} (hU : IsAffineOpen U) {z : Z}
    (hz : z ∈ U) {c : Γ(Z, U)} (hc : c ∈ (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl) :
    z ∈ Z.basicOpen c := by
  let : Algebra Γ(Z, U) (Z.presheaf.stalk z) := (Z.presheaf.germ U z hz).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨z, hz⟩
  exact (Z.mem_basicOpen c z hz).2 ((IsLocalization.AtPrime.isUnit_to_map_iff
    (Z.presheaf.stalk z) (hU.primeIdealOf ⟨z, hz⟩).asIdeal c).2 hc)

/-- Let `M` be quasi-coherent and `z` a point of an affine open subset `U`.  An element `v` of `V`
is given by a section of `M` near `z` if and only if `c v` is given by a section over `U`, for a
function `c` on `U` that is invertible at `z`. -/
theorem mem_genericStalkImage_iff [M.IsQuasicoherent] {U : Z.Opens} (hU : IsAffineOpen U) {z : Z}
    (hz : z ∈ U) (v : V) :
    v ∈ genericStalkImage φ z ↔
    ∃ c : Γ(Z, U), z ∈ Z.basicOpen c ∧ ∃ t : Γ(M, U), haveI : Nonempty U := ⟨⟨z, hz⟩⟩
      Z.germToFunctionField U c • v = genericValue φ U t := by
  have : Nonempty U := ⟨⟨z, hz⟩⟩
  constructor
  · rintro ⟨W, hW, s, rfl⟩
    let := stalkModule M z
    obtain ⟨t, c, hc, hct⟩ := exists_germ_smul_eq_germ M hU hz (M.presheaf.germ W z hW s)
    have hc' := mem_basicOpen_of_mem_primeCompl hU hz hc
    let i : W ⊓ U ⟶ U := homOfLE inf_le_right
    let i' : W ⊓ U ⟶ W := homOfLE inf_le_left
    have hWU : z ∈ W ⊓ U := ⟨hW, hz⟩
    obtain ⟨W', hzW', j, j', h⟩ := M.presheaf.germ_eq z hWU hz
      (Z.presheaf.map i.op c • M.presheaf.map i'.op s) t (by
        rw [germ_smul, Z.presheaf.germ_res_apply, M.presheaf.germ_res_apply, hct])
    have : Nonempty W' := ⟨⟨z, hzW'⟩⟩
    have : Nonempty W := ⟨⟨z, hW⟩⟩
    have : Nonempty (W ⊓ U : Z.Opens) := ⟨⟨z, hWU⟩⟩
    have h' := congrArg (genericValue φ W') h
    rw [genericValue_map, genericValue_map, genericValue_smul, genericValue_map] at h'
    refine ⟨c, hc', t, Eq.trans ?_ h'⟩
    exact congrArg (· • genericValue φ W s) (Z.presheaf.germ_res_apply i _ _ c).symm
  · rintro ⟨c, hc, t, h⟩
    have : Nonempty (Z.basicOpen c) := ⟨⟨z, hc⟩⟩
    let i : Z.basicOpen c ⟶ U := homOfLE (Z.basicOpen_le c)
    obtain ⟨u, hu⟩ : IsUnit (Z.presheaf.map i.op c) := Z.toRingedSpace.isUnit_res_basicOpen c
    replace hu : Z.germToFunctionField (Z.basicOpen c) (u : Γ(Z, Z.basicOpen c)) =
        Z.germToFunctionField U c := hu ▸ Z.presheaf.germ_res_apply i _ _ c
    refine ⟨Z.basicOpen c, hc, (↑u⁻¹ : Γ(Z, Z.basicOpen c)) • M.presheaf.map i.op t, ?_⟩
    rw [genericValue_smul, genericValue_map, ← h, ← hu, smul_smul, ← map_mul, Units.inv_mul,
      map_one, one_smul]

end AlgebraicGeometry.Scheme
