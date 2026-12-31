/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.Schemes.Modules.GenericSheaf

/-!
# Subsheaves of constant sheaves and dominant morphisms

Let `g : Z' ⟶ Z` be a dominant morphism of integral schemes, `V` and `V'` vector spaces over the
function fields of `Z` and `Z'`, and `σ : V → V'` a bijective additive map that is semilinear over
the homomorphism of the function fields.  A subsheaf `N` of the constant sheaf `V` whose sections
over `U` are the elements `v` such that `σ v` is a section over `g⁻¹(U)` of a subsheaf `N'` of the
constant sheaf `V'` is isomorphic to the pushforward of `N'`.

## Main definitions

* `AlgebraicGeometry.Scheme.genericSubsheafPushforwardIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.injective_stalkSpecializes_of_injective_app`: if a module has a morphism
  to a constant sheaf that is injective on sections, then its stalks embed in the stalk at the
  generic point.
* `AlgebraicGeometry.Scheme.genericSubsheafPushforwardIso_hom_app`: the isomorphism is `σ` on
  sections.

## Tags

constant sheaf, generic point, pushforward
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme

/-- If a module has a morphism to a constant sheaf that is injective on sections, then the map from
the stalk at a point to the stalk at the generic point is injective. -/
theorem injective_stalkSpecializes_of_injective_app {Z : Scheme.{u}} [IsIntegral Z] {V : Type u}
    [AddCommGroup V] [Module Z.functionField V] {M : Z.Modules} (φ : M ⟶ genericSheaf Z V)
    (h : ∀ U : Z.Opens, Function.Injective (φ.app U)) (z : Z) :
    Function.Injective (M.presheaf.stalkSpecializes (genericPoint_specializes z)) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  obtain ⟨U, hU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have hU' := (genericPoint_specializes z).mem_open U.isOpen hU
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply] at hm
  obtain ⟨W, hW, i, j, hij⟩ := M.presheaf.germ_eq _ hU' hU' s 0 (hm.trans (map_zero _).symm)
  have : Nonempty U := ⟨⟨z, hU⟩⟩
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  obtain ⟨v, hv⟩ := (bijective_genericSection Z V U).2 (φ.app U s)
  have h₀ : genericSection Z V W v = 0 := by
    rw [← map_genericSection Z V i v, hv]
    have h₁ : φ.app W (M.presheaf.map i.op s) = (genericSheaf Z V).presheaf.map i.op (φ.app U s) :=
      ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) s
    rw [← h₁, hij, map_zero]
    exact map_zero (φ.app W).hom
  obtain rfl := (bijective_genericSection Z V W).1 (h₀.trans (map_zero _).symm)
  have hs : s = 0 := h U (hv.symm.trans ((map_zero _).trans (map_zero (φ.app U).hom).symm))
  rw [hs, map_zero]

variable {Z Z' : Scheme.{u}} [IsIntegral Z] [IsIntegral Z'] (g : Z' ⟶ Z) [IsDominant g]
  {V V' : Type u} [AddCommGroup V] [Module Z.functionField V] [AddCommGroup V']
  [Module Z'.functionField V'] {N : SheafOfModules.Submodule (genericSheaf Z V)}
  {N' : SheafOfModules.Submodule (genericSheaf Z' V')} (σ : V →+ V')

omit [IsIntegral Z] [IsIntegral Z'] in
/-- The preimage of a nonempty open subset under a dominant morphism is nonempty. -/
private theorem nonempty_preimage (U : Z.Opens) [h : Nonempty U] : Nonempty (g ⁻¹ᵁ U) :=
  have ⟨y, hy⟩ := g.denseRange.exists_mem_open U.isOpen (Set.nonempty_coe_sort.mp h)
  ⟨⟨y, hy⟩⟩

omit [IsIntegral Z] in
/-- A module has no nonzero section over the empty set. -/
private theorem subsingleton_section (M : Z.Modules) {U : Z.Opens} (hU : ¬ Nonempty U) :
    Subsingleton Γ(M, U) := by
  obtain rfl : U = ⊥ := by
    ext x
    exact ⟨fun h ↦ (hU ⟨x, h⟩).elim, fun h ↦ h.elim⟩
  exact Module.subsingleton Γ(Z, ⊥) _

omit [IsIntegral Z] [IsIntegral Z'] [IsDominant g] in
/-- A module has no nonzero section over the preimage of the empty set. -/
private theorem subsingleton_section_preimage (M : Z'.Modules) {U : Z.Opens} (hU : ¬ Nonempty U) :
    Subsingleton Γ(M, g ⁻¹ᵁ U) :=
  subsingleton_section M fun h ↦ hU (h.map fun x ↦ ⟨g x.1, x.2⟩)

variable (N) in
/-- The element of `V` that gives a section of `N`. -/
def genericSubsheafValue {U : Z.Opens} [Nonempty U] : Γ(genericSubsheaf N, U) →+ V :=
  (AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm.toAddMonoidHom.comp
    ((genericSubsheafι N).app U).hom

variable (N) in
/-- The element of `V` given by a section of `N` gives a section of `N`. -/
theorem genericSection_genericSubsheafValue_mem {U : Z.Opens} [Nonempty U]
    (s : Γ(genericSubsheaf N, U)) :
    genericSection Z V U (genericSubsheafValue N s) ∈ N.obj (op U) := by
  obtain ⟨v, hv, rfl⟩ := exists_genericSubsheafSection_eq N s
  exact (congrArg (genericSection Z V U · ∈ N.obj (op U))
    ((AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm_apply_apply v)).mpr hv

/-- The section given by a sum is the sum of the sections. -/
theorem genericSubsheafSection_add (N : SheafOfModules.Submodule (genericSheaf Z V))
    {U : Z.Opens} {v w x : V} (hx : genericSection Z V U x ∈ N.obj (op U))
    (hv : genericSection Z V U v ∈ N.obj (op U)) (hw : genericSection Z V U w ∈ N.obj (op U))
    (h : x = v + w) :
    genericSubsheafSection N hx = genericSubsheafSection N hv + genericSubsheafSection N hw := by
  refine injective_genericSubsheafι_app N U ?_
  rw [map_add, genericSubsheafι_app, genericSubsheafι_app, genericSubsheafι_app, h, map_add]

variable (hN : ∀ (U : Z.Opens) [Nonempty U] (v : V), genericSection Z V U v ∈ N.obj (op U) →
  genericSection Z' V' (g ⁻¹ᵁ U) (σ v) ∈ N'.obj (op (g ⁻¹ᵁ U)))

open scoped Classical in
/-- The map `σ` on the sections over `U`. -/
def genericSubsheafPushforwardSection (U : Z.Opens) :
    Γ(genericSubsheaf N, U) →+ Γ(genericSubsheaf N', g ⁻¹ᵁ U) :=
  if _ : Nonempty U then
    AddMonoidHom.mk' (fun s ↦ genericSubsheafSection N'
      (hN U _ (genericSection_genericSubsheafValue_mem N s))) fun s t ↦
        genericSubsheafSection_add N' _ _ _ (by rw [map_add, map_add])
  else 0

omit [IsDominant g] in
/-- The map on the sections over `U` sends the section given by `v` to the one given by `σ v`. -/
theorem genericSubsheafPushforwardSection_apply (U : Z.Opens) [h : Nonempty U] {v : V}
    (hv : genericSection Z V U v ∈ N.obj (op U)) :
    genericSubsheafPushforwardSection g σ hN U (genericSubsheafSection N hv) =
      genericSubsheafSection N' (hN U v hv) := by
  rw [genericSubsheafPushforwardSection, dite_eq_left h, AddMonoidHom.mk'_apply]
  refine injective_genericSubsheafι_app N' _ ?_
  rw [genericSubsheafι_app, genericSubsheafι_app]
  exact congrArg (fun w ↦ genericSection Z' V' (g ⁻¹ᵁ U) (σ w))
    ((AddEquiv.ofBijective _ (bijective_genericSection Z V U)).symm_apply_apply v)

omit [IsDominant g] in
/-- The map `σ` on sections commutes with restriction to a smaller open subset. -/
theorem genericSubsheafPushforwardSection_map {U W : Z.Opens} (i : W ⟶ U)
    (s : Γ(genericSubsheaf N, U)) :
    genericSubsheafPushforwardSection g σ hN W ((genericSubsheaf N).presheaf.map i.op s) =
      (genericSubsheaf N').presheaf.map ((Opens.map g.base).map i).op
        (genericSubsheafPushforwardSection g σ hN U s) := by
  by_cases hW : Nonempty W
  · have hU : Nonempty U := hW.map fun x ↦ ⟨x.1, i.le x.2⟩
    obtain ⟨v, hv, rfl⟩ := exists_genericSubsheafSection_eq N s
    rw [genericSubsheafPushforwardSection_apply]
    exact genericSubsheafPushforwardSection_apply g σ hN W (N.map i.op hv)
  · have := subsingleton_section_preimage g (genericSubsheaf N') hW
    exact Subsingleton.elim _ _

variable (hσ : ∀ (c : Z.functionField) (v : V), σ (c • v) = g.functionFieldMap c • σ v)

include hσ in
/-- The map `σ` on sections is linear. -/
theorem genericSubsheafPushforwardSection_smul (U : Z.Opens) (r : Γ(Z, U))
    (s : Γ(genericSubsheaf N, U)) :
    genericSubsheafPushforwardSection g σ hN U (r • s) =
      g.app U r • genericSubsheafPushforwardSection g σ hN U s := by
  by_cases hU : Nonempty U
  · have := nonempty_preimage g U
    obtain ⟨v, hv, rfl⟩ := exists_genericSubsheafSection_eq N s
    have hrv : genericSection Z V U (Z.germToFunctionField U r • v) ∈ N.obj (op U) :=
      smul_genericSection Z V U r v ▸ (N.obj (op U)).smul_mem r hv
    have h₁ : r • genericSubsheafSection N hv = genericSubsheafSection N hrv :=
      Subtype.ext (smul_genericSection Z V U r v)
    rw [h₁, genericSubsheafPushforwardSection_apply, genericSubsheafPushforwardSection_apply]
    refine Subtype.ext (.trans ?_ (smul_genericSection Z' V' (g ⁻¹ᵁ U) (g.app U r) (σ v)).symm)
    refine congrArg (genericSection Z' V' (g ⁻¹ᵁ U)) ((hσ _ v).trans (congrArg (· • σ v) ?_))
    rw [g.functionFieldMap_germToFunctionField le_rfl, Scheme.Hom.app_eq_appLE]
  · have := subsingleton_section_preimage g (genericSubsheaf N') hU
    exact Subsingleton.elim _ _

/-- The map `σ`, as a morphism from `N` to the pushforward of `N'`. -/
def genericSubsheafPushforwardHom :
    genericSubsheaf N ⟶ (Modules.pushforward g).obj (genericSubsheaf N') where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (genericSubsheafPushforwardSection g σ hN U.unop)
      naturality _ _ i := by
        ext s
        exact genericSubsheafPushforwardSection_map g σ hN i.unop s }
    fun U r s ↦ genericSubsheafPushforwardSection_smul g σ hN hσ U.unop r s

omit hN in
/-- The map `σ` is bijective on sections if the sections of `N` are the elements that `σ` sends to
sections of `N'`. -/
theorem bijective_genericSubsheafPushforwardHom_app (hb : Function.Bijective σ)
    (hN : ∀ (U : Z.Opens) [Nonempty U] (v : V), genericSection Z V U v ∈ N.obj (op U) ↔
      genericSection Z' V' (g ⁻¹ᵁ U) (σ v) ∈ N'.obj (op (g ⁻¹ᵁ U))) (U : Z.Opens) :
    Function.Bijective
      ((genericSubsheafPushforwardHom g σ (fun U _ v ↦ (hN U v).mp) hσ).app U) := by
  have hN' (U : Z.Opens) [Nonempty U] (v : V) := (hN U v).mp
  by_cases hU : Nonempty U
  · have := nonempty_preimage g U
    refine ⟨fun s t hst ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_genericSubsheafSection_eq N s
      obtain ⟨w, hw, rfl⟩ := exists_genericSubsheafSection_eq N t
      have h := (genericSubsheafPushforwardSection_apply g σ hN' U hv).symm.trans
        (hst.trans (genericSubsheafPushforwardSection_apply g σ hN' U hw))
      obtain rfl := hb.1 ((bijective_genericSection Z' V' (g ⁻¹ᵁ U)).1 congr(Subtype.val $h))
      rfl
    · obtain ⟨w, hw, rfl⟩ := exists_genericSubsheafSection_eq N' (U := g ⁻¹ᵁ U) s
      obtain ⟨v, rfl⟩ := hb.2 w
      exact ⟨genericSubsheafSection N ((hN U v).mpr hw),
        genericSubsheafPushforwardSection_apply g σ hN' U _⟩
  · have := subsingleton_section (genericSubsheaf N) hU
    have := subsingleton_section ((Modules.pushforward g).obj (genericSubsheaf N')) hU
    exact ⟨Function.injective_of_subsingleton _, fun s ↦ ⟨0, Subsingleton.elim _ _⟩⟩

omit hN in
/-- Let `σ` be bijective and semilinear, and let the sections of `N` over `U` be the elements `v`
such that `σ v` is a section of `N'` over `g⁻¹(U)`.  Then `σ` is an isomorphism from `N` to the
pushforward of `N'`. -/
def genericSubsheafPushforwardIso (hb : Function.Bijective σ)
    (hN : ∀ (U : Z.Opens) [Nonempty U] (v : V), genericSection Z V U v ∈ N.obj (op U) ↔
      genericSection Z' V' (g ⁻¹ᵁ U) (σ v) ∈ N'.obj (op (g ⁻¹ᵁ U))) :
    genericSubsheaf N ≅ (Modules.pushforward g).obj (genericSubsheaf N') :=
  haveI := Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_genericSubsheafPushforwardHom_app g σ hσ hb hN U)
  asIso (genericSubsheafPushforwardHom g σ (fun U _ v ↦ (hN U v).mp) hσ)

omit hN in
/-- The isomorphism with the pushforward is `σ` on sections. -/
theorem genericSubsheafPushforwardIso_hom_app (hb : Function.Bijective σ)
    (hN : ∀ (U : Z.Opens) [Nonempty U] (v : V), genericSection Z V U v ∈ N.obj (op U) ↔
      genericSection Z' V' (g ⁻¹ᵁ U) (σ v) ∈ N'.obj (op (g ⁻¹ᵁ U)))
    (U : Z.Opens) [Nonempty U] {v : V} (hv : genericSection Z V U v ∈ N.obj (op U)) :
    (genericSubsheafPushforwardIso g σ hσ hb hN).hom.app U (genericSubsheafSection N hv) =
      genericSubsheafSection N' ((hN U v).mp hv) :=
  genericSubsheafPushforwardSection_apply g σ (fun U _ v ↦ (hN U v).mp) U hv

end AlgebraicGeometry.Scheme
