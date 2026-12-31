/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/InfinitesimalBaseIdealSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.CohomologyOfSchemes.InfinitesimalBaseIdeal
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctions

/-!
# Functions on the infinitesimal neighbourhoods of a fibre

Let `f : X ⟶ Y` be a morphism of schemes, `y ∈ Y` and `X' = X ×_Y Spec 𝒪_{Y,y}`.  The restriction
`(f_* 𝒪_X)_y ⟶ Γ(Xₙ, 𝒪)` to the infinitesimal neighbourhood `Xₙ` of the fibre is the composite of
`(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)` and `Γ(X', 𝒪) ⟶ Γ(Xₙ, 𝒪)`.

## Main definitions

* `stalkBaseChangeRestrictHom`: the homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)`.

## Main results

* `infinitesimalStalkRestrictHom_eq`: this factorization.
* `stalkBaseChangeRestrictHom_toPushforwardStalk`: the homomorphism is linear over `𝒪_{Y,y}`.
* `appTop_infinitesimalTransition_eq`: the restrictions between the `Xₙ` are those between the
  closed subschemes of `X'`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KH, 02OB, 02OD
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  Topology

universe u

namespace DCAG.FormalFunctions

variable {X Y : Scheme.{u}}

/-! ### Functions on the base change -/

/-- The scheme `X'` lies over every open neighbourhood of `y`. -/
theorem top_le_preimage_stalkBaseChangeι (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U) :
    (⊤ : (stalkBaseChange f y).Opens) ≤ stalkBaseChangeι f y ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro x _
  change f.base ((stalkBaseChangeι f y).base x) ∈ U
  have hx : f.base ((stalkBaseChangeι f y).base x) =
      (Y.fromSpecStalk y).base ((stalkBaseChangeStructure f y).base x) :=
    congrArg (fun k : stalkBaseChange f y ⟶ Y ↦ k.base x)
      (pullback.condition (f := f) (g := Y.fromSpecStalk y))
  rw [hx]
  exact le_preimage_fromSpecStalk_of_mem y U hy (x := (stalkBaseChangeStructure f y).base x)
    trivial

/-- The inverse image on `X'` of a function on `f⁻¹(U)`, for an open neighbourhood `U` of `y`. -/
def pullbackToStalkBaseChange (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) : Γ(stalkBaseChange f y, ⊤) :=
  ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U) ⊤ (top_le_preimage_stalkBaseChangeι f y U hy)).hom s

/-- The inverse image of functions along a composite of morphisms is the composite of the inverse
images. -/
private theorem appTop_appLE_apply {Z W V : Scheme.{u}} (g : Z ⟶ W) (f : W ⟶ V) (U : V.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(V, U)) :
    g.appTop.hom ((f.appLE U ⊤ h).hom s) =
      ((g ≫ f).appLE U ⊤ fun x _ ↦ h (Set.mem_univ (g.base x))).hom s := by
  rw [← CommRingCat.comp_apply, ← appLE_top_eq_appTop g (top_le_preimage_top g),
    Scheme.Hom.appLE_comp_appLE]

/-- The restriction of a function on `f⁻¹(U)` to `Xₙ` is the restriction of its inverse image on
`X'`. -/
theorem infinitesimalRestrict_eq (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) :
    infinitesimalRestrict f y n U hy s =
      (infinitesimalιBaseChange f y n).appTop.hom (pullbackToStalkBaseChange f y U hy s) := by
  rw [pullbackToStalkBaseChange, appTop_appLE_apply]
  exact congrArg (fun φ : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(infinitesimalNeighbourhood f y n, ⊤) ↦ φ.hom s)
    (appLE_congr_hom (infinitesimalιBaseChange_comp_ι f y n) (f ⁻¹ᵁ U) ⊤ _ _).symm

/-- A function on `f⁻¹(U)` and its restriction to `f⁻¹(V)` have the same inverse image on `X'`. -/
theorem pullbackToStalkBaseChange_res (f : X ⟶ Y) (y : Y) {U V : Y.Opens} (hVU : V ≤ U)
    (hyV : y ∈ V) (s : Γ(X, f ⁻¹ᵁ U)) :
    pullbackToStalkBaseChange f y V hyV
        ((X.presheaf.map ((Opens.map f.base).map (homOfLE hVU)).op).hom s) =
      pullbackToStalkBaseChange f y U (hVU hyV) s := by
  change ((stalkBaseChangeι f y).appLE (f ⁻¹ᵁ V) ⊤
      (top_le_preimage_stalkBaseChangeι f y V hyV)).hom
    ((X.presheaf.map ((Opens.map f.base).map (homOfLE hVU)).op).hom s) = _
  exact congr($(Scheme.Hom.map_appLE ..).hom s)

/-- The inverse images on `X'` of the functions on the `f⁻¹(U)`, as a cocone. -/
def stalkBaseChangeRestrictCocone (f : X ⟶ Y) (y : Y) :
    Cocone ((OpenNhds.inclusion y).op ⋙ pushforwardStructurePresheaf f) where
  pt := Γ(stalkBaseChange f y, ⊤)
  ι :=
    { app U := (stalkBaseChangeι f y).appLE (f ⁻¹ᵁ U.unop.1) ⊤
        (top_le_preimage_stalkBaseChangeι f y U.unop.1 U.unop.2)
      naturality := fun U V i ↦ by
        refine (Category.comp_id _).symm.trans ?_ |>.symm
        exact CommRingCat.hom_ext (RingHom.ext fun s ↦
          (pullbackToStalkBaseChange_res f y (U := U.unop.1) (V := V.unop.1) i.unop.le
            V.unop.2 s).symm) }

/-- The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)`. -/
def stalkBaseChangeRestrictHom (f : X ⟶ Y) (y : Y) :
    (pushforwardStructurePresheaf f).stalk y ⟶ Γ(stalkBaseChange f y, ⊤) :=
  colimit.desc _ (stalkBaseChangeRestrictCocone f y)

/-- The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)` sends the germ of a function to its inverse image. -/
@[simp]
theorem stalkBaseChangeRestrictHom_germ (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) :
    (stalkBaseChangeRestrictHom f y).hom (pushforwardStalkGerm f y U hy s) =
      pullbackToStalkBaseChange f y U hy s :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (stalkBaseChangeRestrictCocone f y) (op ⟨U, hy⟩)) s

/-- The restriction `(f_* 𝒪_X)_y ⟶ Γ(Xₙ, 𝒪)` is the composite of `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)` and the
restriction to `Xₙ`. -/
theorem infinitesimalStalkRestrictHom_eq (f : X ⟶ Y) (y : Y) (n : ℕ) :
    infinitesimalStalkRestrictHom f y n =
      stalkBaseChangeRestrictHom f y ≫ (infinitesimalιBaseChange f y n).appTop := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hyU ↦ CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_)
  change (infinitesimalStalkRestrictHom f y n).hom (pushforwardStalkGerm f y U hyU s) =
    (stalkBaseChangeRestrictHom f y ≫ (infinitesimalιBaseChange f y n).appTop).hom
      (pushforwardStalkGerm f y U hyU s)
  rw [infinitesimalStalkRestrictHom_germ, CommRingCat.comp_apply,
    stalkBaseChangeRestrictHom_germ, infinitesimalRestrict_eq]

/-- The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X', 𝒪)` is linear over `𝒪_{Y,y}`. -/
theorem stalkBaseChangeRestrictHom_toPushforwardStalk (f : X ⟶ Y) (y : Y) :
    toPushforwardStalk f y ≫ stalkBaseChangeRestrictHom f y =
      (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv ≫ (stalkBaseChangeStructure f y).appTop := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hyU ↦ CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
  have hgerm : (toPushforwardStalk f y).hom ((Y.presheaf.germ U y hyU).hom t) =
      pushforwardStalkGerm f y U hyU ((f.app U).hom t) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (F := Y.presheaf)
      (G := pushforwardStructurePresheaf f) U y hyU f.c t
  change (stalkBaseChangeRestrictHom f y).hom
      ((toPushforwardStalk f y).hom ((Y.presheaf.germ U y hyU).hom t)) =
    (stalkBaseChangeStructure f y).appTop.hom
      ((Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom ((Y.presheaf.germ U y hyU).hom t))
  rw [hgerm, stalkBaseChangeRestrictHom_germ, pullbackToStalkBaseChange,
    ← fromSpecStalk_appLE_top_apply, appTop_appLE_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : Γ(Y, U) ⟶ Γ(stalkBaseChange f y, ⊤) ↦ φ.hom t)
    (appLE_congr_hom (pullback.condition (f := f) (g := Y.fromSpecStalk y)) U ⊤ _ _)

/-! ### Functions on the closed subschemes -/

/-- The scheme `Xₙ` and the closed subscheme of `(𝔪 𝒪_{X'})ⁿ` have the same global functions. -/
instance isIso_appTop_infinitesimalNeighbourhoodIsoSubscheme (f : X ⟶ Y) (y : Y) (n : ℕ) :
    IsIso (infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop := by
  exact ⟨(infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop,
    (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Iso.inv_hom_id _)),
    (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Iso.hom_inv_id _))⟩

/-- The restriction of functions from `X'` to the closed subscheme of `(𝔪 𝒪_{X'})ⁿ` is the
restriction to `Xₙ`. -/
theorem subschemeι_appTop_eq (f : X ⟶ Y) (y : Y) (n : ℕ) :
    (infinitesimalBaseIdealSheaf f y ^ n).subschemeι.appTop =
      (infinitesimalιBaseChange f y n).appTop ≫
        (infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop := by
  rw [← Scheme.Hom.comp_appTop, infinitesimalNeighbourhoodIsoSubscheme_hom_comp_ιBaseChange]

/-- The restriction of functions from `Xₘ` to `Xₙ` is that between the closed subschemes of `X'`. -/
theorem appTop_infinitesimalTransition_eq (f : X ⟶ Y) (y : Y) {n m : ℕ} (h : n ≤ m) :
    (infinitesimalTransition f y h).appTop ≫
        (infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop =
      (infinitesimalNeighbourhoodIsoSubscheme f y m).hom.appTop ≫
        (Scheme.IdealSheafData.inclusion
          (Scheme.IdealSheafData.pow_le_pow_of_le (infinitesimalBaseIdealSheaf f y) h)).appTop := by
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop,
    infinitesimalNeighbourhoodIsoSubscheme_hom_comp_transition]

end DCAG.FormalFunctions
