/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/IsoLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocalProperties
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.Restriction

/-!
# Isomorphisms of sheaves of modules are local

A morphism of sheaves of modules over a sheaf of rings on a site is an isomorphism if it is one over
each member of a family that covers the final object. In particular, a morphism of modules over a
sheaf of rings on a scheme is an isomorphism if it is one on an open covering.

## Main results

* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_val_app`,
  `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_val_app`: a morphism of sheaves of modules is an
  isomorphism if and only if all its components are.
* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_coversTop`,
  `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over`: isomorphisms are local on the
  site.
* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_restrictOver`: isomorphisms are local on
  a scheme.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry

universe v v₁ v₂ u₁ u₂ u

namespace DCAG.AlgebraicGeometry.QcohRestrictEquiv

/-! ### Components -/

section Components

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- A morphism of modules is an isomorphism if and only if the underlying morphism of abelian groups
is. -/
private theorem isIso_forget₂_map_iff {A : Type u} [Ring A] {M N : ModuleCat.{v} A} (f : M ⟶ N) :
    IsIso ((forget₂ (ModuleCat.{v} A) AddCommGrpCat.{v}).map f) ↔ IsIso f :=
  isIso_iff_of_reflects_iso f _

/-- The components of an isomorphism of sheaves of modules are isomorphisms. -/
theorem isIso_val_app {M N : SheafOfModules.{v} R} (φ : M ⟶ N) [IsIso φ] (W : Cᵒᵖ) :
    IsIso (φ.val.app W) :=
  inferInstanceAs
    (IsIso ((SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj W).map φ))

/-- If the component of `φ` at `W` is an isomorphism and `W = W'`, so is the component at `W'`. -/
theorem isIso_val_app_congr {M N : SheafOfModules.{v} R} (φ : M ⟶ N) {W W' : Cᵒᵖ} (h : W = W')
    (hW : IsIso (φ.val.app W)) : IsIso (φ.val.app W') := by
  subst h
  exact hW

/-- If the component of `φ` at `W` is an isomorphism, so is the component of the underlying morphism
of sheaves of abelian groups. -/
theorem isIso_toSheaf_map_hom_app {M N : SheafOfModules.{v} R} (φ : M ⟶ N) (W : Cᵒᵖ)
    (h : IsIso (φ.val.app W)) : IsIso (((SheafOfModules.toSheaf R).map φ).hom.app W) :=
  (isIso_forget₂_map_iff _).2 h

/-- A morphism of sheaves of modules is an isomorphism if all its components are. -/
theorem isIso_of_isIso_val_app {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (h : ∀ W : Cᵒᵖ, IsIso (φ.val.app W)) : IsIso φ := by
  have hs : IsIso ((SheafOfModules.toSheaf R).map φ) := by
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    exact fun W ↦ isIso_toSheaf_map_hom_app φ W (h W)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ φ (SheafOfModules.toSheaf R) hs inferInstance

/-- Let `X` be a family of objects that covers the final object. A morphism `φ` of sheaves of
modules is an isomorphism if its components at all objects over some `X i` are. -/
theorem isIso_of_coversTop {ι : Type*} {X : ι → C} (hX : J.CoversTop X)
    {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (h : ∀ (i : ι) (W : C), (W ⟶ X i) → IsIso (φ.val.app (op W))) : IsIso φ := by
  have hs : IsIso ((SheafOfModules.toSheaf R).map φ) := by
    refine Sheaf.isIso_of_coversTop hX fun i ↦ ?_
    rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
    exact fun W ↦ isIso_toSheaf_map_hom_app φ (op W.unop.left)
      (h i W.unop.left W.unop.hom)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ φ (SheafOfModules.toSheaf R) hs inferInstance

end Components

/-! ### Components of a pushforward -/

section Pushforward

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [Functor.IsContinuous F J K] {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}

/-- If the pushforward of `φ` along `F` is an isomorphism, so is the component of `φ` at `F.obj W`
for each `W`. -/
theorem isIso_val_app_of_isIso_pushforward
    (ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    {M N : SheafOfModules.{v} R} (φ : M ⟶ N)
    (h : IsIso ((SheafOfModules.pushforward.{v} ψ).map φ)) (W : Cᵒᵖ) :
    IsIso (φ.val.app (op (F.obj W.unop))) := by
  have h1 : IsIso (((SheafOfModules.pushforward.{v} ψ).map φ).val.app W) :=
    @isIso_val_app _ _ _ _ _ _ _ h W
  have h2 := (isIso_forget₂_map_iff _).2 h1
  exact (isIso_forget₂_map_iff _).1 h2

/-- A morphism of sheaves of modules is an isomorphism if its restrictions to the members of a
family that covers the final object are. -/
theorem isIso_of_isIso_over {ι : Type*} {X : ι → D} (hX : K.CoversTop X)
    {M N : SheafOfModules.{v} R} (φ : M ⟶ N) (h : ∀ i, IsIso (φ.over (X i))) : IsIso φ := by
  refine isIso_of_coversTop hX φ fun i Z g ↦ ?_
  exact isIso_val_app_of_isIso_pushforward (𝟙 (R.over (X i))) φ (h i) (op (Over.mk g))

end Pushforward

/-! ### The open-subscheme form -/

section Scheme

open DCAG.AlgebraicGeometry.AffineQcohRestriction

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

/-- An open contained in `V` is the image of its preimage in `V`. -/
theorem image_preimage_of_le {S : Scheme.{u}} {V W : S.Opens} (hW : W ≤ V) :
    V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr hW

/-- Let `A` be a sheaf of rings on a scheme `S`. A morphism of `A`-modules is an isomorphism if its
restrictions to the members of an open covering of `S` are. -/
theorem isIso_of_isIso_restrictOver {S : Scheme.{u}}
    {A : Sheaf (Opens.grothendieckTopology S) RingCat.{u}} {G H : SheafOfModules.{u} A}
    (φ : G ⟶ H) {ι : Type*} (V : ι → S.Opens) (hV : IsOpenCover V)
    (h : ∀ i, IsIso ((restrictOver (V i) A).map φ)) : IsIso φ := by
  refine isIso_of_coversTop ((Opens.coversTop_iff _ V).mpr hV) φ fun i W g ↦ ?_
  refine isIso_val_app_congr φ (congrArg op (image_preimage_of_le (leOfHom g))) ?_
  exact isIso_val_app_of_isIso_pushforward (𝟙 (restrictRing (V i) A)) φ (h i)
    (op ((V i).ι ⁻¹ᵁ W))

end Scheme

end DCAG.AlgebraicGeometry.QcohRestrictEquiv

end
