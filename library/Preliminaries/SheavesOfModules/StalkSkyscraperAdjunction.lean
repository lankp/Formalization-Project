/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkSkyscraperAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Skyscraper

/-!
# The adjunction of stalk and skyscraper sheaf

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkSkyscraperUp`: the morphism from `M` to the skyscraper
  sheaf of `N` that a homomorphism `M_x → N` gives.
* `AlgebraicGeometry.SheafOfModules.stalkSkyscraperDown`: the homomorphism `M_x → N` that a morphism
  from `M` to the skyscraper sheaf of `N` gives.
* `AlgebraicGeometry.SheafOfModules.stalkSkyscraperHomEquiv`: Homomorphisms `M_x → N` are the
  morphisms from `M` to the skyscraper sheaf of `N`.
* `AlgebraicGeometry.SheafOfModules.stalkSkyscraperAdjunction`: the stalk at `x` is left adjoint to
  the skyscraper sheaf at `x`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 009A](https://stacks.math.columbia.edu/tag/009A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

attribute [local instance] skyscraperModule

section Key

variable (N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))

/-- A section of the skyscraper sheaf over a neighbourhood of `x` is a constant function. -/
theorem skyscraper_eq_const (U : Opens X) (hxU : x ∈ U)
    (t : (skyscraperVal O x N).obj (op U)) : t = (fun _ ↦ t ⟨hxU⟩) :=
  funext fun _ ↦ congrArg t (Subsingleton.elim _ _)

/-- The isomorphism of the stalk of the skyscraper sheaf of `N` with `N` sends the germ of a section
to its value. -/
theorem germ_skyscraperStalkIsoObj_hom (U : Opens X) (hxU : x ∈ U)
    (t : (skyscraperVal O x N).obj (op U)) :
    (skyscraperStalkIsoObj O x N).hom.hom
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
          (skyscraperVal O x N).presheaf U x hxU).hom t) =
      t ⟨hxU⟩ := by
  have h1 : (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        (skyscraperVal O x N).presheaf U x hxU).hom t =
      (toSkyscraperStalk O x N).hom (t ⟨hxU⟩) :=
    (congrArg (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
      (skyscraperVal O x N).presheaf U x hxU).hom
      (skyscraper_eq_const O x N U hxU t)).trans
      (germ_skyscraper_const O x N U hxU (t ⟨hxU⟩))
  exact h1 ▸ (skyscraperStalkEquiv O x N).symm_apply_apply (t ⟨hxU⟩)

end Key

section HomEquiv

variable {M₁ M₂ : _root_.SheafOfModules.{u} O}
  {N₁ N₂ : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)}

variable (M : _root_.SheafOfModules.{u} O)
  (N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))

/-- The morphism from `M` to the skyscraper sheaf of `N` that a homomorphism `M_x → N` gives, for
sheaves of groups. -/
def stalkSkyscraperUpAb (g : stalkObj O x M ⟶ N) :
    M.val.presheaf ⟶ (skyscraperVal O x N).presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s h ↦ g.hom ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        M.val.presheaf U.unop x h.down).hom s)
      map_zero' := funext fun _ ↦ (congrArg g.hom (map_zero _)).trans (map_zero g.hom)
      map_add' := fun a b ↦ funext fun _ ↦
        (congrArg g.hom (map_add _ a b)).trans (map_add g.hom _ _) }
  naturality {U V} i := by
    ext s
    exact funext fun h ↦ congrArg g.hom
      (TopCat.Presheaf.germ_res_apply M.val.presheaf i.unop x h.down s)

/-- The morphism from `M` to the skyscraper sheaf of `N` that a homomorphism `M_x → N` gives. -/
def stalkSkyscraperUp (g : stalkObj O x M ⟶ N) : M ⟶ skyscraperObj O x N where
  val := PresheafOfModules.homMk (stalkSkyscraperUpAb O x M N g) (fun U r m ↦ funext fun h ↦
    ((congrArg g.hom (germ_hom_smul O x M.val U.unop h.down r m)).trans
      (map_smul g.hom _ _)).trans
      (skyscraperModule_smul_apply O x N U r
        (stalkSkyscraperUpAb O x M N g |>.app U |>.hom m) h).symm)

/-- The morphism of `g : M_x → N` sends a section to the value of `g` at its germ. -/
@[simp]
theorem stalkSkyscraperUp_val_app_apply (g : stalkObj O x M ⟶ N) (U : (Opens X)ᵒᵖ)
    (s : M.val.obj U) (h : PLift (x ∈ U.unop)) :
    (stalkSkyscraperUp O x M N g).val.app U s h =
      g.hom ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        M.val.presheaf U.unop x h.down).hom s) :=
  rfl

/-- The homomorphism `M_x → N` that a morphism from `M` to the skyscraper sheaf of `N` gives. -/
def stalkSkyscraperDown (φ : M ⟶ skyscraperObj O x N) : stalkObj O x M ⟶ N :=
  (stalkFunctor O x).map φ ≫ (skyscraperStalkIsoObj O x N).hom

/-- The homomorphism of a morphism `φ` sends the germ of `s` to the value of `φ s`. -/
theorem stalkSkyscraperDown_germ (φ : M ⟶ skyscraperObj O x N) (U : Opens X) (hxU : x ∈ U)
    (s : M.val.obj (op U)) :
    (stalkSkyscraperDown O x M N φ).hom
        ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
          M.val.presheaf U x hxU).hom s) =
      φ.val.app (op U) s ⟨hxU⟩ := by
  have hmap : ((stalkFunctor O x).map φ).hom
      ((TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        M.val.presheaf U x hxU).hom s) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        (skyscraperVal O x N).presheaf U x hxU).hom (φ.val.app (op U) s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U x hxU
      ((PresheafOfModules.toPresheaf O.obj).map φ.val) s
  exact (congrArg (skyscraperStalkIsoObj O x N).hom.hom hmap).trans
    (germ_skyscraperStalkIsoObj_hom O x N U hxU (φ.val.app (op U) s))

/-- The construction `stalkSkyscraperUp` is a left inverse of `stalkSkyscraperDown`. -/
theorem stalkSkyscraperUp_down (φ : M ⟶ skyscraperObj O x N) :
    stalkSkyscraperUp O x M N (stalkSkyscraperDown O x M N φ) = φ := by
  refine _root_.SheafOfModules.hom_ext (PresheafOfModules.Hom.ext ?_)
  ext U s
  exact funext fun h ↦ stalkSkyscraperDown_germ O x M N φ U.unop h.down s

/-- The construction `stalkSkyscraperDown` is a left inverse of `stalkSkyscraperUp`. -/
theorem stalkSkyscraperDown_up (g : stalkObj O x M ⟶ N) :
    stalkSkyscraperDown O x M N (stalkSkyscraperUp O x M N g) = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  obtain ⟨U, hxU, s, hs⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
  exact hs ▸ (stalkSkyscraperDown_germ O x M N (stalkSkyscraperUp O x M N g) U hxU s)

/-- Homomorphisms `M_x → N` are the morphisms from `M` to the skyscraper sheaf of `N`. -/
def stalkSkyscraperHomEquiv : (stalkObj O x M ⟶ N) ≃ (M ⟶ skyscraperObj O x N) where
  toFun := stalkSkyscraperUp O x M N
  invFun := stalkSkyscraperDown O x M N
  left_inv := stalkSkyscraperDown_up O x M N
  right_inv := stalkSkyscraperUp_down O x M N

end HomEquiv

section Naturality

variable {M₁ M₂ : _root_.SheafOfModules.{u} O}
  {N N₁ N₂ : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)}

/-- The construction `stalkSkyscraperUp` is natural in `N`. -/
theorem stalkSkyscraperUp_naturality_right (M : _root_.SheafOfModules.{u} O)
    (g : stalkObj O x M ⟶ N₁) (k : N₁ ⟶ N₂) :
    stalkSkyscraperUp O x M N₂ (g ≫ k) =
      stalkSkyscraperUp O x M N₁ g ≫ (skyscraperFunctor O x).map k :=
  rfl

/-- The construction `stalkSkyscraperDown` is natural in `M`. -/
theorem stalkSkyscraperDown_naturality_left (ψ : M₁ ⟶ M₂) (φ : M₂ ⟶ skyscraperObj O x N) :
    stalkSkyscraperDown O x M₁ N (ψ ≫ φ) =
      (stalkFunctor O x).map ψ ≫ stalkSkyscraperDown O x M₂ N φ :=
  (congrArg (fun k ↦ k ≫ (skyscraperStalkIsoObj O x N).hom)
    ((stalkFunctor O x).map_comp ψ φ)).trans (Category.assoc _ _ _)

end Naturality

/-- The stalk at `x` is left adjoint to the skyscraper sheaf at `x`. -/
def stalkSkyscraperAdjunction : stalkFunctor O x ⊣ skyscraperFunctor O x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦ stalkSkyscraperHomEquiv O x M N
      homEquiv_naturality_left_symm := fun ψ φ ↦
        stalkSkyscraperDown_naturality_left O x ψ φ
      homEquiv_naturality_right := fun g k ↦
        stalkSkyscraperUp_naturality_right O x _ g k }

/-- The stalk is a left adjoint. -/
instance stalkFunctor_isLeftAdjoint : (stalkFunctor O x).IsLeftAdjoint :=
  (stalkSkyscraperAdjunction O x).isLeftAdjoint

/-- The skyscraper sheaf is a right adjoint. -/
instance skyscraperFunctor_isRightAdjoint : (skyscraperFunctor O x).IsRightAdjoint :=
  (stalkSkyscraperAdjunction O x).isRightAdjoint

end AlgebraicGeometry.SheafOfModules

end
