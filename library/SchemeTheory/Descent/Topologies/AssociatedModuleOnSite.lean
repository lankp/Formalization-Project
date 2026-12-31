/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleOnSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf

/-!
# The associated module of a quasi-coherent module on a site

Let `F` be a quasi-coherent module on a scheme `S`, and `C` a category with a functor to the schemes
over `S`.

## Main definitions

* `DCAG.Sites.associatedPresheaf`: the presheaf of abelian groups `T ↦ Γ(T, F_T)` on `C`.
* `DCAG.Sites.associatedModulePresheaf`: the same as a presheaf of modules over `T ↦ Γ(T, 𝒪_T)`.
* `DCAG.Sites.siteStructureSheaf`, `DCAG.Sites.siteAssociatedModule`: the sheaf of rings and the
  sheaf of modules, if both presheaves are sheaves.

## Main results

* `AlgebraicGeometry.pullbackSectionsMap_smul`: the restriction maps of `T ↦ Γ(T, F_T)` are
  semilinear.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Semilinearity -/

/-- The restriction map of a module from `g⁻¹ ⊤` to `⊤` is the identity. -/
theorem Scheme.Modules.presheaf_map_top_eq_id {X Y : Scheme.{u}} (g : X ⟶ Y)
    (e : (⊤ : X.Opens) ⟶ g ⁻¹ᵁ ⊤) (M : X.Modules) : M.presheaf.map e.op = 𝟙 _ :=
  have h : e.op = 𝟙 (op (g ⁻¹ᵁ ⊤)) := Subsingleton.elim _ _
  Eq.trans (congrArg M.presheaf.map h) (M.presheaf.map_id _)

/-- A morphism of modules from `M` to a direct image `g_* N` is semilinear on global sections. -/
theorem appTop_map_smul {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward g).obj N) (e : (⊤ : X.Opens) ⟶ g ⁻¹ᵁ ⊤)
    (r : Γ(Y, ⊤)) (m : Γ(M, ⊤)) :
    N.presheaf.map e.op (φ.app ⊤ (r • m)) =
      g.appTop r • N.presheaf.map e.op (φ.app ⊤ m) := by
  rw [Scheme.Modules.presheaf_map_top_eq_id g e N]
  exact Scheme.Modules.Hom.app_smul ..

/-- For a morphism `X ⟶ Y` over `S`, the map `Γ(Y, F_Y) → Γ(X, F_X)` is semilinear. -/
theorem pullbackSectionsMap_smul {S : Scheme.{u}} (F : S.Modules) {X Y : Over S}
    (g : X ⟶ Y) (r : Γ(Y.left, ⊤)) (m : Γ((Scheme.Modules.pullback Y.hom).obj F, ⊤)) :
    pullbackSectionsMap F g (r • m) = g.left.appTop r • pullbackSectionsMap F g m :=
  appTop_map_smul g.left
    ((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app
        ((Scheme.Modules.pullback Y.hom).obj F) ≫
      (Scheme.Modules.pushforward g.left).map
        ((Scheme.Modules.pullbackComp g.left Y.hom).hom.app F ≫
          (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F))
    (eqToHom (by simp)) r m

end AlgebraicGeometry

namespace DCAG.Sites

open AlgebraicGeometry

variable (S : Scheme.{u}) (F : S.Modules)
  {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S)

/-! ### The associated presheaf of modules -/

/-- The presheaf of abelian groups `T ↦ Γ(T, F_T)` on `C`. -/
noncomputable abbrev associatedPresheaf : Cᵒᵖ ⥤ AddCommGrpCat.{u} :=
  toOver.op ⋙ quasiCoherentPresheafFunctor S F

/-- The module structure of `Γ(T, F_T)` over `Γ(T, 𝒪_T)`. -/
@[instance_reducible]
noncomputable def associatedPresheafModule (X : Cᵒᵖ) :
    Module ((structurePresheaf S toOver).obj X) ((associatedPresheaf S F toOver).obj X) :=
  inferInstanceAs (Module Γ((toOver.obj X.unop).left, ⊤)
    Γ((Scheme.Modules.pullback (toOver.obj X.unop).hom).obj F, ⊤))

/-- The restriction maps of `associatedPresheaf` are semilinear over those of
`structurePresheaf`. -/
@[stacks 03DU "module restriction maps"]
theorem associatedPresheaf_map_smul {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (r : (structurePresheaf S toOver).obj X) (m : (associatedPresheaf S F toOver).obj X) :
    letI := associatedPresheafModule S F toOver X
    letI := associatedPresheafModule S F toOver Y
    (associatedPresheaf S F toOver).map f (r • m) =
      (structurePresheaf S toOver).map f r • (associatedPresheaf S F toOver).map f m :=
  pullbackSectionsMap_smul F (toOver.map f.unop) r m

/-- The presheaf of modules `T ↦ Γ(T, F_T)` over `structurePresheaf`. -/
noncomputable def associatedModulePresheaf :
    PresheafOfModules.{u} (structurePresheaf S toOver) :=
  letI : ∀ X, Module ((structurePresheaf S toOver).obj X)
      ((associatedPresheaf S F toOver).obj X) := associatedPresheafModule S F toOver
  PresheafOfModules.ofPresheaf (associatedPresheaf S F toOver)
    (fun _ _ f r m ↦ associatedPresheaf_map_smul S F toOver f r m)

/-- The presheaf of abelian groups of `associatedModulePresheaf` is `associatedPresheaf`. -/
@[simp]
theorem associatedModulePresheaf_presheaf :
    (associatedModulePresheaf S F toOver).presheaf = associatedPresheaf S F toOver := rfl

/-! ### The associated sheaf of modules -/

variable (J : GrothendieckTopology C)

/-- The sheaf of rings `T ↦ Γ(T, 𝒪_T)`, if this presheaf is a sheaf. -/
noncomputable def siteStructureSheaf
    (hR : Presheaf.IsSheaf J (structurePresheaf S toOver)) : Sheaf J RingCat.{u} :=
  ⟨structurePresheaf S toOver, hR⟩

/-- The presheaf of `siteStructureSheaf` is `structurePresheaf`. -/
@[simp]
theorem siteStructureSheaf_obj
    (hR : Presheaf.IsSheaf J (structurePresheaf S toOver)) :
    (siteStructureSheaf S toOver J hR).obj = structurePresheaf S toOver := rfl

/-- The sheaf of modules `T ↦ Γ(T, F_T)`, if this presheaf and `T ↦ Γ(T, 𝒪_T)` are sheaves. -/
noncomputable def siteAssociatedModule
    (hR : Presheaf.IsSheaf J (structurePresheaf S toOver))
    (hM : Presheaf.IsSheaf J (associatedPresheaf S F toOver)) :
    SheafOfModules.{u} (siteStructureSheaf S toOver J hR) :=
  ⟨associatedModulePresheaf S F toOver, hM⟩

/-- The presheaf of abelian groups of `siteAssociatedModule` is `associatedPresheaf`. -/
@[simp]
theorem siteAssociatedModule_presheaf
    (hR : Presheaf.IsSheaf J (structurePresheaf S toOver))
    (hM : Presheaf.IsSheaf J (associatedPresheaf S F toOver)) :
    (siteAssociatedModule S F toOver J hR hM).val.presheaf =
      associatedPresheaf S F toOver := rfl

end DCAG.Sites
