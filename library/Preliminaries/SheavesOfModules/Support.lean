/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Ring.Limits
public import Preliminaries.SheavesOfModules.SupportSection
import Preliminaries.Tags.StacksAttribute

/-!
# Sections with support in a closed set

## Main definitions

* `AlgebraicGeometry.SheafOfModules.supportedSections`: the subgroup of sections over `U` whose
  germs outside `Z` are zero.
* `AlgebraicGeometry.SheafOfModules.supportedSectionsSheaf`: the sheaf of sections of `F` with
  support in `Z`.
* `AlgebraicGeometry.SheafOfModules.moduleSheafOfModules`: a sheaf of modules on a ringed space as
  an object of `AlgebraicGeometry.RingedSpace.ModuleSheaf`.

## References

* [Stacks Project, Tag 01AT](https://stacks.math.columbia.edu/tag/01AT)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat

add_to_stacks 01AT "parts (1) and (2): sheaf support"
  AlgebraicGeometry.RingedSpace.ModuleSheaf.supp
add_to_stacks 01AT "part (3): section support"
  AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection

namespace AlgebraicGeometry.SheafOfModules

universe u

variable {X : TopCat.{u}}

/-- The subgroup of sections over `U` whose germs outside `Z` are zero. -/
def supportedSections (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u})
    (U : (Opens X)ᵒᵖ) : AddSubgroup (F.presheaf.obj U) where
  carrier := {s | ∀ (x : X) (hx : x ∈ unop U), x ∉ Z →
    F.presheaf.germ (unop U) x hx s = 0}
  zero_mem' := by
    intro x hx _
    exact map_zero (F.presheaf.germ (unop U) x hx).hom
  add_mem' := by
    intro s t hs ht x hx hxZ
    simp only [map_add, hs x hx hxZ, ht x hx hxZ, add_zero]
  neg_mem' := by
    intro s hs x hx hxZ
    simp only [map_neg, hs x hx hxZ, neg_zero]

/-- A section has support in `Z` if and only if its germs outside `Z` are zero. -/
@[simp]
lemma mem_supportedSections_iff (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u})
    (U : (Opens X)ᵒᵖ) (s : F.presheaf.obj U) :
    s ∈ supportedSections Z F U ↔
      ∀ (x : X) (hx : x ∈ unop U), x ∉ Z → F.presheaf.germ (unop U) x hx s = 0 :=
  Iff.rfl

/-- The restriction of a section with support in `Z` has support in `Z`. -/
lemma supportedSections_map {Z : Set X} {F : X.Sheaf AddCommGrpCat.{u}}
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) {s : F.presheaf.obj U}
    (hs : s ∈ supportedSections Z F U) :
    F.presheaf.map i s ∈ supportedSections Z F V := by
  intro x hxV hxZ
  simpa only [F.presheaf.germ_res_apply' i x hxV] using hs x (i.unop.le hxV) hxZ

/-- The presheaf of sections of `F` with support in `Z`. -/
@[implicit_reducible]
noncomputable def supportedSectionsPresheaf (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (supportedSections Z F U)
  map {U V} i := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ⟨F.presheaf.map i s.1, supportedSections_map i s.2⟩
      map_zero' := by simp
      map_add' := by simp }
  map_id U := by ext; simp
  map_comp i j := by ext; simp

/-- The inclusion of the presheaf of sections with support in `Z`. -/
@[implicit_reducible]
noncomputable def supportedSectionsPresheafι (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) : supportedSectionsPresheaf Z F ⟶ F.presheaf where
  app U := AddCommGrpCat.ofHom (supportedSections Z F U).subtype
  naturality _ _ i := by ext; rfl

instance (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u}) :
    Mono (supportedSectionsPresheafι Z F) := by
  apply +allowSynthFailures NatTrans.mono_of_mono_app
  intro U; rw [AddCommGrpCat.mono_iff_injective]; exact Subtype.val_injective

/-- The sections with support in `Z` as a subfunctor of the presheaf of sets of `F`. -/
private def supportedSectionsSubfunctor (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    Subfunctor (F.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}) where
  obj U := {s : (F.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u}).obj U |
    s ∈ supportedSections Z F U}
  map i _ hs := supportedSections_map i hs

/-- The sections with support in `Z` form a sheaf of sets. -/
private lemma supportedSectionsSubfunctor_isSheaf (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) :
    Presieve.IsSheaf (Opens.grothendieckTopology X)
      (supportedSectionsSubfunctor Z F).toFunctor := by
  rw [(supportedSectionsSubfunctor Z F).isSheaf_iff
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (GrothendieckTopology.HasSheafCompose.isSheaf F.presheaf F.2))]
  intro U s hs
  change s ∈ supportedSections Z F U
  intro x hx hxZ
  rw [Opens.mem_grothendieckTopology] at hs
  obtain ⟨W, g, hg, hxW⟩ := hs x hx
  simpa only [F.presheaf.germ_res_apply g x hxW] using
    (show F.presheaf.map g.op s ∈ supportedSections Z F (op W) from hg) x hxW hxZ

/-- The sheaf of sections of `F` with support in `Z`. -/
noncomputable def supportedSectionsSheaf (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) : X.Sheaf AddCommGrpCat.{u} :=
  ⟨supportedSectionsPresheaf Z F, by
    apply Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X)
      (s := CategoryTheory.forget AddCommGrpCat.{u})
    apply (isSheaf_iff_isSheaf_of_type _ _).mpr
    change Presieve.IsSheaf (Opens.grothendieckTopology X)
      (supportedSectionsSubfunctor Z F).toFunctor
    exact supportedSectionsSubfunctor_isSheaf Z F⟩

/-- The inclusion of the sheaf of sections with support in `Z`. -/
@[implicit_reducible]
noncomputable def supportedSectionsSheafι (Z : Set X)
    (F : X.Sheaf AddCommGrpCat.{u}) : supportedSectionsSheaf Z F ⟶ F :=
  ⟨supportedSectionsPresheafι Z F⟩

/-- On sections, `supportedSectionsSheafι` is the inclusion. -/
@[simp]
lemma supportedSectionsSheafι_app (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u})
    (U : (Opens X)ᵒᵖ) (s : (supportedSectionsSheaf Z F).presheaf.obj U) :
    (supportedSectionsSheafι Z F).hom.app U s = s.val :=
  rfl

/-- Restriction of sections with support in `Z` is that of `F`. -/
@[simp]
lemma supportedSectionsSheaf_map_val (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u})
    {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (s : (supportedSectionsSheaf Z F).presheaf.obj U) :
    ((supportedSectionsSheaf Z F).presheaf.map i s).val = F.presheaf.map i s.val :=
  rfl

instance (Z : Set X) (F : X.Sheaf AddCommGrpCat.{u}) :
    Mono (supportedSectionsSheafι Z F) := by
  have : Mono (supportedSectionsSheafι Z F).hom :=
    show Mono (supportedSectionsPresheafι Z F) from inferInstance
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

/-- A sheaf of modules on a ringed space as an object of
`AlgebraicGeometry.RingedSpace.ModuleSheaf`. -/
noncomputable def moduleSheafOfModules {Y : RingedSpace.{u, u}}
    (F : _root_.SheafOfModules.{u}
      ((sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj Y.sheaf)) :
    RingedSpace.ModuleSheaf Y where
  toPresheaf := F.val
  isSheaf := F.isSheaf

end AlgebraicGeometry.SheafOfModules
