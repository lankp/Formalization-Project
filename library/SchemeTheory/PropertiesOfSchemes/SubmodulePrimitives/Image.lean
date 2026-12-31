/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmodulePrimitives/Image.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleLocalSummand
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic

/-!
# Subobjects and submodules of a module on a scheme

For a module `F`, a `CategoryTheory.Subobject F` is a class of monomorphisms to `F`, a
`SheafOfModules.Submodule F` a family of submodules of the sections.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.ofHom`: the submodule of sections locally in the image
  of a morphism
* `DCAG.AlgebraicGeometry.SubmodulePrimitives.imageIso`: for a monomorphism it is isomorphic to the
  source.
* `DCAG.AlgebraicGeometry.SubmodulePrimitives.ofSubobject`: the submodule given by a subobject

## Main results

* `DCAG.AlgebraicGeometry.SubmodulePrimitives.obj_ofHom_of_mono`: for a monomorphism, the sections
  of `ofHom f` over `U` are the images of sections over `U`.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.SubmodulePrimitives

variable {X : Scheme.{u}} {F : X.Modules}

/-- The submodule of sections of `F` that lie locally in the image of `f`. -/
def ofHom {A : X.Modules} (f : A ⟶ F) : F.Submodule :=
  DCAG.SheafOfModules.localImage f.val

/-- The submodule `ofHom f` as an object of `X.Modules`. -/
def imageModule {A : X.Modules} (f : A ⟶ F) : X.Modules :=
  (ofHom f).toSheafOfModules

/-- The inclusion of `imageModule f` into `F`. -/
def imageModuleι {A : X.Modules} (f : A ⟶ F) : imageModule f ⟶ F :=
  (ofHom f).ι

/-- The factorization of `f` through its image. -/
def toImageModule {A : X.Modules} (f : A ⟶ F) : A ⟶ imageModule f :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimage
    (DCAG.SheafOfModules.toLocalImage f.val)

/-- The composite of `toImageModule f` and `imageModuleι f` is `f`. -/
@[simp]
theorem toImageModule_imageModuleι {A : X.Modules} (f : A ⟶ F) :
    toImageModule f ≫ imageModuleι f = f :=
  SheafOfModules.hom_ext (DCAG.SheafOfModules.toLocalImage_ι f.val)

/-- A section lies in `ofHom f` if and only if it lies locally in the image of `f`. -/
theorem mem_ofHom_iff {A : X.Modules} (f : A ⟶ F) {U : X.Opens} (s : Γ(F, U)) :
    s ∈ (ofHom f).obj (op U) ↔
      ∀ x ∈ U, ∃ (V : X.Opens) (hVU : V ≤ U), x ∈ V ∧
        ∃ t : Γ(A, V), f.app V t = F.presheaf.map (homOfLE hVU).op s := by
  refine ⟨fun hs x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := hs x hx
    exact ⟨V, i.le, hxV, t, ht⟩
  · obtain ⟨V, hVU, hxV, t, ht⟩ := h x hx
    exact ⟨V, homOfLE hVU, ⟨t, ht⟩, hxV⟩

/-- The images of sections over `U` lie in `ofHom f`. -/
theorem le_obj_ofHom {A : X.Modules} (f : A ⟶ F) (U : X.Opens) :
    LinearMap.range (f.val.app (op U)).hom ≤ (ofHom f).obj (op U) := by
  rintro s ⟨t, rfl⟩ x hx
  exact ⟨U, homOfLE le_rfl, ⟨A.val.map (homOfLE le_rfl).op t,
    PresheafOfModules.naturality_apply f.val (homOfLE (le_rfl : U ≤ U)).op t⟩, hx⟩

/-- For a monomorphism `f`, the map `toImageModule f` is a monomorphism. -/
instance mono_toImageModule {A : X.Modules} (f : A ⟶ F) [Mono f] : Mono (toImageModule f) :=
  mono_of_mono_fac (toImageModule_imageModuleι f)

/-- For a monomorphism `f`, the map `toImageModule f` is an isomorphism. -/
instance isIso_toImageModule {A : X.Modules} (f : A ⟶ F) [Mono f] :
    IsIso (toImageModule f) := by
  refine CardinalGeneration.isIso_of_mono_of_locallySurjective (toImageModule f)
    fun U s x hx ↦ ?_
  obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := s.2 x hx
  exact ⟨V, i.le, hxV, t, Subtype.ext ht⟩

/-- The isomorphism of the source of a monomorphism with its image. -/
def imageIso {A : X.Modules} (f : A ⟶ F) [Mono f] : A ≅ imageModule f :=
  asIso (toImageModule f)

/-- The map of `imageIso f` is `toImageModule f`. -/
@[simp]
theorem imageIso_hom {A : X.Modules} (f : A ⟶ F) [Mono f] :
    (imageIso f).hom = toImageModule f :=
  rfl

/-- The composite of `imageIso f` and the inclusion is `f`. -/
@[reassoc (attr := simp)]
theorem imageIso_hom_imageModuleι {A : X.Modules} (f : A ⟶ F) [Mono f] :
    (imageIso f).hom ≫ imageModuleι f = f :=
  toImageModule_imageModuleι f

/-- The composite of the inverse of `imageIso f` and `f` is the inclusion. -/
@[reassoc (attr := simp)]
theorem imageIso_inv_comp {A : X.Modules} (f : A ⟶ F) [Mono f] :
    (imageIso f).inv ≫ f = imageModuleι f :=
  (Iso.inv_comp_eq _).2 (imageIso_hom_imageModuleι f).symm

/-- For a monomorphism `f`, the inclusion `imageModuleι f` is a monomorphism. -/
instance mono_imageModuleι {A : X.Modules} (f : A ⟶ F) [Mono f] : Mono (imageModuleι f) := by
  rw [← imageIso_inv_comp f]
  infer_instance

/-- For a monomorphism `f`, the sections of `ofHom f` over `U` are the images of sections over
`U`. -/
theorem obj_ofHom_of_mono {A : X.Modules} (f : A ⟶ F) [Mono f] (U : X.Opens) :
    (ofHom f).obj (op U) = LinearMap.range (f.val.app (op U)).hom := by
  refine le_antisymm (fun s hs ↦ ?_) (le_obj_ofHom f U)
  have hbij := (ConcreteCategory.isIso_iff_bijective ((toImageModule f).app U)).1
    (Scheme.Modules.Hom.isIso_iff_isIso_app.1 (isIso_toImageModule f) U)
  obtain ⟨t, ht⟩ := hbij.2 (⟨s, hs⟩ : Γ(imageModule f, U))
  exact ⟨t, congrArg ((imageModuleι f).app U) ht⟩

/-- The submodule given by a subobject. -/
def ofSubobject (P : Subobject F) : F.Submodule :=
  ofHom P.arrow

/-- The module of a subobject is isomorphic to that of `ofSubobject P`. -/
def ofSubobjectIso (P : Subobject F) : (P : X.Modules) ≅ imageModule P.arrow :=
  imageIso P.arrow

end DCAG.AlgebraicGeometry.SubmodulePrimitives
