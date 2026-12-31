/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleInverseImageReflectsZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleToposMorphism

/-!
# The inverse image along `S_étale ⟶ S_Zar` reflects zero

Let `S` be a scheme and `ε : S_étale ⟶ S_Zar` the morphism of topoi. If the inverse image `ε⁻¹𝓕` of
a sheaf of modules `𝓕` is zero, then `𝓕` is zero.

## Main definitions

* `AlgebraicGeometry.SmallEtale.imageOpenPresheaf`: the presheaf `V ↦ F(im V)` on the small étale
  site of `S`, for a sheaf of sets `F` on `S`.
* `AlgebraicGeometry.SmallEtale.imageOpenToInverseImage`: the isomorphism of its sheafification with
  `ε⁻¹F`.

## Main results

* `AlgebraicGeometry.SmallEtale.injective_toSheafify_imageOpenPresheaf`: the map from `V ↦ F(im V)`
  to its sheafification is injective on sections over an open of `S`.
* `AlgebraicGeometry.SmallEtale.subsingleton_obj_of_subsingleton_toposInverseImage`: if the sets of
  sections of `ε⁻¹F` have at most one element, then so do those of `F`.
* `AlgebraicGeometry.SmallEtale.isZero_of_isZero_inverseImageModules`: the functor `ε⁻¹` on sheaves
  of modules reflects zero.

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03WT](https://stacks.math.columbia.edu/tag/03WT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The weak equivalences of presheaves of sets on the small étale site of `S` are the locally
bijective morphisms. -/
instance wEqualsLocallyBijective_type :
    (topology B S hS).WEqualsLocallyBijective (Type u) :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The presheaf of sets `V ↦ F(im V)` on the small étale site of `S`, for a sheaf of sets `F` on
`S`. It is a definition, so that the instances for its sheafification are found. -/
def imageOpenPresheaf (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u)) :
    (SmallEtale B S hS)ᵒᵖ ⥤ Type u :=
  (imageOpenFunctor B S hS).op ⋙ F.obj

/-- The sections of `imageOpenPresheaf` over `V` are the sections of `F` over the image of `V`. -/
@[simp]
theorem imageOpenPresheaf_obj (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u))
    (V : (SmallEtale B S hS)ᵒᵖ) :
    (imageOpenPresheaf B S hS F).obj V = F.obj.obj (op (imageOpen B S hS V.unop)) := rfl

/-- The comparison of the sheafification of `V ↦ F(im V)` with the inverse image `ε⁻¹F`. -/
noncomputable def imageOpenToInverseImage
    (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u)) :
    sheafify (topology B S hS) (imageOpenPresheaf B S hS F) ⟶
      ((toposInverseImage B S hS).obj F).obj :=
  ((toposInverseImageAuxIso B S hS).app F).hom.hom

/-- The comparison `imageOpenToInverseImage` is an isomorphism. -/
instance isIso_imageOpenToInverseImage
    (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u)) :
    IsIso (imageOpenToInverseImage B S hS F) :=
  inferInstanceAs (IsIso ((sheafToPresheaf (topology B S hS) (Type u)).mapIso
    ((toposInverseImageAuxIso B S hS).app F)).hom)

/-- For a sheaf of sets `F` on `S`, the map from the presheaf `V ↦ F(im V)` to its sheafification
is injective on sections over an open of `S`. -/
theorem injective_toSheafify_imageOpenPresheaf
    (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u)) (U : S.Opens) :
    Function.Injective
      ((toSheafify (topology B S hS) (imageOpenPresheaf B S hS F)).app
        (op (opensObj B S hS U))) := by
  intro x y hxy
  have hcov := Presheaf.equalizerSieve_mem (topology B S hS)
    (toSheafify (topology B S hS) (imageOpenPresheaf B S hS F)) x y hxy
  refine F.2.isSeparated (imageOpen B S hS (opensObj B S hS U))
    (Presheaf.equalizerSieve (F := F.obj) x y) ?_ x y (fun _ _ hf ↦ by exact hf)
  intro p hp
  obtain ⟨q, hq⟩ : p ∈ Set.range ⇑U.ι := hp
  obtain ⟨W, g, hg, w, hw⟩ := exists_mem_arrows_mem_range B S hS hcov q
  refine ⟨imageOpen B S hS W, homOfLE (imageOpen_le_imageOpen B S hS g), hg, w, ?_⟩
  change (W.obj.hom.hom) w = p
  rw [BigEtaleOver.hom_hom_eq B S hS g.hom]
  change U.ι.base ((toScheme B S hS).map g w) = p
  rw [hw, hq]

/-- If the sets of sections of `ε⁻¹F` have at most one element, then so do the sets of sections
of `F`. -/
theorem subsingleton_obj_of_subsingleton_toposInverseImage
    (F : Sheaf (Opens.grothendieckTopology ↥S) (Type u))
    (h : ∀ T : (SmallEtale B S hS)ᵒᵖ,
      Subsingleton (((toposInverseImage B S hS).obj F).obj.obj T))
    (U : S.Opens) : Subsingleton (F.obj.obj (op U)) := by
  have hinj : Function.Injective
      ((imageOpenToInverseImage B S hS F).app (op (opensObj B S hS U))) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h1 : Subsingleton ((sheafify (topology B S hS) (imageOpenPresheaf B S hS F)).obj
      (op (opensObj B S hS U))) :=
    ⟨fun x y ↦ hinj ((h _).elim _ _)⟩
  have h2 : Subsingleton (F.obj.obj (op (imageOpen B S hS (opensObj B S hS U)))) :=
    ⟨fun x y ↦ injective_toSheafify_imageOpenPresheaf B S hS F U (h1.elim _ _)⟩
  rwa [imageOpen_opensObj] at h2

/-- The inverse image `ε⁻¹` of sheaves of modules along the morphism of topoi
`ε : S_étale ⟶ S_Zar`. Its categories are written out, so that the universes of the two sites are
found by unification. -/
noncomputable abbrev toZariskiModuleInverseImage :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O) ⥤
      SheafOfModules.{u} (inverseImageRingSheaf (toposHom B S hS)
        (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O)) :=
  inverseImageModules (toposHom B S hS)
    (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O)

/-- A sheaf of `𝒪_S`-modules `𝓕` with `ε⁻¹𝓕 = 0` is zero. -/
theorem isZero_of_isZero_inverseImageModules
    (𝓕 : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O))
    (h : IsZero ((toZariskiModuleInverseImage B S hS).obj 𝓕)) :
    IsZero 𝓕 := by
  let F : Sheaf (Opens.grothendieckTopology ↥S) (Type u) :=
    Sheaf.moduleSheaf.{u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O) 𝓕
  exact DCAG.SheafOfModules.isZero_of_forall_subsingleton_sections.{u, u, u} 𝓕 fun V ↦
    subsingleton_obj_of_subsingleton_toposInverseImage B S hS F
      (fun T ↦ DCAG.subsingleton_of_isZero h T) V.unop

end AlgebraicGeometry.SmallEtale

end
