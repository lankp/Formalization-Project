/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleImageSubmoduleAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The image submodule of a morphism of quasi-coherent modules on an algebraic space

Let `F` be an algebraic space and `φ : G ⟶ M` a morphism of `𝒪_F`-modules on the small étale site.
The submodule of `M` of the sections that lie locally in the range of `φ` is the image of `φ`. If
`G` and `M` are quasi-coherent, then so is the image, and over every affine étale chart its sections
are the range of `φ`. It is of finite type if `G` is.

## Main definitions

* `AlgebraicGeometry.Space.toImageSubmodule`: the factorization of a morphism of `𝒪_F`-modules
  through its image submodule.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_imageSubmodule`: the image submodule of a morphism
  of quasi-coherent `𝒪_F`-modules is quasi-coherent.
* `AlgebraicGeometry.Space.mem_imageSubmodule_iff_of_isAffine`: over an affine étale chart, the
  sections of the image submodule of a morphism of quasi-coherent `𝒪_F`-modules are the range of the
  morphism.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.SheafOfModules.ImageSubsheaf

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {G M : Modules.{u, u} B S hS F hF}

/-- The factorization of a morphism of `𝒪_F`-modules through its image submodule. -/
noncomputable def toImageSubmodule (φ : G ⟶ M) : G ⟶ (imageSubmodule φ).toSheafOfModules :=
  DCAG.SheafOfModules.sheafFactorThruSubmodule φ (imageSubmodule φ)
    (fun _ m ↦ apply_mem_imageSubmodule φ m)

/-- The factorization through the image submodule, followed by its inclusion, is `φ`. -/
@[reassoc (attr := simp)]
theorem toImageSubmodule_ι (φ : G ⟶ M) : toImageSubmodule φ ≫ (imageSubmodule φ).ι = φ :=
  DCAG.SheafOfModules.sheafFactorThruSubmodule_ι _ _ _

/-- The factorization through the image submodule is an epimorphism. -/
instance epi_toImageSubmodule (φ : G ⟶ M) : Epi (toImageSubmodule φ) := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {U} s ↦ ?_⟩
  refine GrothendieckTopology.superset_covering _ (fun V g hg ↦ ?_) s.2
  obtain ⟨m, hm⟩ := (mem_rangeSubmodule_obj_iff φ _ _).1 hg
  exact ⟨m, Subtype.ext hm⟩

/-- The image submodule of a morphism of quasi-coherent `𝒪_F`-modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_imageSubmodule (φ : G ⟶ M) (hG : G.IsQuasicoherentOnSite)
    (hM : M.IsQuasicoherentOnSite) :
    (imageSubmodule φ).toSheafOfModules.IsQuasicoherentOnSite :=
  have : StrongEpi (toImageSubmodule φ) := strongEpi_of_epi _
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (image.isoStrongEpiMono (toImageSubmodule φ) (imageSubmodule φ).ι
      (toImageSubmodule_ι φ)).symm
    (isQuasicoherentOnSite_image B S hS F hF φ hG hM)

/-- Over an affine étale chart the factorization of a morphism of quasi-coherent modules through its
image submodule is surjective on sections. -/
theorem surjective_toImageSubmodule_app (φ : G ⟶ M) (hG : G.IsQuasicoherentOnSite)
    (hM : M.IsQuasicoherentOnSite) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective ((toImageSubmodule φ).val.app (op W)) :=
  surjective_val_app_of_epi_of_isQuasicoherentOnSite _ inferInstance hG
    (isQuasicoherentOnSite_imageSubmodule φ hG hM) W hW

/-- Over an affine étale chart, the sections of the image submodule of a morphism of quasi-coherent
`𝒪_F`-modules are the range of the morphism. -/
theorem mem_imageSubmodule_iff_of_isAffine (φ : G ⟶ M) (hG : G.IsQuasicoherentOnSite)
    (hM : M.IsQuasicoherentOnSite) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (x : M.val.obj (op W)) :
    x ∈ (imageSubmodule φ).obj (op W) ↔ ∃ y, φ.val.app (op W) y = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ apply_mem_imageSubmodule φ y⟩
  obtain ⟨y, hy⟩ := surjective_toImageSubmodule_app φ hG hM W hW ⟨x, hx⟩
  exact ⟨y, congrArg Subtype.val hy⟩

end AlgebraicGeometry.Space

end
