/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjective/HProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Projective.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# H-projective morphisms

A morphism `X ⟶ S` is H-projective if there is a closed immersion over `S` of `X` into some `ℙⁿ_S`,
and H-quasi-projective if there is a quasi-compact immersion over `S` of `X` into some `ℙⁿ_S`.

## Main results

* `AlgebraicGeometry.IsProjectiveMorphism.isHQuasiProjective`,
  `AlgebraicGeometry.IsProjectiveMorphism.isProjective`: an H-projective morphism is
  H-quasi-projective and projective.
* `AlgebraicGeometry.isProjectiveMorphism_iff_isHQuasiProjective_and_isProper`: a morphism is
  H-projective if and only if it is H-quasi-projective and proper.
* `AlgebraicGeometry.exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective`: an
  H-quasi-projective morphism is an open immersion followed by an H-projective morphism.
* `AlgebraicGeometry.isLocallyProjective_of_isLocallyProjectiveMorphism`: a morphism that is
  H-projective over the members of an open covering of `S` is locally projective.

## References

* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 01W9](https://stacks.math.columbia.edu/tag/01W9)
* [Stacks Project, Tag 01WA](https://stacks.math.columbia.edu/tag/01WA)
* [Stacks Project, Tag 01WB](https://stacks.math.columbia.edu/tag/01WB)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SymGraded

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- An H-projective morphism is H-quasi-projective ([Stacks, Tag 01W9]). -/
@[stacks 01W9 "H-quasi-projective"]
theorem IsProjectiveMorphism.isHQuasiProjective (hf : IsProjectiveMorphism f) :
    IsHQuasiProjective f := by
  obtain ⟨n, i, hi, hif⟩ := hf
  have := hi
  exact ⟨n, i, inferInstance, inferInstance, hif⟩

/-- An H-projective morphism is projective ([Stacks, Tag 01W9]). -/
@[stacks 01W9 "projective"]
theorem IsProjectiveMorphism.isProjective (hf : IsProjectiveMorphism f) : IsProjective f := by
  obtain ⟨n, i, hi, hif⟩ := hf
  have := hi
  have hclosed :
      IsClosedImmersion (i ≫ (projectiveBundleIsoProjectiveSpace (X := S) n).inv) :=
    inferInstance
  have hcomm : (i ≫ (projectiveBundleIsoProjectiveSpace (X := S) n).inv) ≫
      (freeProjectiveBundle (X := S) n).toBase = f := by
    rw [Category.assoc, ← projectiveBundleIsoProjectiveSpace_hom_comp_fst (X := S) n,
      Iso.inv_hom_id_assoc]
    exact hif
  exact ⟨freeModule (coordIndex.{u} n), inferInstance, inferInstance,
    isQuasicoherentPieces_free _, i ≫ (projectiveBundleIsoProjectiveSpace (X := S) n).inv,
    hclosed, hcomm⟩

/-- A morphism is H-projective if and only if it is H-quasi-projective and proper ([Stacks, Tag
0BCL]). -/
@[stacks 0BCL "(2)", ega "II 5.5.3" "(i)+(ii) in H-form", ega "II 7.3.9" "special case"]
theorem isProjectiveMorphism_iff_isHQuasiProjective_and_isProper :
    IsProjectiveMorphism f ↔ IsHQuasiProjective f ∧ IsProper f := by
  refine ⟨fun hf ↦ ⟨hf.isHQuasiProjective, isProper_of_isProjectiveMorphism f hf⟩, ?_⟩
  rintro ⟨⟨n, i, hi, -, hif⟩, hf⟩
  have := hi
  have := isProper_projectiveSpaceOver n S
  have hcomp : IsProper (i ≫ (projectiveSpaceOver n S ↘ S)) := by
    rw [show i ≫ (projectiveSpaceOver n S ↘ S) = f from hif]
    exact hf
  have := hcomp
  have := IsProper.of_comp i (projectiveSpaceOver n S ↘ S)
  exact ⟨n, i, IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range, hif⟩

/-- An H-quasi-projective morphism is an open immersion followed by an H-projective morphism
([Stacks, Tag 01WA]). -/
@[stacks 01WA]
theorem exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective
    (hf : IsHQuasiProjective f) :
    ∃ (X' : Scheme.{u}) (j : X ⟶ X') (p : X' ⟶ S),
      IsOpenImmersion j ∧ IsProjectiveMorphism p ∧ j ≫ p = f := by
  obtain ⟨n, i, hi, hqc, hif⟩ := hf
  have := hi
  refine ⟨i.image, i.toImage, i.imageι ≫ (projectiveSpaceOver n S ↘ S),
    isOpenImmersion_toImage i (.inl hqc), ⟨n, i.imageι, inferInstance, rfl⟩, ?_⟩
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact hif

/-- Let `Y ≅ Y'` and `Z ≅ Z'` be isomorphisms compatible with morphisms `Y ⟶ Z` and `Y' ⟶ Z'`. If `Y
⟶ Z` is H-projective, then so is `Y' ⟶ Z'`. -/
theorem IsProjectiveMorphism.of_iso {Y Z Y' Z' : Scheme.{u}} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (e : Y ≅ Y') (b : Z ≅ Z') (w : e.hom ≫ g' = g ≫ b.hom) (hg : IsProjectiveMorphism g) :
    IsProjectiveMorphism g' := by
  obtain ⟨n, i, hi, hig⟩ := hg
  have := hi
  refine ⟨n, e.inv ≫ i ≫ (projectiveSpaceOverCongr n b).hom, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, projectiveSpaceOverCongr_hom_over, ← Category.assoc i,
    hig, ← w, Iso.inv_hom_id_assoc]

/-- A morphism to `S` that is H-projective over the members of an open covering of `S` is locally
projective ([Stacks, Tag 01WB]). -/
@[stacks 01WB "the implication from a local H-projective cover"]
theorem isLocallyProjective_of_isLocallyProjectiveMorphism (hf : IsLocallyProjectiveMorphism f) :
    IsLocallyProjective f := by
  obtain ⟨𝒰, h⟩ := hf
  refine ⟨𝒰.I₀, fun i ↦ (𝒰.f i).opensRange, 𝒰.iSup_opensRange, fun i ↦ ?_⟩
  have e := (morphismRestrictOpensRange f (𝒰.f i)).symm
  exact ((h i).of_iso (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e)
    (Arrow.w e.hom)).isProjective

end AlgebraicGeometry
