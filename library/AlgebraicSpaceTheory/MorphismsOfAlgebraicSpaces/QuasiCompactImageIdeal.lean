/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImageIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspaceAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactKernelQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing
public import Preliminaries.Tags.StacksAttribute

/-!
# The ideal of the scheme-theoretic image

Let `f : X ⟶ Y` be a quasi-compact morphism of algebraic spaces. The ideal sheaf of its
scheme-theoretic image is the kernel of `𝒪_Y ⟶ f_* 𝒪_X`.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- If `f : X ⟶ Y` factors through a closed subspace of `Y`, then the ideal sheaf of this subspace
is contained in the kernel of `𝒪_Y ⟶ f_* 𝒪_X`. -/
theorem definingIdealSheaf_le_kernelIdealSheaf_of_comp_eq (f : X ⟶ Y)
    (Z : ClosedSubspaces B S hS Y.1)
    (g : X ⟶ (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS))
    (hg : g ≫ ObjectProperty.homMk Z.1.ι = f) :
    definingIdealSheaf B S hS Y Z ≤ kernelIdealSheaf B S hS f := by
  intro U s hs
  refine (mem_ker_structureSharp_iff B S hS f U.unop s).2 fun j ↦ ?_
  exact definingIdealAt_le_ker_of_comp_eq B S hS Y X Z f g hg U.unop
    (chartBaseChangeMap B S hS f U.unop j) j.right.unop.1.hom
    (chartDiagramOfIndex B S hS f U.unop j).comm.symm hs

/-- The ideal sheaf of the scheme-theoretic image of `f : X ⟶ Y` is contained in the kernel of `𝒪_Y
⟶ f_* 𝒪_X`. -/
theorem definingIdealSheaf_schemeTheoreticImage_le_kernelIdealSheaf (f : X ⟶ Y) :
    definingIdealSheaf B S hS Y (schemeTheoreticImage B S hS f.hom Y.2) ≤
      kernelIdealSheaf B S hS f :=
  definingIdealSheaf_le_kernelIdealSheaf_of_comp_eq B S hS f _
    (ObjectProperty.homMk (toSchemeTheoreticImage B S hS f.hom))
    (ObjectProperty.hom_ext _ (toSchemeTheoreticImage_ι B S hS f.hom))

/-- For `f : X ⟶ Y` quasi-compact, the kernel of `𝒪_Y ⟶ f_* 𝒪_X` is contained in the ideal sheaf of
the scheme-theoretic image of `f`. -/
theorem kernelIdealSheaf_le_definingIdealSheaf_schemeTheoreticImage (f : X ⟶ Y)
    (hf : IsQuasiCompact B S hS f.hom) :
    kernelIdealSheaf B S hS f ≤
      definingIdealSheaf B S hS Y (schemeTheoreticImage B S hS f.hom Y.2) := by
  obtain ⟨Z, hZ⟩ := exists_definingIdealSheaf_eq_kernelIdealSheaf B S hS f hf
  obtain ⟨g, hg⟩ :=
    (exists_comp_eq_iff_forall_isAffine_definingIdealAt_le B S hS Y X Z f).2
      (by
        intro U _ a k y hy
        rw [← definingIdealSheaf_obj, hZ]
        exact kernelIdealSheaf_le_ker_of_lift B S hS f U k y hy)
  have hgι : g.hom ≫ Z.1.ι = f.hom := congrArg InducedCategory.Hom.hom hg
  have hrange : Subfunctor.range f.hom ≤ Z.1 := by
    simpa only [hgι, Subfunctor.range_ι] using Subfunctor.range_comp_le g.hom Z.1.ι
  rw [← hZ]
  exact definingIdealSheaf_antitone B S hS Y _ Z
    (schemeTheoreticImageSubfunctor_le B S hS f.hom Z.2 hrange)

/-- For `f : X ⟶ Y` quasi-compact, the ideal sheaf of the scheme-theoretic image of `f` is the
kernel of `𝒪_Y ⟶ f_* 𝒪_X`. -/
@[stacks 082Z "part (2): the image is the closed subspace cut out by that ideal"]
theorem definingIdealSheaf_schemeTheoreticImage_eq_kernelIdealSheaf (f : X ⟶ Y)
    (hf : IsQuasiCompact B S hS f.hom) :
    definingIdealSheaf B S hS Y (schemeTheoreticImage B S hS f.hom Y.2) =
      kernelIdealSheaf B S hS f :=
  le_antisymm (definingIdealSheaf_schemeTheoreticImage_le_kernelIdealSheaf B S hS f)
    (kernelIdealSheaf_le_definingIdealSheaf_schemeTheoreticImage B S hS f hf)

end AlgebraicGeometry.Space

end
