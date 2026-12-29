/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Ext/SpectralSequenceIntoFunctoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.CanonicalTruncation
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Canonical
public import Preliminaries.Injectives.FilteredComplex.KInjectiveResolution
public import Preliminaries.CohomologyOnSites.Cech.RightDerivedSheafToPresheaf
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# Functoriality of the Ext spectral sequence into a filtered complex

Let `A` be a Grothendieck abelian category, let `M` be an object of `D(A)` and let `K^•` be a
filtered complex of `A`.  The spectral sequence of Tag 0G1X is the spectral sequence of the
filtered Hom complex `Hom^•(M^•, J^•)`, `F^pHom^•(M^•, J^•) = Hom^•(M^•, F^pJ^•)`, formed out of a
chosen filtered K-injective resolution `j : K^• ⟶ J^•`.  This file makes that construction
functorial: a morphism of the chosen resolutions induces a morphism of filtered Hom complexes, so
a morphism of spectral sequences, respecting identities and composition; and when the morphism of
resolutions is a quasi-isomorphism on every filtration step, the induced morphism of spectral
sequences is an isomorphism, hence an isomorphism of every page, every differential and every
page-turning isomorphism.

The input is a morphism of the *resolutions*, not of the filtered complexes themselves: the
resolution supplied by Tag 0BKI is chosen, not functorial, so a morphism `K^• ⟶ L^•` of filtered
complexes does not induce one of the chosen resolutions.  Such a comparison is constructed, and
the independence assertion of Tag 0G1Y deduced from it, in
`StacksFrontier.Homology.Injectives.Ext.SpectralSequenceIntoIndependence`.

## Implementation notes

The chosen resolution enters only through the filtered complex `J^•`, so the comparison datum is
a morphism of filtered complexes `(extIntoSetup M K).J ⟶ (extIntoSetup M L).J` and nothing more;
in particular it is not required to be compatible with the resolution maps `j`.  What makes the
induced morphism an isomorphism is that it is a quasi-isomorphism on the filtration steps: the
graded pieces of the filtered Hom complex are then compared by
`FilteredComplexSpectralSequence.quasiIso_gr_map`, and the first page by
`FilteredComplexSpectralSequence.isIso_pageHom_one_f`.

The filtered Hom complex of Tag 0G1X is recorded only up to isomorphism over the Hom complexes
named in the setup, by `DCAG.Injectives.FilteredHomComplexRealization`; the comparison with
`DCAG.Injectives.homFiltered` is assembled from those isomorphisms rather than from a
definitional unfolding, so nothing here depends on how the realization is built.

Postcomposition with a quasi-isomorphism between K-injective complexes is a quasi-isomorphism
because it is, on cohomology classes, composition with an isomorphism of the homotopy category:
a quasi-isomorphism between K-injective complexes is a homotopy equivalence.

## References

* [Stacks Project, Tag 0G1Y](https://stacks.math.columbia.edu/tag/0G1Y)
* [Stacks Project, Tag 0G1X](https://stacks.math.columbia.edu/tag/0G1X)
* [Stacks Project, Tag 0BKI](https://stacks.math.columbia.edu/tag/0BKI)
-/

@[expose] public noncomputable section

universe w' w v u

open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex

namespace DCAG.Injectives

section HomComplexPostcomp

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **Postcomposition on the cohomology of a Hom complex is postcomposition in the homotopy
category.** The map induced on the degree-`n` cohomology of `Hom^•(P, -)` by `g : X ⟶ Y` is
invertible as soon as postcomposition with `g⟦n⟧` on morphisms out of `P` in the homotopy
category is bijective. -/
theorem isIso_homologyMap_homComplexPostcomp (P : CochainComplex A ℤ)
    {X Y : CochainComplex A ℤ} (g : X ⟶ Y) (n : ℤ)
    (h : Function.Bijective
      (fun a : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (X⟦n⟧) =>
        a ≫ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧'))) :
    IsIso (HomologicalComplex.homologyMap (homComplexPostcomp P g) n) := by
  have hb : ∀ Z : CochainComplex A ℤ, Function.Bijective
      (CochainComplex.HomComplex.CohomologyClass.toHom :
        CochainComplex.HomComplex.CohomologyClass P Z n → _) := fun Z =>
    CochainComplex.HomComplex.CohomologyClass.toHom_bijective P Z n
  have hcomm : ∀ c : CochainComplex.HomComplex.CohomologyClass P X n,
      CochainComplex.HomComplex.CohomologyClass.toHom (cohomologyClassPostcomp P g n c) =
        CochainComplex.HomComplex.CohomologyClass.toHom c ≫
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (g⟦n⟧') :=
    fun c => toHom_cohomologyClassPostcomp g n c
  have hbij : Function.Bijective (cohomologyClassPostcomp P g n) := by
    constructor
    · intro c₁ c₂ he
      refine (hb X).injective (h.injective ?_)
      change CochainComplex.HomComplex.CohomologyClass.toHom c₁ ≫ _ =
        CochainComplex.HomComplex.CohomologyClass.toHom c₂ ≫ _
      rw [← hcomm, ← hcomm, he]
    · intro c'
      obtain ⟨a, ha⟩ := h.surjective (CochainComplex.HomComplex.CohomologyClass.toHom c')
      obtain ⟨c, hc⟩ := (hb X).surjective a
      refine ⟨c, (hb Y).injective ?_⟩
      rw [hcomm, hc]
      exact ha
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y hxy => ?_, fun z => ?_⟩
  · refine (CochainComplex.HomComplex.homologyAddEquiv P X n).injective (hbij.injective ?_)
    rw [homologyAddEquiv_postcomp P g n x, homologyAddEquiv_postcomp P g n y]
    exact congrArg _ hxy
  · obtain ⟨c, hc⟩ := hbij.surjective (CochainComplex.HomComplex.homologyAddEquiv P Y n z)
    refine ⟨(CochainComplex.HomComplex.homologyAddEquiv P X n).symm c,
      (CochainComplex.HomComplex.homologyAddEquiv P Y n).injective ?_⟩
    rw [← homologyAddEquiv_postcomp P g n, AddEquiv.apply_symm_apply, hc]

end HomComplexPostcomp

end DCAG.Injectives

end
