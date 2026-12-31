/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexOnTheSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily

/-!
# The Čech complex of a presheaf on the slice at the target

The Čech complex of a family `{U_i ⟶ X}` uses only the values of the presheaf on the fibre products
`U_{i_0} ×_X ⋯ ×_X U_{i_p}`, which are objects over `X`. So it is defined for presheaves on `C/X`,
and the Čech complex of a presheaf on `C` is that of its restriction to `C/X`.

## Main definitions

* `DCAG.CechSite.sliceCechCosimplicialObject`, `DCAG.CechSite.sliceCechComplex` and
  `DCAG.CechSite.sliceCechCohomology`: the Čech cosimplicial object, the Čech complex and the Čech
  cohomology of a presheaf on `C/X`.
* `DCAG.CechSite.cechComplexIsoSlice`: the isomorphism of Čech complexes given by an isomorphism of
  the restriction of a presheaf on `C` with a presheaf on `C/X`.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe w v v' u u'

namespace DCAG.CechSite

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]
  {A : Type u'} [Category.{v'} A] [HasProducts.{w} A]

section Preadditive

variable [Preadditive A]

/-- The Čech cosimplicial object of a family, as a functor of the presheaf on the slice. -/
abbrev sliceCechCosimplicialObjectFunctor : ((Over X)ᵒᵖ ⥤ A) ⥤ CosimplicialObject A :=
  FormalCoproduct.cosimplicialObjectFunctor (cechSimplicialObject E)

/-- The Čech complex of a family, as a functor of the presheaf on the slice. -/
abbrev sliceCechComplexFunctor : ((Over X)ᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  FormalCoproduct.cochainComplexFunctor (cechSimplicialObject E)

/-- The Čech cosimplicial object of a presheaf on the slice. -/
abbrev sliceCechCosimplicialObject (G : (Over X)ᵒᵖ ⥤ A) : CosimplicialObject A :=
  (sliceCechCosimplicialObjectFunctor E).obj G

/-- The Čech complex of a presheaf on the slice. -/
abbrev sliceCechComplex (G : (Over X)ᵒᵖ ⥤ A) : CochainComplex A ℕ :=
  (sliceCechComplexFunctor E).obj G

/-- An isomorphism of the Čech cosimplicial object with `D` gives an isomorphism of the Čech complex
with the complex of `D`. -/
def sliceCechComplexIsoOfCosimplicialIso {G : (Over X)ᵒᵖ ⥤ A} {D : CosimplicialObject A}
    (η : sliceCechCosimplicialObject E G ≅ D) :
    sliceCechComplex E G ≅ (alternatingCofaceMapComplex A).obj D :=
  (alternatingCofaceMapComplex A).mapIso η

/-- An isomorphism of the restriction of `F` to the slice with `G` gives an isomorphism of the Čech
complexes. -/
def cechComplexIsoSlice {F : Cᵒᵖ ⥤ A} {G : (Over X)ᵒᵖ ⥤ A} (e : (Over.forget X).op ⋙ F ≅ G) :
    cechComplex E F ≅ sliceCechComplex E G :=
  (sliceCechComplexFunctor E).mapIso e

end Preadditive

section Abelian

variable [Abelian A]

/-- The Čech cohomology of a presheaf on the slice. -/
abbrev sliceCechCohomology (G : (Over X)ᵒᵖ ⥤ A) (n : ℕ) : A :=
  (sliceCechComplex E G).homology n

/-- If the restriction of `F` to the slice is isomorphic to `G` and the Čech cohomology of `G`
vanishes in degree `n`, then so does that of `F`. -/
theorem isZero_cechCohomology_of_isZero_slice {F : Cᵒᵖ ⥤ A} {G : (Over X)ᵒᵖ ⥤ A}
    (e : (Over.forget X).op ⋙ F ≅ G) (n : ℕ) (h : IsZero (sliceCechCohomology E G n)) :
    IsZero (cechCohomology E F n) :=
  h.of_iso ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n).mapIso
    (cechComplexIsoSlice E e))

end Abelian

end DCAG.CechSite
