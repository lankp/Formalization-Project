/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/ComplexOverTheTerminalSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongASliceFunctor

/-!
# The Čech complex of a family, read in the slice at its target

A family `{U_i ⟶ Y}` of morphisms of `D` is the same as a family of morphisms of `D/Y` whose target
is the terminal object of `D/Y`. For a presheaf on `D/Y` the two families have the same Čech
complex.

## Main definitions

* `DCAG.CechSite.toTerminalSliceFamily`: the family of `D/Y` given by `{U_i ⟶ Y}`.
* `DCAG.CechSite.sliceCechComplexIsoCechComplexToTerminalSliceFamily`: the isomorphism of the Čech
  complexes.

## References

* [Stacks Project, Tag 03AM](https://stacks.math.columbia.edu/tag/03AM)
-/

@[expose] public section

universe w v v' u u'

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {D : Type u} [Category.{v} D] {Y : D} (G : PreZeroHypercover.{w} Y)

/-- The family of morphisms of `D/Y` with target the terminal object given by a family of morphisms
of `D` with target `Y`. -/
@[implicit_reducible]
def toTerminalSliceFamily : PreZeroHypercover.{w} (Over.mk (𝟙 Y)) where
  I₀ := G.I₀
  X i := Over.mk (G.f i)
  f i := Over.homMk (G.f i) (Category.comp_id _)

variable [hG : ∀ (n : ℕ) (i : Fin (n + 1) → G.I₀), HasProduct fun a ↦ Over.mk (G.f (i a))]
  [hGs : ∀ (n : ℕ) (i : Fin (n + 1) → (toTerminalSliceFamily G).I₀),
    HasProduct fun a ↦ Over.mk ((toTerminalSliceFamily G).f (i a))]

/-- For a presheaf on `D/Y`, a family of morphisms with target `Y` has the same Čech complex as the
family of `D/Y` that it gives. -/
noncomputable def sliceCechComplexIsoCechComplexToTerminalSliceFamily {A : Type u'}
    [Category.{v'} A] [Preadditive A] [HasProducts.{w} A] (P : (Over Y)ᵒᵖ ⥤ A) :
    sliceCechComplex G P ≅ cechComplex (toTerminalSliceFamily G) P :=
  have : (Over.forget (Over.mk (𝟙 Y))).IsEquivalence :=
    (Over.equivalenceOfIsTerminal Over.mkIdTerminal).isEquivalence_functor
  sliceCechComplexIsoAlong (toTerminalSliceFamily G) G (Over.forget (Over.mk (𝟙 Y))) id
    (fun _ ↦ 𝟙 _) P Function.bijective_id fun _ i ↦ isIso_cechProductMapAlong _ _ _ _ _ i

/-- If the Čech cohomology of `P` for the family of `D/Y` vanishes in degree `p`, then so does that
for the family with target `Y`. -/
theorem isZero_sliceCechCohomology_of_isZero_cechCohomology_toTerminalSliceFamily {A : Type u'}
    [Category.{v'} A] [Abelian A] [HasProducts.{w} A] (P : (Over Y)ᵒᵖ ⥤ A) (p : ℕ)
    (h : IsZero (cechCohomology (toTerminalSliceFamily G) P p)) :
    IsZero (sliceCechCohomology G P p) :=
  h.of_iso ((HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) p).mapIso
    (sliceCechComplexIsoCechComplexToTerminalSliceFamily G P))

end DCAG.CechSite
