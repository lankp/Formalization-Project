/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/InjectivePresheafVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
import Preliminaries.Tags.StacksAttribute

/-!
# The Čech cohomology of an injective presheaf

The Čech cohomology of an injective presheaf of abelian groups vanishes in positive degrees.

## Main results

* `DCAG.CechSite.isZero_cechCohomology_of_injective`

## References

* [Stacks Project, Tag 03OR](https://stacks.math.columbia.edu/tag/03OR)
-/

@[expose] public section

universe w v u a

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {X : C} (E : PreZeroHypercover.{w} X)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun a ↦ Over.mk (E.f (i a)))]

/-- The Čech cohomology of an injective presheaf of abelian groups vanishes in positive degrees. -/
@[stacks 03OR]
theorem isZero_cechCohomology_of_injective (I : Cᵒᵖ ⥤ AddCommGrpCat.{max v w a}) [Injective I]
    (p : ℕ) (hp : 0 < p) : IsZero (cechCohomology E I p) := by
  have : (preadditiveYoneda.obj I).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 inferInstance
  have : (preadditiveYoneda.obj I).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have hHom : ((homComplexFunctor.{v, u, max w a}
      (integralCechComplex.{w, v, u, max w a} E)).obj I).ExactAt p :=
    ShortComplex.Exact.map ((HomologicalComplex.exactAt_iff_isZero_homology _ p).2
      (integralCechComplex_homology_isZero.{w, v, u, max w a} E p hp)).op
        (preadditiveYoneda.obj I)
  have hMap := (hHom.of_iso ((homIntegralCechComplexIso.{w, v, u, max w a} E).app I)).of_iso
    (sliceCechComplexCompCoefficientsIso E AddCommGrpCat.uliftFunctor.{u}
      ((Over.forget X).op ⋙ I)).symm
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    ((((cechComplex E I).sc p).exact_map_iff_of_faithful
      AddCommGrpCat.uliftFunctor.{u}).1 hMap)

end DCAG.CechSite
