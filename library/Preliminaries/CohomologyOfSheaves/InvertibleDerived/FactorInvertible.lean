/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedFactorInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.Objects
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.TensorRestrictScalars
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic

/-!
# Invertibility over a factor of the structure sheaf

Let $\mathcal O_X = \prod_n \mathcal O_n$ be a locally finite product decomposition of the structure
sheaf of a ringed space, and $H$, $H'$ two $\mathcal O_n$-modules.  If $H \otimes_{\mathcal O_X} H'$
is locally isomorphic to $\mathcal O_n$, then $H$ is an invertible $\mathcal O_n$-module.

## Main results

* `DCAG.Cohomology.InvertibleDerived.isInvertibleModule_of_restrict_tensorObj_iso`: this statement.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- Two $\mathcal O_X$-modules with isomorphic restrictions to the open subspace $V$ have isomorphic
restrictions to the site of open subsets of $V$. -/
def overIsoOfRestrictIso (V : Opens X.carrier) {A B : Mod X.sheaf}
    (e : (X.restrictModules V).obj A ≅ (X.restrictModules V).obj B) : A.over V ≅ B.over V :=
  (RingedSpace.sheafOfModulesEquivRestrict X V).functor.preimageIso e

namespace ProductDecomposition

/-- The projection $\mathcal O_X \to \mathcal O_n$ is locally surjective on the site of open subsets
of $W$. -/
instance isLocallySurjective_projOver (D : ProductDecomposition X) (n : ℤ)
    (W : Opens X.carrier) : Sheaf.IsLocallySurjective (D.projOver n W) :=
  CategoryTheory.Presheaf.isLocallySurjective_of_surjective _ (D.projOver n W).hom fun V ↦
    DCAG.SheafOfModules.RingSheafProductFactor.surjective_projRing_app D.productPresentation n
      (op V.unop.left)

/-- Restriction of scalars from $\mathcal O_n$ to $\mathcal O_X$ is fully faithful on the site of
open subsets of $W$. -/
def fullyFaithfulRestrictScalarsProjOver (D : ProductDecomposition X) (n : ℤ)
    (W : Opens X.carrier) :
    (SheafOfModules.restrictScalars.{u} (D.projOver n W)).FullyFaithful :=
  DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective (D.projOver n W)

end ProductDecomposition

/-- If $H \otimes H'$ is invertible, then $H$ is invertible. -/
theorem isInvertibleModule_left_of_tensorObj {S : Sheaf (Opens.grothendieckTopology
      X.carrier) CommRingCat.{u}}
    (H H' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S))
    (h : letI := SheafOfModules.monoidalCategorySheafTensor S
      DCAG.SheafOfModules.Tensor.IsInvertibleModule S
        (H ⊗ H' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S))) :
    DCAG.SheafOfModules.Tensor.IsInvertibleModule S H := by
  let := SheafOfModules.monoidalCategorySheafTensor S
  have key := DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := S.obj) (hO := (DCAG.SheafOfModules.Tensor.ringSheaf S).property)
  obtain ⟨G, ⟨e⟩⟩ :=
    (key (H ⊗ H' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S))).mp h
  exact (key H).mpr
    ⟨(H' ⊗ G : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S)),
      ⟨(α_ H H' G).symm ≪≫ e⟩⟩

/-- Let $H$, $H'$ be $\mathcal O_n$-modules. If every point $x$ has an open neighbourhood $V_x$ with
$(H \otimes_{\mathcal O_X} H')|_{V_x} \cong \mathcal O_n|_{V_x}$, then $H$ is an invertible
$\mathcal O_n$-module. -/
theorem isInvertibleModule_of_restrict_tensorObj_iso (D : ProductDecomposition X) (n : ℤ)
    (H H' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    (V : X.carrier → Opens X.carrier) (hxV : ∀ x, x ∈ V x)
    (e : ∀ x, letI := SheafOfModules.monoidalCategorySheafTensor X.sheaf
      Nonempty ((X.restrictModules (V x)).obj
          ((D.toOXMod n).obj H ⊗ (D.toOXMod n).obj H' : Mod X.sheaf) ≅
        (X.restrictModules (V x)).obj ((D.toOXMod n).obj (SheafOfModules.unit _)))) :
    DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) H := by
  let := SheafOfModules.monoidalCategorySheafTensor X.sheaf
  let := SheafOfModules.monoidalCategorySheafTensor (D.factor n)
  refine isInvertibleModule_left_of_tensorObj H H' ?_
  have hcov : (Opens.grothendieckTopology X.carrier).CoversTop V :=
    (Opens.coversTop_iff _ _).mpr (IsOpenCover.mk (top_le_iff.mp fun x _ ↦
      Opens.mem_iSup.mpr ⟨x, hxV x⟩))
  refine DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit _ _ _ hcov fun x ↦ ?_
  obtain ⟨ex⟩ := e x
  let e1 : (X.restrictModules (V x)).obj ((D.toOXMod n).obj (H ⊗ H')) ≅
      (X.restrictModules (V x)).obj ((D.toOXMod n).obj (SheafOfModules.unit _)) :=
    (X.restrictModules (V x)).mapIso (D.tensorObjIsoToOXMod n H H').symm ≪≫ ex
  exact ⟨(D.fullyFaithfulRestrictScalarsProjOver n (V x)).preimageIso
    (overIsoOfRestrictIso (V x) e1)⟩

end DCAG.Cohomology.InvertibleDerived

end
