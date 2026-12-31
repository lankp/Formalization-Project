/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedClauseThree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.TensorRestrictScalars
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalStalk
import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice

/-!
# Decomposed objects are locally invertible modules in one degree

Let $(X, \mathcal O_X)$ be a ringed space whose stalks are local rings.  If $M \cong \bigoplus_n
H^n[-n]$ with invertible modules $H^n$ over the factors of a locally finite decomposition $\mathcal
O_X = \prod_n \mathcal O_n$, then locally on $X$ the object $M$ is an invertible module in one
degree: condition (2) of Stacks 0FPG implies condition (3).

## Main results

* `DCAG.Cohomology.InvertibleDerived.isInvertibleModule_restrictModules_toOXMod`: where only
  $\mathcal O_{n_0}$ is not zero, an invertible $\mathcal O_{n_0}$-module is an invertible
  $\mathcal O_X$-module.
* `DCAG.Cohomology.InvertibleDerived.hasLocalInvertibleDegree_of_hasInvertibleModuleDecomposition`:
  (2) implies (3).

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.RingSheafProductFactor StrictlyPerfect
open DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable {X : RingedSpace.{u, u}}

/-- The image in $X$ of an open subset of the open subspace $V$ is contained in $V$. -/
theorem isOpenMap_functor_obj_le (V : Opens X.carrier)
    (W : Opens (X.restrict V.isOpenEmbedding).carrier) :
    V.isOpenEmbedding.isOpenMap.functor.obj W ≤ V := by
  rintro x ⟨y, -, rfl⟩
  exact y.2

/-- If all factors but $\mathcal O_{n_0}$ are zero over $V$, then
$\mathcal O_X|_V \to \mathcal O_{n_0}|_V$ is an isomorphism of $\mathcal O_X|_V$-modules. -/
theorem isIso_restrictModules_map_factorProjection (D : ProductDecomposition X) {n₀ : ℤ}
    {V : Opens X.carrier}
    (hsub : ∀ n, n ≠ n₀ → Subsingleton ((D.factor n).obj.obj (op V))) :
    IsIso ((X.restrictModules V).map (factorProjection D.productPresentation n₀)) := by
  refine DCAG.SheafOfModules.isIso_of_bijective_app _ fun W ↦ ?_
  exact D.bijective_compHom_of_subsingleton hsub (isOpenMap_functor_obj_le V W.unop)

/-- If all factors but $\mathcal O_{n_0}$ are zero over $V$ and $H$ is an invertible
$\mathcal O_{n_0}$-module, then $H|_V$ is an invertible $\mathcal O_X|_V$-module. -/
theorem isInvertibleModule_restrictModules_toOXMod (D : ProductDecomposition X) {n₀ : ℤ}
    {V : Opens X.carrier}
    (hsub : ∀ n, n ≠ n₀ → Subsingleton ((D.factor n).obj.obj (op V)))
    (H : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n₀)))
    (hH : DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n₀) H) :
    IsInvertibleModule (X.restrict V.isOpenEmbedding)
      ((X.restrictModules V).obj ((D.toOXMod n₀).obj H)) := by
  obtain ⟨H', ⟨e⟩⟩ := exists_tensorObj_iso_factorModule_of_isInvertibleModule
    D.productPresentation n₀ H hH
  have := isIso_restrictModules_map_factorProjection D (n₀ := n₀) hsub
  refine (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit _).mpr
    ⟨(X.restrictModules V).obj ((D.toOXMod n₀).obj H'), ⟨?_⟩⟩
  refine (DCAG.SheafOfModules.TensorPower.restrictTensorSheafIso X V _ _).symm ≪≫ ?_
  refine (X.restrictModules V).mapIso e ≪≫ ?_
  exact (asIso ((X.restrictModules V).map
    (factorProjection D.productPresentation n₀))).symm

/-- If the stalks of $\mathcal O_X$ are local rings, then condition (2) of Stacks 0FPG implies
condition (3). -/
theorem hasLocalInvertibleDegree_of_hasInvertibleModuleDecomposition
    [inst : HasDerivedCategory.{d} (Mod X.sheaf)] (M : DerivedModules X.sheaf)
    (hM : HasInvertibleModuleDecomposition X M)
    (hloc : ∀ x : X.carrier, IsLocalRing (X.presheaf.stalk x)) :
    HasLocalInvertibleDegree M := by
  obtain ⟨D, H, hinv, ⟨eM⟩⟩ := hM
  choose V n₀ hxV hsub using fun x : X.carrier ↦ D.exists_nhd_unique_factor x (hloc x)
  refine ⟨CochainComplex.zeroDifferentialComplex fun n ↦ (D.toOXMod n).obj (H n),
    ⟨X.carrier, V, le_antisymm le_top fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩, fun x ↦ ?_⟩, ?_⟩
  · refine ⟨n₀ x, (X.restrictModules (V x)).obj ((D.toOXMod (n₀ x)).obj (H (n₀ x))),
      isInvertibleModule_restrictModules_toOXMod D (hsub x) (H (n₀ x)) (hinv (n₀ x)), ?_⟩
    obtain ⟨e⟩ := nonempty_iso_single_restrict_of_subsingleton D H (hsub x)
    exact ⟨e.inv, quasiIso_of_isIso e.inv⟩
  · let _i1 : HasCoproducts.{u} (DerivedModules X.sheaf) :=
      DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
    let _i2 : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ))
        (DerivedCategory.Q (C := Mod X.sheaf)) :=
      DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts _ _
    let _i3 : PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := Mod X.sheaf)) :=
      preservesColimitsOfShape_discrete_shrink.{u} _ _
    exact ⟨(CochainComplex.derivedCoproductIso
      (fun n : ℤ ↦ (D.toOXMod n).obj (H n))).symm ≪≫ eM.symm⟩


/-- If the stalk of $\mathcal O_X$ at $x$ is a local ring, then $\mathcal O_X(W) \neq 0$ for every
open neighbourhood $W$ of $x$. -/
theorem not_subsingleton_sections_of_isLocalRing_stalk (x : X.carrier)
    (hx : IsLocalRing (X.presheaf.stalk x)) {W : Opens X.carrier} (hxW : x ∈ W) :
    ¬ Subsingleton (X.presheaf.obj (op W)) := by
  intro h
  let := hx
  have h10 : (1 : X.presheaf.obj (op W)) = 0 := h.elim _ _
  have hg : X.presheaf.germ W x hxW (1 : X.presheaf.obj (op W))
      = X.presheaf.germ W x hxW (0 : X.presheaf.obj (op W)) := by rw [h10]
  rw [map_one, map_zero] at hg
  exact one_ne_zero hg

end DCAG.Cohomology.InvertibleDerived

end
