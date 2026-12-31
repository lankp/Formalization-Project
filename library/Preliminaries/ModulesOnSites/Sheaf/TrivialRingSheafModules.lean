/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TrivialRingSheafModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Modules over a sheaf of rings that is zero on an open

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

universe u v w

namespace DCAG.SheafOfModules

section Site

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {T : Sheaf J RingCat.{w}}

/-- If `T(V) = 0`, then `M(V) = 0` for every sheaf `M` of `T`-modules. -/
theorem subsingleton_sections (M : _root_.SheafOfModules.{w} T) {V : Cᵒᵖ}
    (h : Subsingleton (T.obj.obj V)) : Subsingleton (M.val.obj V) := by
  have h1 : (1 : T.obj.obj V) = 0 := h.elim _ _
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  conv_lhs => rw [← one_smul (T.obj.obj V) x]
  rw [h1, zero_smul]

/-- A sheaf of modules without nonzero sections is zero. -/
theorem isZero_of_forall_subsingleton_sections (M : _root_.SheafOfModules.{w} T)
    (h : ∀ V : Cᵒᵖ, Subsingleton (M.val.obj V)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext V x
  exact (h V).elim _ _

/-- If `T(U) = 0` and `V ⟶ U`, then `T(V) = 0`. -/
theorem subsingleton_of_subsingleton_of_le {U V : C} (f : V ⟶ U)
    (h : Subsingleton (T.obj.obj (op U))) : Subsingleton (T.obj.obj (op V)) := by
  have h1 : (1 : T.obj.obj (op V)) = 0 := by
    simpa using congrArg (T.obj.map f.op).hom (h.elim (1 : T.obj.obj (op U)) 0)
  exact subsingleton_of_forall_eq 0 fun x ↦ by rw [← mul_one x, h1, mul_zero]

end Site

section RingedSpace

variable {X : RingedSpace.{u, u}} (W : Opens X.carrier)
  {T : Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u}}

/-- The image in `X` of an open of the open subspace `W` lies in `W`. -/
theorem isOpenEmbedding_functor_obj_le_of_restrict
    (V : Opens (X.restrict W.isOpenEmbedding).carrier) :
    W.isOpenEmbedding.functor.obj V ≤ W := by
  refine SetLike.coe_subset_coe.mp ?_
  rintro x ⟨y, -, rfl⟩
  exact y.2

/-- Let `T` be a sheaf of rings on a ringed space with a homomorphism from the structure sheaf, and
`W` an open with `T(W) = 0`. Then the restriction to `W` of every sheaf of `T`-modules is zero. -/
theorem isZero_restrictModules_restrictScalars
    (p : DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf ⟶ T) (M : _root_.SheafOfModules.{u} T)
    (hW : Subsingleton (T.obj.obj (op W))) :
    IsZero ((AlgebraicGeometry.RingedSpace.restrictModules X W).obj
      ((_root_.SheafOfModules.restrictScalars p).obj M)) :=
  isZero_of_forall_subsingleton_sections _ fun V ↦
    subsingleton_sections M
      (subsingleton_of_subsingleton_of_le
        (homOfLE (isOpenEmbedding_functor_obj_le_of_restrict W V.unop)) hW)

end RingedSpace

end DCAG.SheafOfModules
