/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree

/-!
# Direct summands of flat sheaves of modules

## Main results

* `DCAG.SheafOfModules.FlatRetract.isFlat_of_retract`: a direct summand of a flat sheaf of modules
  is flat.
* `DCAG.SheafOfModules.FlatRetract.isFlat_of_iso`: a sheaf of modules isomorphic to a flat one is
  flat.

## References

* [The Stacks Project, Tag 03EY](https://stacks.math.columbia.edu/tag/03EY)
* [The Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules.FlatRetract

-- The sections universe `w` is independent of the two site universes, so Mathlib's
-- size-restricted instances do not supply the sheaf-condition composition through which
-- `DCAG.SheafOfModules.Tensor.ringSheaf` and `IsFlat` are stated.
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

/-- A retract of a flat sheaf of modules is flat. If `i : M ⟶ N` and `r : N ⟶ M` satisfy `i ≫ r = 𝟙
M` and `N` is flat, then `M` is flat. -/
theorem isFlat_of_retract
    {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) N) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M := by
  refine DCAG.SheafOfModules.FlatTwoOutOfThree.isFlat_of_mono_sheafTensor_map R M ?_
  intro A B ι hι
  have hsplit : ∀ P : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R),
      Mono (((DCAG.SheafOfModules.Tensor.sheafTensor R).map i).app P) := by
    intro P
    refine (IsSplitMono.mk' ⟨((DCAG.SheafOfModules.Tensor.sheafTensor R).map r).app P, ?_⟩).mono
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hir,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  have hNflat : PreservesFiniteLimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj N) :=
    ((exactFunctor_iff _).1 (DCAG.SheafOfModules.exact_sheafTensorObj_of_isFlat R hN)).1
  have hv : Mono (((DCAG.SheafOfModules.Tensor.sheafTensor R).obj N).map ι) := inferInstance
  refine DCAG.SheafOfModules.FlatTensorShortExact.mono_of_fac
    (((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).map ι)
    (((DCAG.SheafOfModules.Tensor.sheafTensor R).map i).app B)
    (((DCAG.SheafOfModules.Tensor.sheafTensor R).map i).app A ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj N).map ι) ?_
    (DCAG.SheafOfModules.FlatTensorShortExact.mono_comp' _ _ (hsplit A) hv)
  exact ((DCAG.SheafOfModules.Tensor.sheafTensor R).map i).naturality ι

/-- Flatness transports along an isomorphism of sheaves of modules: if `M ≅ N` and `M` is flat, then
`N` is flat. -/
theorem isFlat_of_iso
    {M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)} (e : M ≅ N)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) N :=
  isFlat_of_retract R e.inv e.hom e.inv_hom_id hM

end DCAG.SheafOfModules.FlatRetract

end
