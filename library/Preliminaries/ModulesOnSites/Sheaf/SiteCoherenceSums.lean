/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to what the
library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.CoherentExtensionOnSite

/-!
# Direct sums of coherent sheaves of modules on a site

## Main results

* `DCAG.SheafOfModules.isCoherentOnSite_biprod`: the direct sum of two coherent sheaves of modules
  is coherent.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A direct summand of a coherent sheaf of modules is coherent. -/
theorem isCoherentOnSite_of_comp_eq_id {P Q : SheafOfModules.{m} R} (i : P ⟶ Q) (q : Q ⟶ P)
    (h : i ≫ q = 𝟙 P) (hQ : SheafOfModules.IsCoherentOnSite Q) :
    SheafOfModules.IsCoherentOnSite P := by
  have : Mono i := mono_of_mono_fac h
  have hi : i ≫ (𝟙 Q - q ≫ i) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h, Category.id_comp, sub_self]
  let hlim : IsLimit (KernelFork.ofι i hi) := KernelFork.IsLimit.ofι' i hi fun k hk ↦ ⟨k ≫ q, by
    rw [Category.assoc]
    exact (sub_eq_zero.1 (by simpa only [Preadditive.comp_sub, Category.comp_id] using hk)).symm⟩
  exact isCoherentOnSite_of_iso ((kernelIsKernel _).conePointUniqueUpToIso hlim)
    (isCoherentOnSite_kernel hQ hQ _)

/-- The direct sum of two coherent sheaves of modules on a site is coherent. -/
theorem isCoherentOnSite_biprod {M N : SheafOfModules.{w} R} [HasBinaryBiproduct M N]
    (hM : SheafOfModules.IsCoherentOnSite M) (hN : SheafOfModules.IsCoherentOnSite N) :
    SheafOfModules.IsCoherentOnSite (M ⊞ N) :=
  isCoherentOnSite_middle biprod.inl_snd (biprod.isKernelSndKernelFork M N)
    (isLocallySurjective_of_isColimit biprod.inl_snd (biprod.isCokernelInlCokernelFork M N)) hM hN

/-- A sheaf of modules that is the direct sum of two coherent ones is coherent. -/
@[ega "0 5.3.2" "special case"]
theorem isCoherentOnSite_of_split {M N P : SheafOfModules.{w} R} (fst : P ⟶ M) (snd : P ⟶ N)
    (inl : M ⟶ P) (inr : N ⟶ P)
    (htot : ∀ (X : Cᵒᵖ) (x : P.val.obj X),
      inl.val.app X (fst.val.app X x) + inr.val.app X (snd.val.app X x) = x)
    (hM : SheafOfModules.IsCoherentOnSite M) (hN : SheafOfModules.IsCoherentOnSite N) :
    SheafOfModules.IsCoherentOnSite P := by
  have : HasBinaryBiproducts (SheafOfModules.{w} R) := HasBinaryBiproducts.of_hasBinaryProducts
  refine isCoherentOnSite_of_comp_eq_id (biprod.lift fst snd) (biprod.desc inl inr) ?_
    (isCoherentOnSite_biprod hM hN)
  rw [biprod.lift_desc]
  ext X x
  exact htot X x

/-- The product of two coherent sheaves of modules on a site is coherent. -/
theorem isCoherentOnSite_prod {M N : SheafOfModules.{w} R} [HasBinaryBiproduct M N]
    [HasBinaryProduct M N]
    (hM : SheafOfModules.IsCoherentOnSite M) (hN : SheafOfModules.IsCoherentOnSite N) :
    SheafOfModules.IsCoherentOnSite (M ⨯ N) :=
  isCoherentOnSite_of_iso (biprod.isoProd M N) (isCoherentOnSite_biprod hM hN)

end DCAG.SheafOfModules

end
