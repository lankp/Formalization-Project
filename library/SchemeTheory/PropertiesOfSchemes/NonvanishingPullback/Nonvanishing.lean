/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NonvanishingPullback/Nonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.NonvanishingPullback.Algebra
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import SchemeTheory.PropertiesOfSchemes.AmpleLocallyClosed.Basic

/-!
# The nonvanishing locus of a pulled back section

For a morphism of schemes `i : X' ⟶ X` and a global section `s` of a module `M` on `X`, the preimage
of the nonvanishing locus of `s` is that of `i^* s`.  Nothing is asked of `M` or `i`.

## Main definitions

* `DCAG.NonvanishingPullback.pullbackGlobalSection`: the section `i^* s`

## Main results

* `DCAG.NonvanishingPullback.preimage_nonvanishingLocus`

## Implementation notes

A stalk of `M` has two equal module structures, one of them from [Stacks, Tag 01CB], over which the
tensor product in [Stacks, Tag 0098] is formed.  So the instances are named where the algebraic
lemma is applied.

## References

* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.NonvanishingPullback

variable {X' X : Scheme.{u}} (i : X' ⟶ X) (M : X.Modules)

/-- The pullback `i^* s` of a global section: its image under the unit of `i^* ⊣ i_*`. -/
def pullbackGlobalSection (s : Γ(M, ⊤)) :
    Γ((modulePullback i.toLRSHom.toShHom).obj M, ⊤) :=
  DCAG.RingedSpace.pullbackUnit i.toLRSHom.toShHom M (op ⊤) s

/-- A point `x'` lies in the nonvanishing locus of `i^* s` if and only if `i x'` lies in that of
`s`. -/
theorem mem_nonvanishingLocus_pullback_iff (s : Γ(M, ⊤)) (x' : X') :
    x' ∈ DCAG.Ample.nonvanishingLocus ((modulePullback i.toLRSHom.toShHom).obj M)
        (pullbackGlobalSection i M s) ↔
      i.base x' ∈ DCAG.Ample.nonvanishingLocus M s := by
  refine (not_congr ?_).symm
  refine Iff.trans (mem_maximalSmul_iff M (i.base x') _) ?_
  refine Iff.trans ?_ (mem_maximalSmul_iff ((modulePullback i.toLRSHom.toShHom).obj M) x' _).symm
  refine Iff.trans
    (mem_maximalIdeal_smul_iff_one_tmul
      (instAlg := DCAG.PullbackTensorIso.commStalkAlgebra i.toLRSHom.toShHom x')
      (instLoc := isLocalHom_commStalkRingMap i x')
      (instMod := DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule X.toRingedSpace M.val
        (i.base x'))
      ((M.presheaf.Γgerm (i.base x')).hom s)) ?_
  refine Iff.trans
    (mem_ideal_smul_top_iff_of_linearEquiv _
      (DCAG.PullbackTensorIso.pullbackStalkEquiv i.toLRSHom.toShHom x' M) _) ?_
  exact Iff.of_eq (congrArg (fun z ↦ z ∈
    IsLocalRing.maximalIdeal (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk
      X'.toRingedSpace x') • ⊤)
    (DCAG.PullbackTensorIso.pullbackStalkEquiv_one_tmul i.toLRSHom.toShHom x' M ⊤ trivial s))

/-- The preimage of the nonvanishing locus of `s` is the nonvanishing locus of `i^* s` ([Stacks, Tag
0H78]). -/
theorem preimage_nonvanishingLocus (s : Γ(M, ⊤)) :
    i.base ⁻¹' DCAG.Ample.nonvanishingLocus M s =
      DCAG.Ample.nonvanishingLocus ((modulePullback i.toLRSHom.toShHom).obj M)
        (pullbackGlobalSection i M s) :=
  Set.ext fun x' ↦ (mem_nonvanishingLocus_pullback_iff i M s x').symm

end DCAG.NonvanishingPullback
