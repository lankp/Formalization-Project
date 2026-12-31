/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.Morphism.ChartPullback
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback

/-!
# Local morphisms of modules that agree on nested pairs of a cover

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMapTwist.localApp_eq_of_refine`: morphisms of modules on the
  members of a cover have equal components on every open contained in two of them, if they do so for
  pairs in a relation `R` and the overlaps are covered by members below both.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ModuleHomGlue

namespace DCAG.AlgebraicGeometry.RelativeProjMapTwist

universe u

variable {Y : Scheme.{u}}

/-- Let `g i : Z i ⟶ Y` be open immersions with morphisms `Θ i` between the restrictions of `M` and
`N`, and `R` a relation on the indices such that the intersection of the images of `Z i` and `Z j`
is covered by images of `Z k` with `R i k` and `R j k`.  If `Θ i` and `Θ j` have equal components
whenever `R i j`, then all `Θ i` and `Θ j` have equal components on the opens that lie in both
images. -/
theorem localApp_eq_of_refine {ι : Type u} {Z : ι → Scheme.{u}}
    (g : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (g i)] {M N : Y.Modules}
    (Θ : ∀ i, M.restrict (g i) ⟶ N.restrict (g i))
    {κ : ι → ι → Type u} (rf : ∀ i j, κ i j → ι) (R : ι → ι → Prop)
    (hrf₁ : ∀ (i j : ι) (k : κ i j), R i (rf i j k))
    (hrf₂ : ∀ (i j : ι) (k : κ i j), R j (rf i j k))
    (hcov : ∀ i j : ι, g i ''ᵁ (⊤ : (Z i).Opens) ⊓ g j ''ᵁ (⊤ : (Z j).Opens) ≤
      ⨆ k : κ i j, g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (hnest : ∀ (i j : ι), R i j →
      ∀ (V : Y.Opens) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens)
        (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V),
        localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂)
    (i j : ι) (W₁ : (Z i).Opens) (W₂ : (Z j).Opens) (V : Y.Opens)
    (h₁ : g i ''ᵁ W₁ = V) (h₂ : g j ''ᵁ W₂ = V) :
    localApp (g i) (Θ i) h₁ = localApp (g j) (Θ j) h₂ := by
  have hVi : V ≤ g i ''ᵁ (⊤ : (Z i).Opens) := h₁ ▸ Scheme.Hom.image_mono (g i) le_top
  have hVj : V ≤ g j ''ᵁ (⊤ : (Z j).Opens) := h₂ ▸ Scheme.Hom.image_mono (g j) le_top
  have hc : V ≤ ⨆ k : κ i j, V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl ((le_inf hVi hVj).trans (hcov i j))
  refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf N.isSheaf
    (fun k : κ i j ↦ V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens))
    (fun _ ↦ inf_le_left) hc fun k ↦ ?_
  have hk : V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ V := inf_le_left
  have pi := image_preimage_eq_self (g i) (hk.trans hVi)
  have pj := image_preimage_eq_self (g j) (hk.trans hVj)
  have pr := image_preimage_eq_self (g (rf i j k)) (inf_le_right :
    V ⊓ g (rf i j k) ''ᵁ (⊤ : (Z (rf i j k)).Opens) ≤ _)
  refine Eq.trans (localApp_map (g i) (Θ i) h₁ pi hk s).symm (Eq.trans ?_
    (localApp_map (g j) (Θ j) h₂ pj hk s))
  refine Eq.trans (congrArg (fun φ ↦ φ (M.presheaf.map (homOfLE hk).op s))
    (hnest i (rf i j k) (hrf₁ i j k) _ _ _ pi pr)) ?_
  exact congrArg (fun φ ↦ φ (M.presheaf.map (homOfLE hk).op s))
    (hnest j (rf i j k) (hrf₂ i j k) _ _ _ pj pr).symm

end DCAG.AlgebraicGeometry.RelativeProjMapTwist
