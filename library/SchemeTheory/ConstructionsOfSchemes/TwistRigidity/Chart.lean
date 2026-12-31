/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistRigidity/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement

/-!
# The comparison of two families of twists over an affine open

Let `A` be a quasi-coherent graded algebra over a scheme `S`, and let two graded algebras on the
relative `Proj` of `A` restrict to the twisting sheaves on `Proj A(U)` for `U` affine. An
isomorphism between them defines an endomorphism of the twisting sheaves on each `Proj A(U)`. Its
action on sections is computed here; it is used for the uniqueness in [Stacks, Tag 01NR].

## Main results

* `mapSection_injective`: the comparison map on sections over an open of `Proj A(U)` is injective.
* `iso_inv_app_hom_app`: an isomorphism of sheaves of modules followed by its inverse is the
  identity on sections.
* `iso_hom_app_inv_app`: the inverse of an isomorphism of sheaves of modules followed by the
  isomorphism is the identity on sections.
* `mul_app_congr`: the products of equal sections are equal.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.TwistRigidity

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### General facts -/

section General

universe v t uc vc

variable {C : Type uc} [Category.{vc} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- An isomorphism of sheaves of modules followed by its inverse is the identity on sections. -/
theorem iso_inv_app_hom_app {M N : SheafOfModules.{v} R} (ε : M ≅ N) (V : Cᵒᵖ)
    (w : (M.val.obj V : Type v)) : ε.inv.val.app V (ε.hom.val.app V w) = w :=
  calc ε.inv.val.app V (ε.hom.val.app V w) = (ε.hom ≫ ε.inv).val.app V w := rfl
    _ = (𝟙 M : M ⟶ M).val.app V w := by rw [ε.hom_inv_id]
    _ = w := rfl

/-- The inverse of an isomorphism of sheaves of modules followed by the isomorphism is the identity
on sections. -/
theorem iso_hom_app_inv_app {M N : SheafOfModules.{v} R} (ε : M ≅ N) (V : Cᵒᵖ)
    (w : (N.val.obj V : Type v)) : ε.hom.val.app V (ε.inv.val.app V w) = w :=
  iso_inv_app_hom_app ε.symm V w

/-- The products of equal sections are equal. -/
theorem mul_app_congr (B : SheafOfModules.GradedAlgebra.{t, v} R) (i j : ℤ) (W : Cᵒᵖ)
    {x x' : (B.piece i).val.obj W} {y y' : (B.piece j).val.obj W} (hx : x = x')
    (hy : y = y') : (B.mul i j).app W x y = (B.mul i j).app W x' y' := by
  rw [hx, hy]

/-- An open inside the image of an open immersion is the image of its preimage. -/
theorem image_preimage_eq_self {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {W : Y.Opens}
    (hW : W ≤ f ''ᵁ ⊤) : f ''ᵁ (f ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, ← Scheme.Hom.image_top_eq_opensRange]
  exact inf_eq_right.mpr hW

end General

/-! ### The chart comparison -/

section Relative

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}
  {algebra : SchemeGradedAlgebra (relativeProj A).scheme}

/-- The comparison map on sections over an open of `Proj A(U)` is injective. -/
theorem mapSection_injective (D : ChartData A algebra) (U : S.Opens)
    (hU : IsAffineOpen U) (n : ℤ) (V : (AlgebraicGeometry.Proj (A.grading U)).Opens) :
    Function.Injective (D.mapSection U hU n V) := by
  let := D.chart_isOpenImmersion U hU
  have key : ∀ a, (D.chartIso U hU n).hom.val.app (op V)
      ((Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU)
        (algebra.piece n) V).inv (D.mapSection U hU n V a)) = a :=
    fun a ↦ iso_hom_app_inv_app (D.chartIso U hU n) (op V) a
  intro a b hab
  refine (key a).symm.trans (Eq.trans ?_ (key b))
  exact congrArg (fun z ↦ (D.chartIso U hU n).hom.val.app (op V)
    ((Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU)
      (algebra.piece n) V).inv z)) hab

end Relative

end DCAG.AlgebraicGeometry.TwistRigidity

end
