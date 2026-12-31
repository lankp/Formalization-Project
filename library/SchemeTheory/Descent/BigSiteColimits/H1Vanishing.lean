/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/H1Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineDescent

/-!
# Epimorphisms of sheaves of modules on global sections

## Main results

* `SheafOfModules.surjective_val_app_of_epi_of_jointlyDetectsRange`: an epimorphism is surjective on
  the sections over a terminal object if every covering of it contains a family that detects its
  image.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- An epimorphism of sheaves of modules is surjective on the sections over a terminal object `T` if
every covering sieve of `T` contains a family that detects its image. -/
theorem surjective_val_app_of_epi_of_jointlyDetectsRange {T : C} {P N : SheafOfModules.{m} R}
    [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    (b : P ⟶ N) [Epi b]
    (hdet : ∀ S : Sieve T, S ∈ J T → ∃ (I : Type w) (V : I → C) (g : ∀ i, V i ⟶ T),
      (∀ i, S (g i)) ∧ JointlyDetectsRange.{w} b g) :
    Function.Surjective (b.val.app (op T)) :=
  surjective_val_app_of_jointlyDetectsRange.{w} b
    (DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi b) hdet

end SheafOfModules
