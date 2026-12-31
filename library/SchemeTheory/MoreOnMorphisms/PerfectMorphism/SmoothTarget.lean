/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/SmoothTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import SchemeTheory.Divisors.Relative.SmoothSection
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FlatBaseChange
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.RegularImmersion

/-!
# Perfect morphisms into a smooth scheme over a base

## Main results

* `AlgebraicGeometry.perfect_of_smooth_section`: a section of a smooth morphism is perfect.
* `AlgebraicGeometry.perfect_of_comp_of_smooth` and
  `AlgebraicGeometry.perfect_of_comp_eq_of_smooth`: a morphism `X ⟶ Y` over `S` with `Y` smooth over
  `S` is perfect if `X ⟶ S` is (Tag 068D).

## References

* [Stacks Project, Lemma 37.61.8 (Tag 068D)](https://stacks.math.columbia.edu/tag/068D)
* [Stacks Project, Lemma 37.61.3 (Tag 0688)](https://stacks.math.columbia.edu/tag/0688)
* [Stacks Project, Lemma 37.61.7 (Tag 068C)](https://stacks.math.columbia.edu/tag/068C)
* [Stacks Project, Lemma 37.61.4 (Tag 0689)](https://stacks.math.columbia.edu/tag/0689)
* [Stacks Project, Lemma 31.23.8 (Tag 067R)](https://stacks.math.columbia.edu/tag/067R)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A section of a smooth morphism of schemes is perfect. -/
public theorem perfect_of_smooth_section {W X : Scheme.{u}} (g : W ⟶ X) [Smooth g] (σ : X ⟶ W)
    (hσ : σ ≫ g = 𝟙 X) : Perfect σ := by
  have : IsImmersion σ := _root_.DCAG.AlgebraicGeometry.isImmersion_of_comp_eq_id σ g hσ
  exact perfect_of_isRegularImmersion σ
    (_root_.DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_section g σ hσ)

/-- Let `f : X ⟶ Y` and `q : Y ⟶ S` be morphisms of schemes with `q` smooth. If the composite `f ≫
q` is perfect, then `f` is perfect. -/
public theorem perfect_of_comp_of_smooth {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S) [Smooth q]
    [Perfect (f ≫ q)] : Perfect f := by
  have hw : 𝟙 X ≫ f ≫ q = f ≫ q := Category.id_comp _
  have : Perfect (pullback.lift (𝟙 X) f hw) :=
    perfect_of_smooth_section (pullback.fst (f ≫ q) q) _ (pullback.lift_fst _ _ _)
  have : Perfect (pullback.snd (f ≫ q) q) := perfect_pullback_snd (f ≫ q) q
  rw [← pullback.lift_snd (𝟙 X) f hw]
  infer_instance

/-- In a commutative triangle of morphisms of schemes with `f ≫ q = p`, `q` smooth and `p` perfect,
the morphism `f` is perfect. -/
@[stacks 068D]
public theorem perfect_of_comp_eq_of_smooth {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    {p : X ⟶ S} (hfq : f ≫ q = p) [Smooth q] [Perfect p] : Perfect f := by
  subst hfq
  exact perfect_of_comp_of_smooth f q

end AlgebraicGeometry
