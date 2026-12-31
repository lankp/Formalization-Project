/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Etale/OpenImmersionCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Étale morphisms and open immersions

* `AlgebraicGeometry.tfae_isOpenImmersion`: a morphism is an open immersion if and only if it is
  étale and universally injective, or a flat monomorphism locally of finite presentation.

## References

* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 02GP](https://stacks.math.columbia.edu/tag/02GP)
-/

add_to_stacks 02GP AlgebraicGeometry.Etale.instOfIsOpenImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks 025G.** For a morphism `f` of schemes the following are equivalent:
1. `f` is an open immersion;
2. `f` is universally injective and étale;
3. `f` is a flat monomorphism locally of finite presentation. -/
@[stacks 025G, ega "IV 17.9.1",
  sga "1 I 5.1" "more general",
  sga "3 X 3.7" "partial",
  sga "3 XXII 5.4.10" "more general",
  sga "7 IX 3.1.3" "more general"]
theorem tfae_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) :
    List.TFAE [IsOpenImmersion f,
      UniversallyInjective f ∧ Etale f,
      Flat f ∧ Mono f ∧ LocallyOfFinitePresentation f] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 3 := by
    rintro ⟨hui, het⟩
    have hunr : Unramified f := inferInstance
    have hoi : IsOpenImmersion (pullback.diagonal f) := inferInstance
    have hepi : Epi (pullback.diagonal f).base :=
      (TopCat.epi_iff_surjective _).mpr ((UniversallyInjective.iff_diagonal f).mp hui).1
    have : IsIso (pullback.diagonal f) :=
      (isIso_iff_isOpenImmersion_and_epi_base _).mpr ⟨hoi, hepi⟩
    exact ⟨inferInstance, (pullback.isIso_diagonal_iff f).mp inferInstance, inferInstance⟩
  tfae_have 3 → 1 := by
    rintro ⟨hflat, hmono, hfp⟩
    exact IsOpenImmersion.of_flat_of_mono f
  tfae_finish

end AlgebraicGeometry

end
