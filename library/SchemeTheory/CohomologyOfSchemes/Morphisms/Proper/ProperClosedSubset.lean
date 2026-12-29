/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperClosedSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.Int.Interval
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Closed subsets proper over a base

Let `f : X ⟶ S` be a morphism of schemes which is locally of finite type. A closed subset `Z`
of `X` is *proper over `S`* when the reduced induced closed subscheme on `Z` is proper over `S`.
This condition does not depend on the closed subscheme structure chosen on `Z`, it is inherited
by smaller closed subsets, it is preserved by finite unions, and its inverse image is proper
over the new base after any base change.

## Main definitions

* `AlgebraicGeometry.IsProperOver`: properness of a closed subset over the base.

## Main results

* `AlgebraicGeometry.isProperOver_iff_exists_isProper` and
  `AlgebraicGeometry.exists_isProper_iff_forall_isProper`: the reduced structure is proper
  exactly when some closed subscheme structure on the same support is, exactly when every one
  is.

## Implementation notes

The reduced induced structure on `Z` is the subscheme cut out by
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Z`, so `IsProperOver` is an `abbrev` for
properness of a composite of scheme morphisms and the existing proper-morphism API applies
to it directly. The hypothesis that `f` is locally of finite type is recorded in the binders of
`IsProperOver`, as in the source, even though the body does not use it: properness of the
composite already forces it.

A closed subscheme structure on `Z` is an ideal sheaf whose support is `Z`. Comparing two such
structures is where separatedness has to be descended along a surjective universally closed
morphism, which is the content of
`AlgebraicGeometry.isSeparated_of_surjective_universallyClosed`.

Finite unions are handled through the coproduct of the two reduced subschemes: its structure
morphism to `S` is proper because the induced morphism of coproducts is, and the union is the
image of that coproduct, so the image statement for universally closed morphisms gives the
result. Base change uses the comparison isomorphism between the pullback ideal sheaf's subscheme
and the fibre product of the subscheme.

## References

* [Stacks Project, Tag 0CYL](https://stacks.math.columbia.edu/tag/0CYL)
* [Stacks Project, Tag 0CYM](https://stacks.math.columbia.edu/tag/0CYM)
* [Stacks Project, Tag 0CYN](https://stacks.math.columbia.edu/tag/0CYN)
* [Stacks Project, Tag 0CYP](https://stacks.math.columbia.edu/tag/0CYP)
* [Stacks Project, Tag 0CYQ](https://stacks.math.columbia.edu/tag/0CYQ)
* [Stacks Project, Tag 0CYR](https://stacks.math.columbia.edu/tag/0CYR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- **Stacks 0CYM.** A closed subset `Z` of `X` is proper over `S` if its reduced induced closed
subscheme is proper over `S`. -/
@[stacks 0CYM]
public abbrev IsProperOver {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (Z : Closeds X) : Prop :=
  IsProper ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ f)

section Compare

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (Z : Closeds X)

/-- The support of the vanishing ideal sheaf of a closed subset is that closed subset. -/
private theorem support_vanishingIdeal_eq :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

/-- A morphism `p` is proper if some surjective universally closed `g` has proper composite
`g ≫ p`. -/
private theorem isProper_of_surjective_comp {A B S : Scheme.{u}} (g : A ⟶ B) (p : B ⟶ S)
    [Surjective g] [UniversallyClosed g] [IsProper (g ≫ p)] [LocallyOfFiniteType p] :
    IsProper p := by
  have : UniversallyClosed p := UniversallyClosed.of_comp_surjective g p
  have : IsSeparated (Over.mk (g ≫ p)).hom := IsProper.toIsSeparated (f := g ≫ p)
  let g' : Over.mk (g ≫ p) ⟶ Over.mk p := Over.homMk g
  have : Surjective g'.left := ‹Surjective g›
  have : UniversallyClosed g'.left := ‹UniversallyClosed g›
  have : IsSeparated p := isSeparated_of_surjective_universallyClosed g'
  exact IsProper.mk

/-- Any closed subscheme structure on a closed subset proper over the base is proper over the
base. -/
private theorem isProper_of_isProperOver (J : X.IdealSheafData) (hJ : J.support = Z)
    (hProper : IsProperOver f Z) : IsProper (J.subschemeι ≫ f) := by
  let V := Scheme.IdealSheafData.vanishingIdeal Z
  have hJV : J ≤ V :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := J) (Z := Z)).mp (by rw [hJ])
  let g : V.subscheme ⟶ J.subscheme := Scheme.IdealSheafData.inclusion hJV
  have hSupport : V.support = J.support := (support_vanishingIdeal_eq Z).trans hJ.symm
  have hSurj : Surjective g := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ : J.subschemeι y ∈ Set.range V.subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι, hSupport,
        ← Scheme.IdealSheafData.range_subschemeι]
      exact Set.mem_range_self y
    refine ⟨x, J.subschemeι.isEmbedding.injective ?_⟩
    change (g ≫ J.subschemeι) x = J.subschemeι y
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
    exact hx
  have : IsProper (g ≫ J.subschemeι ≫ f) := by
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
    exact hProper
  have : UniversallyClosed g := inferInstance
  exact isProper_of_surjective_comp g _

/-- **Stacks 0CYL, parts (1) and (2).** The reduced closed subscheme on `Z` is proper over `S`
exactly when some closed subscheme structure on `Z` is proper over `S`. -/
@[stacks 0CYL "parts (1) and (2)", ega "II 5.4.10" "indep. of subscheme"]
public theorem isProperOver_iff_exists_isProper :
    IsProperOver f Z ↔ ∃ I : X.IdealSheafData, I.support = Z ∧ IsProper (I.subschemeι ≫ f) := by
  refine ⟨fun hProper => ⟨_, support_vanishingIdeal_eq Z, hProper⟩, ?_⟩
  rintro ⟨I, hI, hProper⟩
  have hIV : I ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := I) (Z := Z)).mp (by rw [hI])
  simpa [Category.assoc] using
    (inferInstance : IsProper (Scheme.IdealSheafData.inclusion hIV ≫ (I.subschemeι ≫ f)))

/-- **Stacks 0CYL, parts (2) and (3).** If one closed subscheme structure on `Z` is proper over
`S`, then every closed subscheme structure on `Z` is proper over `S`. -/
@[stacks 0CYL "parts (2) and (3)", ega "II 5.4.10" "indep. of subscheme"]
public theorem exists_isProper_iff_forall_isProper :
    (∃ I : X.IdealSheafData, I.support = Z ∧ IsProper (I.subschemeι ≫ f)) ↔
      ∀ I : X.IdealSheafData, I.support = Z → IsProper (I.subschemeι ≫ f) :=
  ⟨fun h J hJ => isProper_of_isProperOver f Z J hJ ((isProperOver_iff_exists_isProper f Z).2 h),
    fun hAll => ⟨_, support_vanishingIdeal_eq Z, hAll _ (support_vanishingIdeal_eq Z)⟩⟩

end Compare

end AlgebraicGeometry

end
