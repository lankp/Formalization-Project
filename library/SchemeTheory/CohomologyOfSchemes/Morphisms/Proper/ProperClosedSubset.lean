/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/ProperClosedSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Data.Int.Interval
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# Closed subsets that are proper over a base

Let `f : X ⟶ S` be a morphism locally of finite type.  A closed subset `Z` of `X` is proper over `S`
if its reduced closed subscheme is. Then every closed subscheme with underlying set `Z` is proper
over `S`.

## Main definitions

* `AlgebraicGeometry.IsProperOver`: a closed subset is proper over the base.

## Main results

* `isProperOver_iff_exists_isProper`: it is enough that one closed subscheme with this support is
  proper.
* `exists_isProper_iff_forall_isProper`: then all of them are proper.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0CYL, 0CYM
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- A closed subset `Z` of `X` is proper over `S` if its reduced closed subscheme is proper over
`S`. -/
@[stacks 0CYM]
abbrev IsProperOver {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (Z : Closeds X) : Prop :=
  IsProper ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ f)

section Compare

variable {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (Z : Closeds X)

/-- The support of the ideal of functions that vanish on `Z` is `Z`. -/
private theorem support_vanishingIdeal_eq :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

/-- Let `g` be surjective and universally closed, and `p` locally of finite type.  If `g ≫ p` is
proper, then so is `p`. -/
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

/-- If `Z` is proper over `S`, then so is every closed subscheme with support `Z`. -/
private theorem isProper_of_isProperOver (J : X.IdealSheafData) (hJ : J.support = Z)
    (hProper : IsProperOver f Z) : IsProper (J.subschemeι ≫ f) := by
  let V := Scheme.IdealSheafData.vanishingIdeal Z
  have hJV : J ≤ V :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := J) (Z := Z)).mp (by rw [hJ])
  let g : V.subscheme ⟶ J.subscheme := Scheme.IdealSheafData.inclusion hJV
  have hSupport : V.support = J.support := (support_vanishingIdeal_eq Z).trans hJ.symm
  have hSurj : Surjective g := by
    refine ⟨fun y ↦ ?_⟩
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

/-- A closed subset `Z` is proper over `S` if and only if some closed subscheme with support `Z` is
proper over `S`. -/
@[stacks 0CYL "parts (1) and (2)"]
theorem isProperOver_iff_exists_isProper :
    IsProperOver f Z ↔ ∃ I : X.IdealSheafData, I.support = Z ∧ IsProper (I.subschemeι ≫ f) := by
  refine ⟨fun hProper ↦ ⟨_, support_vanishingIdeal_eq Z, hProper⟩, ?_⟩
  rintro ⟨I, hI, hProper⟩
  have hIV : I ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal (I := I) (Z := Z)).mp (by rw [hI])
  simpa [Category.assoc] using
    (inferInstance : IsProper (Scheme.IdealSheafData.inclusion hIV ≫ (I.subschemeι ≫ f)))

/-- If one closed subscheme with support `Z` is proper over `S`, then all of them are. -/
@[stacks 0CYL "parts (2) and (3)"]
theorem exists_isProper_iff_forall_isProper :
    (∃ I : X.IdealSheafData, I.support = Z ∧ IsProper (I.subschemeι ≫ f)) ↔
      ∀ I : X.IdealSheafData, I.support = Z → IsProper (I.subschemeι ≫ f) :=
  ⟨fun h J hJ ↦ isProper_of_isProperOver f Z J hJ ((isProperOver_iff_exists_isProper f Z).2 h),
    fun hAll ↦ ⟨_, support_vanishingIdeal_eq Z, hAll _ (support_vanishingIdeal_eq Z)⟩⟩

end Compare

end AlgebraicGeometry
