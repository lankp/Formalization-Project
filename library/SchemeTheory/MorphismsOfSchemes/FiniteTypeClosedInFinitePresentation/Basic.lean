/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeClosedInFinitePresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Immersions into schemes of finite presentation

## Main results

* `AlgebraicGeometry.FinitePresentation.comp`: a composite of morphisms of finite presentation is of
  finite presentation.
* `AlgebraicGeometry.exists_qcqs_finitePresentation_isClosedImmersion_of_exists_immersion`: a
  quasi-compact scheme with an immersion over `S` into a scheme of finite presentation has a closed
  immersion over `S` into one.

## References

* [Stacks Project, Tag 01TR](https://stacks.math.columbia.edu/tag/01TR)
* [Stacks Project, Tag 01ZG](https://stacks.math.columbia.edu/tag/01ZG)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

add_to_sga "6 III 1.14" "special case" AlgebraicGeometry.locallyOfFinitePresentation_comp
add_to_ega "IV 1.4.3" AlgebraicGeometry.locallyOfFinitePresentation_comp

/-- A composite of morphisms of finite presentation is of finite presentation ([Stacks, Tag 01TR]).
-/
@[ega "I 6.6.4" "(ii), special case",
  ega "IV 1.4.3" "(ii), special case",
  ega "IV 1.6.2",
  sga "1 VIII 3.6",
  stacks 01TR "finite presentation"]
theorem FinitePresentation.comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : FinitePresentation f) (hg : FinitePresentation g) : FinitePresentation (f ≫ g) :=
  have := hf.1; have := hf.2.1; have := hf.2.2
  have := hg.1; have := hg.2.1; have := hg.2.2
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Let `S` be quasi-separated and `X` a quasi-compact scheme over `S` with an immersion over `S`
into a scheme of finite presentation over `S`. Then `X` has a closed immersion over `S` into a
quasi-compact and quasi-separated scheme of finite presentation over `S`. -/
theorem exists_qcqs_finitePresentation_isClosedImmersion_of_exists_immersion {X S : Scheme.{u}}
    (f : X ⟶ S) [CompactSpace X] [QuasiSeparatedSpace S]
    (h01ZE : ∃ (Y : Scheme.{u}) (g : Y ⟶ S) (i : X ⟶ Y),
      FinitePresentation g ∧ IsImmersion i ∧ i ≫ g = f) :
    ∃ (X' : Scheme.{u}) (p : X' ⟶ S) (ι : X ⟶ X'),
      FinitePresentation p ∧ IsClosedImmersion ι ∧ ι ≫ p = f ∧
        CompactSpace X' ∧ QuasiSeparatedSpace X' := by
  obtain ⟨Y, g, i, hg, hi, hif⟩ := h01ZE
  have : IsImmersion i := hi
  have := hg.1
  have := hg.2.1
  have := hg.2.2
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  have hkC : i.liftCoborder ≫ i.coborderRange.ι = i := i.liftCoborder_ι
  obtain ⟨V, hVc, -, hVr⟩ :=
    exists_compactOpen_covering_range i.liftCoborder (W := ⊤) (by simp)
  have hVsub : Set.range i.liftCoborder.base ⊆ Set.range V.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hVr
  have hjV : IsOpenImmersion.lift V.ι i.liftCoborder hVsub ≫ V.ι = i.liftCoborder :=
    IsOpenImmersion.lift_fac _ _ _
  have hjCI : IsClosedImmersion (IsOpenImmersion.lift V.ι i.liftCoborder hVsub) := by
    have : IsClosedImmersion (IsOpenImmersion.lift V.ι i.liftCoborder hVsub ≫ V.ι) := by
      rw [hjV]; infer_instance
    exact IsClosedImmersion.of_comp _ V.ι
  have hVcs : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hVc
  have hVqs : QuasiSeparatedSpace V.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (V.ι ≫ i.coborderRange.ι)
  have hfpVC : FinitePresentation (V.ι ≫ i.coborderRange.ι) :=
    ⟨inferInstance, quasiCompact_of_compactSpace _, inferInstance⟩
  refine ⟨V.toScheme, (V.ι ≫ i.coborderRange.ι) ≫ g,
    IsOpenImmersion.lift V.ι i.liftCoborder hVsub, hfpVC.comp hg, hjCI, ?_, hVcs, hVqs⟩
  calc IsOpenImmersion.lift V.ι i.liftCoborder hVsub ≫ (V.ι ≫ i.coborderRange.ι) ≫ g
      = ((IsOpenImmersion.lift V.ι i.liftCoborder hVsub ≫ V.ι) ≫ i.coborderRange.ι) ≫ g := by
        simp only [Category.assoc]
    _ = f := by rw [hjV, hkC, hif]

/-- Let `S` be quasi-separated and `X` a quasi-compact scheme over `S` with an immersion over `S`
into a scheme of finite presentation over `S`. Then `X` has a closed immersion over `S` into a
scheme of finite presentation over `S`. -/
theorem exists_finitePresentation_isClosedImmersion_of_exists_immersion {X S : Scheme.{u}}
    (f : X ⟶ S) [CompactSpace X] [QuasiSeparatedSpace S]
    (h01ZE : ∃ (Y : Scheme.{u}) (g : Y ⟶ S) (i : X ⟶ Y),
      FinitePresentation g ∧ IsImmersion i ∧ i ≫ g = f) :
    ∃ (X' : Scheme.{u}) (p : X' ⟶ S) (ι : X ⟶ X'),
      FinitePresentation p ∧ IsClosedImmersion ι ∧ ι ≫ p = f :=
  let ⟨X', p, ι, hp, hι, hcomm, _, _⟩ :=
    exists_qcqs_finitePresentation_isClosedImmersion_of_exists_immersion f h01ZE
  ⟨X', p, ι, hp, hι, hcomm⟩

end AlgebraicGeometry
