/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StrongGenerator/CoherentFunctorBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# The window of a cohomological functor on a tower of extensions

Let `H` be a cohomological functor on a triangulated category and `E` a class of objects with
`H^i(E) = 0` for `i ∉ [a, b]`. Then `H^i` vanishes on `smd(add(E[c, d])^{⋆ n})` for
`i ∉ [a + c, b + d]`.

## Main results

* `DCAG.TriangulatedGenerators.isZero_obj_op_shift_of_retractClosure_extensionProductIter`: the
  statement above, the contravariant form of [Stacks, Tag 0FX8].

## References

* [Stacks Project, Tag 0FZ8](https://stacks.math.columbia.edu/tag/0FZ8)
* [Stacks Project, Tag 0FZ7](https://stacks.math.columbia.edu/tag/0FZ7)
* [Stacks Project, Tag 0FX8](https://stacks.math.columbia.edu/tag/0FX8)
* [Stacks Project, Tag 0FX5](https://stacks.math.columbia.edu/tag/0FX5)
* [Stacks Project, Tag 0147](https://stacks.math.columbia.edu/tag/0147)
* [Stacks Project, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts
open CategoryTheory.ObjectProperty

universe u

namespace DCAG.TriangulatedGenerators

/-! ### The window of a cohomological functor on a tower -/

section CohomologicalWindow

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {D : Type*} [Category D] (G : C ⥤ D)

/-- Given `G : C ⥤ D` with `C` equipped with a `ℤ`-shift, and with the convention
`G^i(X) = G(X⟦i⟧)`, this is the class of objects `X` of `C` with `G^i(X) = 0` for `i ∉ [u, v]`. -/
private def vanishingOutside (u v : ℤ) : ObjectProperty C :=
  fun Y ↦ ∀ i ∉ Set.Icc u v, IsZero (G.obj (Y⟦i⟧))

private instance (u v : ℤ) : (vanishingOutside G u v).IsClosedUnderIsomorphisms where
  of_iso e hX i hi := (hX i hi).of_iso ((shiftFunctor C i ⋙ G).mapIso e.symm)

private instance (u v : ℤ) : (vanishingOutside G u v).IsStableUnderRetracts where
  of_retract r hY i hi := (hY i hi).of_retract (r.map (shiftFunctor C i ⋙ G))

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A wider window is a weaker condition. -/
private lemma vanishingOutside_mono {u v u' v' : ℤ} (hu : u' ≤ u) (hv : v ≤ v') :
    vanishingOutside G u v ≤ vanishingOutside G u' v' :=
  fun _ hX i hi ↦ hX i fun hi' ↦ hi (Set.Icc_subset_Icc hu hv hi')

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Shifting by `j` translates the window by `j`. -/
private lemma vanishingOutside_shift (u v j : ℤ) :
    (vanishingOutside G u v).shift j = vanishingOutside G (u + j) (v + j) := by
  ext Y
  exact ⟨fun hX i hi ↦ (G.isZero_obj_shift_shift_iff Y (i := i - j) (by lia)).1
      (hX _ (by simp only [Set.mem_Icc] at hi ⊢; lia)),
    fun hX i hi ↦ (G.isZero_obj_shift_shift_iff Y (k := j + i) rfl).2
      (hX _ (by simp only [Set.mem_Icc] at hi ⊢; lia))⟩

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The shifts by `j ∈ [c, d]` of a class `E` of objects with cohomology in `[a, b]` have their
cohomology in `[a + c, b + d]`. -/
private lemma iSup_shift_le_vanishingOutside {E : ObjectProperty C} {a b : ℤ}
    (hE : E ≤ vanishingOutside G a b) (c d : ℤ) :
    ⨆ j ∈ Set.Icc c d, E.shift j ≤ vanishingOutside G (a + c) (b + d) := by
  refine iSup₂_le fun j hj ↦ ?_
  rw [Set.mem_Icc] at hj
  calc E.shift j ≤ (vanishingOutside G a b).shift j := fun _ hX ↦ hE _ hX
    _ = vanishingOutside G (a + j) (b + j) := vanishingOutside_shift G a b j
    _ ≤ vanishingOutside G (a + c) (b + d) := vanishingOutside_mono G (by lia) (by lia)

variable (hext : ∀ T : Triangle C, T ∈ distTriang C →
  IsZero (G.obj T.obj₁) → IsZero (G.obj T.obj₃) → IsZero (G.obj T.obj₂))

include hext

/-- Objects with cohomology in a fixed window are closed under extensions, as soon as the
vanishing of `G` is inherited by the middle object of a distinguished triangle: shifting the
triangle by `i` turns the hypothesis into the assertion in degree `i`. -/
private lemma isTriangulatedClosed₂_vanishingOutside (u v : ℤ) :
    (vanishingOutside G u v).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ i hi ↦
    hext _ (Triangle.shift_distinguished T hT i) (h₁ i hi) (h₃ i hi)

/-- Objects with cohomology in a fixed window are closed under finite direct sums: `A ⨯ B` is the
middle object of the distinguished triangle `A ⟶ A ⨯ B ⟶ B ⟶ A⟦1⟧`. -/
private lemma isClosedUnderBinaryProducts_vanishingOutside (u v : ℤ) :
    (vanishingOutside G u v).IsClosedUnderBinaryProducts := by
  have := isTriangulatedClosed₂_vanishingOutside G hext u v
  refine isClosedUnderBinaryProducts_of_prop_prod _ ?_
  intro A B hA hB
  exact ext_of_isTriangulatedClosed₂ _ _ (binaryProductTriangle_distinguished A B) hA hB

/-- The window of `G` on the tower `smd(add(E[c, d])^{⋆ n})` is `[a + c, b + d]`, for any functor
`G` whose vanishing is inherited by the middle object of a distinguished triangle. -/
private theorem isZero_obj_shift_of_retractClosure_extensionProductIter_of_isZero_ext
    (E : ObjectProperty C) {a b : ℤ}
    (hE : ∀ ⦃Y : C⦄, E Y → ∀ i ∉ Set.Icc a b, IsZero (G.obj (Y⟦i⟧)))
    (c d : ℤ) (n : ℕ) {Y : C}
    (hY : ((⨆ j ∈ Set.Icc c d,
      E.isoClosure.shift j).binaryProductsClosure.extensionProductIter n).retractClosure Y)
    {i : ℤ} (hi : i ∉ Set.Icc (a + c) (b + d)) :
    IsZero (G.obj (Y⟦i⟧)) := by
  have := isTriangulatedClosed₂_vanishingOutside G hext (a + c) (b + d)
  have := isClosedUnderBinaryProducts_vanishingOutside G hext (a + c) (b + d)
  exact (retractClosure_le_iff _ _).2 (extensionProductIter_le_of_isTriangulatedClosed₂ _
    (limitsClosure_le (iSup_shift_le_vanishingOutside G
      ((isoClosure_le_iff _ _).2 fun _ hY' ↦ hE hY') c d)) n) Y hY i hi

end CohomologicalWindow

section Cohomological

open Opposite CategoryTheory.Pretriangulated.Opposite

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type*} [Category A] [Abelian A]

/-- The window of a cohomological functor on the tower `smd(add(E[c, d])^{⋆ n})`. Let
`H : Cᵒᵖ ⥤ 𝒜` be a cohomological functor on a triangulated category, with
`H^i(X) = H(X⟦i⟧)`, and let `E` be a class of objects of `C` with `H^i(E) = 0` for `E ∈ E` and
`i ∉ [a, b]`. Then every direct summand of an `n`-fold extension of finite direct sums of shifts
`E⟦-j⟧` with `E ∈ E` and `j ∈ [c, d]` satisfies `H^i(X) = 0` for `i ∉ [a + c, b + d]`. -/
theorem isZero_obj_op_shift_of_retractClosure_extensionProductIter
    (H : Cᵒᵖ ⥤ A) [H.IsHomological] (E : ObjectProperty C) {a b : ℤ}
    (hE : ∀ ⦃Y : C⦄, E Y → ∀ i ∉ Set.Icc a b, IsZero (H.obj (op (Y⟦i⟧))))
    (c d : ℤ) (n : ℕ) {Y : C}
    (hY : ((⨆ j ∈ Set.Icc c d,
      E.isoClosure.shift j).binaryProductsClosure.extensionProductIter n).retractClosure Y)
    {i : ℤ} (hi : i ∉ Set.Icc (a + c) (b + d)) :
    IsZero (H.obj (op (Y⟦i⟧))) :=
  (isZero_obj_shift_of_retractClosure_extensionProductIter_of_isZero_ext H.rightOp
    (fun T hT h₁ h₃ ↦ ((H.map_distinguished_op_exact T hT).isZero_of_both_isZero
      h₃.unop h₁.unop).op) E (fun _ hY' i hi' ↦ (hE hY' i hi').op) c d n hY hi).unop

end Cohomological

end DCAG.TriangulatedGenerators

namespace AlgebraicGeometry

open DCAG.Cohomology.PerfectComplexes DCAG.TriangulatedGenerators

/-- The perfect objects form a triangulated subcategory of `D(𝒪_X)`, at the locally small
derived category of `𝒪_X`-modules. This is
`DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect` read on the ringed
space underlying `X`, with the universe arguments written out. -/
instance isTriangulated_isPerfect_scheme (X : Scheme.{u}) :
    (show ObjectProperty (DerivedCategory X.Modules) from
      fun K ↦ IsPerfect (X := X.toRingedSpace) K).IsTriangulated :=
  @DCAG.Cohomology.PerfectTriangulatedSubcategory.isTriangulated_isPerfect.{u, u}
    X.toRingedSpace inferInstance

/-- The perfect objects form a strictly full subcategory of `D(𝒪_X)`, at the locally small
derived category of `𝒪_X`-modules. This is
`DCAG.Cohomology.PerfectComplexes.isClosedUnderIsomorphisms_isPerfect` read on the ringed space
underlying `X`, with the universe arguments written out. -/
instance isClosedUnderIsomorphisms_isPerfect_scheme (X : Scheme.{u}) :
    (show ObjectProperty (DerivedCategory X.Modules) from
      fun K ↦ IsPerfect (X := X.toRingedSpace) K).IsClosedUnderIsomorphisms :=
  @DCAG.Cohomology.PerfectComplexes.isClosedUnderIsomorphisms_isPerfect.{u, u, u}
    X.toRingedSpace inferInstance

end AlgebraicGeometry
