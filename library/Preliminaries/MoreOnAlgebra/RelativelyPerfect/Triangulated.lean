/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect

/-!
# Relatively perfect complexes form a triangulated subcategory

Let `R → A` be flat and of finite presentation. The objects of `D(A)` that are perfect relative to
`R` form a triangulated subcategory that is closed under isomorphisms.

## Main definitions

* `PseudoCoherence.relativelyPerfect`: the property of the objects.

## Main results

* `PseudoCoherence.isClosedUnderIsomorphisms_relativelyPerfect` and
  `PseudoCoherence.isTriangulated_relativelyPerfect`: the two statements.

## Implementation notes

The derived tensor product is given by its universal property, and the functors `- ⊗ᴸ M` are assumed
to be exact.

## References

* [Stacks Project, Tag 0DHT](https://stacks.math.columbia.edu/tag/0DHT)
* [Stacks Project, Tag 0655](https://stacks.math.columbia.edu/tag/0655)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

namespace PseudoCoherence

universe u v w

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

open DCAG.PseudoCoherence DCAG.TorAmplitude

section Triangle

variable {R : Type u} [CommRing R]
  (derivedTensor :
    DerivedCategory (ModuleCat.{v} R) ⥤
      DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R))
  (comparison : ∀ M : ModuleCat.{v} R,
    DerivedCategory.Q ⋙
        derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) ⟶
      (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ M : ModuleCat.{v} R,
    (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsLeftDerivedFunctor
      (comparison M) (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))

/-- Tor amplitude in an interval implies that in a larger one. -/
private lemma hasTorAmplitude_mono (K : DerivedCategory (ModuleCat.{v} R)) {a b a' b' : ℤ}
    (ha : a' ≤ a) (hb : b ≤ b')
    (h : HasTorAmplitude derivedTensor comparison isLeftDerived K a b) :
    HasTorAmplitude derivedTensor comparison isLeftDerived K a' b' := by
  intro M i hi
  refine h M i ?_
  simp only [Set.mem_Icc, not_and, not_le] at hi ⊢
  lia

/-- An object isomorphic to one with Tor amplitude in `[a, b]` has Tor amplitude in `[a, b]`. -/
private lemma hasTorAmplitude_of_iso {X Y : DerivedCategory (ModuleCat.{v} R)} (e : X ≅ Y)
    {a b : ℤ} (h : HasTorAmplitude derivedTensor comparison isLeftDerived X a b) :
    HasTorAmplitude derivedTensor comparison isLeftDerived Y a b := fun M i hi ↦
  (h M i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).mapIso
      ((derivedTensor.mapIso e).app
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M))).symm

/-- An object isomorphic to one of finite Tor dimension has finite Tor dimension. -/
private lemma hasFiniteTorDimension_of_iso {X Y : DerivedCategory (ModuleCat.{v} R)} (e : X ≅ Y)
    (h : HasFiniteTorDimension derivedTensor comparison isLeftDerived X) :
    HasFiniteTorDimension derivedTensor comparison isLeftDerived Y := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, hasTorAmplitude_of_iso derivedTensor comparison isLeftDerived e h⟩

variable
  (commShift : ∀ M : ModuleCat.{v} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).CommShift ℤ)
  (triangulated : ∀ M : ModuleCat.{v} R, letI := commShift M;
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).IsTriangulated)

include commShift triangulated in
/-- The Tor amplitude of two objects of a distinguished triangle bounds that of the third. -/
private lemma hasTorAmplitude_of_distinguished
    (T : Triangle (DerivedCategory (ModuleCat.{v} R))) (hT : T ∈ distinguishedTriangles)
    (a b : ℤ) :
    (HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₁ (a + 1) (b + 1) →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₂ a b →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₃ a b) ∧
      (HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₁ a b →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₃ a b →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₂ a b) ∧
      (HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₂ (a + 1) (b + 1) →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₃ a b →
        HasTorAmplitude derivedTensor comparison isLeftDerived T.obj₁ (a + 1) (b + 1)) := by
  have key (M : ModuleCat.{v} R) :
      (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).mapTriangle.obj T ∈
          distinguishedTriangles := by
    let _ := commShift M
    let _ := triangulated M
    exact Functor.map_distinguished _ T hT
  refine ⟨fun h₁ h₂ M i hi ↦ ?_, fun h₁ h₃ M i hi ↦ ?_, fun h₂ h₃ M i hi ↦ ?_⟩
  · have hex := DerivedCategory.HomologySequence.exact₃ _ (key M) i (i + 1) rfl
    refine hex.isZero_of_both_zeros ((h₂ M i hi).eq_zero_of_src _)
      ((h₁ M (i + 1) ?_).eq_zero_of_tgt _)
    simp only [Set.mem_Icc, not_and, not_le] at hi ⊢
    lia
  · have hex := DerivedCategory.HomologySequence.exact₂ _ (key M) i
    exact hex.isZero_of_both_zeros ((h₁ M i hi).eq_zero_of_src _)
      ((h₃ M i hi).eq_zero_of_tgt _)
  · have hex := DerivedCategory.HomologySequence.exact₁ _ (key M) (i - 1) i (by lia)
    refine hex.isZero_of_both_zeros ((h₃ M (i - 1) ?_).eq_zero_of_src _)
      ((h₂ M i hi).eq_zero_of_tgt _)
    simp only [Set.mem_Icc, not_and, not_le] at hi ⊢
    exact fun h ↦ by linarith [hi (by linarith)]

include commShift triangulated in
/-- If two objects of a distinguished triangle have finite Tor dimension, so has the third. -/
private lemma hasFiniteTorDimension_of_distinguished
    (T : Triangle (DerivedCategory (ModuleCat.{v} R))) (hT : T ∈ distinguishedTriangles) :
    (HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₁ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₂ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₃) ∧
      (HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₁ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₃ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₂) ∧
      (HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₂ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₃ →
        HasFiniteTorDimension derivedTensor comparison isLeftDerived T.obj₁) := by
  have key := hasTorAmplitude_of_distinguished derivedTensor comparison isLeftDerived commShift
    triangulated T hT
  have mono := hasTorAmplitude_mono derivedTensor comparison isLeftDerived
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    exact ⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂,
      (key _ _).1 (mono _ (by lia) (by lia) h₁) (mono _ (by lia) (by lia) h₂)⟩
  · rintro ⟨a₁, b₁, h₁⟩ ⟨a₃, b₃, h₃⟩
    exact ⟨min a₁ a₃, max b₁ b₃,
      (key _ _).2.1 (mono _ (by lia) (by lia) h₁) (mono _ (by lia) (by lia) h₃)⟩
  · rintro ⟨a₂, b₂, h₂⟩ ⟨a₃, b₃, h₃⟩
    exact ⟨min (a₂ - 1) a₃ + 1, max (b₂ - 1) b₃ + 1,
      (key _ _).2.2 (mono _ (by lia) (by lia) h₂) (mono _ (by lia) (by lia) h₃)⟩

include commShift triangulated in
/-- The zero object has finite Tor dimension. -/
private lemma hasFiniteTorDimension_zero :
    HasFiniteTorDimension derivedTensor comparison isLeftDerived
      (0 : DerivedCategory (ModuleCat.{v} R)) := by
  refine ⟨0, 0, fun M i _ ↦ ?_⟩
  let _ := commShift M
  let _ := triangulated M
  exact (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map_isZero
    ((derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M)).map_isZero (isZero_zero _))

end Triangle

/-- A property that holds for zero and passes to the first and to the third object of a
distinguished triangle passes to all shifts. -/
private lemma isStableUnderShift_of_twoOutOfThree {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (h₁ : ∀ T : Triangle C, T ∈ distinguishedTriangles → P T.obj₂ → P T.obj₃ → P T.obj₁)
    (h₃ : ∀ T : Triangle C, T ∈ distinguishedTriangles → P T.obj₁ → P T.obj₂ → P T.obj₃) :
    P.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X hX
    induction n using Int.induction_on with
    | zero => exact P.prop_of_iso ((shiftFunctorZero C ℤ).symm.app X) hX
    | succ n hn =>
        exact P.prop_of_iso ((shiftFunctorAdd C (n : ℤ) 1).symm.app X)
          (h₃ _ (contractible_distinguished₂ (X⟦(n : ℤ)⟧)) hn P.prop_zero)
    | pred n hn =>
        apply h₁ (Triangle.mk (0 : X⟦-(n : ℤ) - 1⟧ ⟶ (0 : C)) 0
            (𝟙 ((X⟦-(n : ℤ) - 1⟧)⟦(1 : ℤ)⟧)))
          (contractible_distinguished₂ (X⟦-(n : ℤ) - 1⟧)) P.prop_zero
        exact P.prop_of_iso
          ((shiftFunctorAdd' C (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by lia)).app X) hn⟩

section Subcategory

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Flat R A] [Algebra.FinitePresentation R A]
  (derivedTensor :
    DerivedCategory (ModuleCat.{max u v w} R) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) ⥤ DerivedCategory (ModuleCat.{max u v w} R))
  (comparison : ∀ M : ModuleCat.{max u v w} R,
    DerivedCategory.Q ⋙
        derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj M) ⟶
      (tensorModuleRight M).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ M : ModuleCat.{max u v w} R,
    (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor
          (ModuleCat.{max u v w} R) 0).obj M)).IsLeftDerivedFunctor
      (comparison M)
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} R) (ComplexShape.up ℤ)))
  (commShift : ∀ M : ModuleCat.{max u v w} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj M)).CommShift ℤ)
  (triangulated : ∀ M : ModuleCat.{max u v w} R, letI := commShift M;
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj M)).IsTriangulated)

/-- The property of an object of `D(A)` to be perfect relative to `R`. -/
def relativelyPerfect : ObjectProperty (DerivedCategory (ModuleCat.{max u v w} A)) :=
  IsRelativelyPerfect derivedTensor comparison isLeftDerived

/-- An object isomorphic to a relatively perfect one is relatively perfect. -/
@[stacks 0DHT]
theorem isClosedUnderIsomorphisms_relativelyPerfect :
    (relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison
      isLeftDerived).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ⟨h.1.ofIso e,
    hasFiniteTorDimension_of_iso derivedTensor comparison isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.mapIso e) h.2⟩⟩

include commShift triangulated in
/-- If two objects of a distinguished triangle are relatively perfect, so is the third. -/
private lemma relativelyPerfect_of_distinguished
    (T : Triangle (DerivedCategory (ModuleCat.{max u v w} A)))
    (hT : T ∈ distinguishedTriangles) :
    let P := relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison isLeftDerived
    (P T.obj₁ → P T.obj₂ → P T.obj₃) ∧ (P T.obj₁ → P T.obj₃ → P T.obj₂) ∧
      (P T.obj₂ → P T.obj₃ → P T.obj₁) := by
  have hTF : ((ModuleCat.restrictScalars
      (algebraMap R A)).mapDerivedCategory.mapTriangle.obj T) ∈ distinguishedTriangles :=
    Functor.map_distinguished _ T hT
  have hpc := isPseudoCoherent_of_distinguished T hT
  have htor := hasFiniteTorDimension_of_distinguished derivedTensor comparison isLeftDerived
    commShift triangulated _ hTF
  exact ⟨fun h₁ h₂ ↦ ⟨hpc.1 h₁.1 h₂.1, htor.1 h₁.2 h₂.2⟩,
    fun h₁ h₃ ↦ ⟨hpc.2.1 h₁.1 h₃.1, htor.2.1 h₁.2 h₃.2⟩,
    fun h₂ h₃ ↦ ⟨hpc.2.2 h₂.1 h₃.1, htor.2.2 h₂.2 h₃.2⟩⟩

include commShift triangulated in
/-- The relatively perfect objects form a triangulated subcategory. See also [SGA, 6 III 4.2]. -/
@[stacks 0DHT]
theorem isTriangulated_relativelyPerfect :
    (relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison
      isLeftDerived).IsTriangulated := by
  let _ := isClosedUnderIsomorphisms_relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison
    isLeftDerived
  let _ : (relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison
      isLeftDerived).ContainsZero :=
    ⟨⟨0, isZero_zero _,
      ⟨(pseudoCoherent_of_isZero (0 : DerivedCategory (ModuleCat.{max u v w} A))
          (isZero_zero _)).1,
        hasFiniteTorDimension_of_iso derivedTensor comparison isLeftDerived
          (((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map_isZero
            (isZero_zero _)).iso (isZero_zero _)).symm
          (hasFiniteTorDimension_zero derivedTensor comparison isLeftDerived commShift
            triangulated)⟩⟩⟩
  have htri := relativelyPerfect_of_distinguished (A := A) derivedTensor comparison
    isLeftDerived commShift triangulated
  let _ := isStableUnderShift_of_twoOutOfThree
    (relativelyPerfect.{u, v, w} (A := A) derivedTensor comparison isLeftDerived)
    (fun T hT ↦ (htri T hT).2.2) (fun T hT ↦ (htri T hT).1)
  exact { ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ ((htri T hT).2.1 h₁ h₃) }

end Subcategory

end PseudoCoherence
