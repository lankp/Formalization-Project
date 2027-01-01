/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.Tags.EgaSgaAttribute

/-!
# K-injective complexes and localization

Let `A` be an abelian category. A complex is K-injective if and only if its image in `K(A)` is local
for the quasi-isomorphisms, and then `K(A)` and `D(A)` have the same morphisms to it. So K-injective
complexes compute right derived functors.

## Main results

* `Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective`: if each
  complex has a quasi-isomorphism to a K-injective complex, then each functor `F` on `K(A)` has a
  pointwise right derived functor `RF`, and `F(I) ⟶ RF(I)` is an isomorphism for `I` K-injective.
* `CochainComplex.isKInjective_tfae`: K-injectivity by locality, and by the morphisms in `D(A)`.
* `CochainComplex.isKInjective_two_out_of_three_of_distTriang`: if two complexes of a distinguished
  triangle of `K(A)` are K-injective, then so is the third.

## References

* [Stacks Project, Tag 070I](https://stacks.math.columbia.edu/tag/070I)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 090X](https://stacks.math.columbia.edu/tag/090X)
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

/-! ### Terminal indices and locality -/

/-- If a functor `S` is bijective on the morphisms to `Y`, then `𝟙 (S.obj Y)` is a terminal object
of `CostructuredArrow S (S.obj Y)`. -/
private noncomputable def costructuredArrowMkIdTerminalOfBijective {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (S : C ⥤ D) {Y : C}
    (hS : ∀ X : C, Function.Bijective (S.map : (X ⟶ Y) → (S.obj X ⟶ S.obj Y))) :
    IsTerminal (CostructuredArrow.mk (𝟙 (S.obj Y))) :=
  IsTerminal.ofUniqueHom
    (fun c ↦ CostructuredArrow.homMk ((hS c.left).surjective c.hom).choose (by
      simp [((hS c.left).surjective c.hom).choose_spec]))
    (fun c m ↦ by
      ext
      simp only [CostructuredArrow.homMk_left]
      refine (hS c.left).injective ?_
      rw [((hS c.left).surjective c.hom).choose_spec]
      simpa using CostructuredArrow.w m)

/-! ### K-injective complexes as local objects -/

/-- A complex is K-injective if and only if its image in the homotopy category is local for the
quasi-isomorphisms. -/
private lemma isKInjective_iff_isLocal_quasiIso {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (I : CochainComplex A ℤ) :
    I.IsKInjective ↔ (HomotopyCategory.quasiIso A (.up ℤ)).isLocal
      ((HomotopyCategory.quotient A (.up ℤ)).obj I) := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.isLocal_trW]

/-- A localization functor of `K(A)` at the quasi-isomorphisms is bijective on the morphisms to a
K-injective complex. -/
private lemma map_bijective_of_isKInjective {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {D : Type u₃} [Category.{v₃} D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {I : CochainComplex A ℤ} (hI : I.IsKInjective)
    (X : HomotopyCategory A (ComplexShape.up ℤ)) :
    Function.Bijective (L.map :
      (X ⟶ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) → _) := by
  have : L.IsLocalization (HomotopyCategory.subcategoryAcyclic A).trW := by
    rwa [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (CochainComplex.IsKInjective.rightOrthogonal I).map_bijective_of_isTriangulated L X

/-- For `I` K-injective, `𝟙 (L I)` is a terminal object of `CostructuredArrow L (L I)`. -/
private noncomputable def isTerminalMkIdOfIsKInjective {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {D : Type u₃} [Category.{v₃} D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {I : CochainComplex A ℤ} (hI : I.IsKInjective) :
    IsTerminal (CostructuredArrow.mk
      (𝟙 (L.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :=
  costructuredArrowMkIdTerminalOfBijective L (map_bijective_of_isKInjective L hI)

/-- Every functor on `K(A)` has a pointwise right derived functor at a K-injective complex. -/
private lemma hasPointwiseRightDerivedFunctorAt_of_isKInjective
    {A : Type u₁} [Category.{v₁} A] [Abelian A] {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) {I : CochainComplex A ℤ}
    (hI : I.IsKInjective) :
    F.HasPointwiseRightDerivedFunctorAt (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) := by
  rw [F.hasPointwiseRightDerivedFunctorAt_iff
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).Q _]
  exact ⟨_, colimitOfDiagramTerminal (isTerminalMkIdOfIsKInjective _ hI) _⟩

/-! ### K-injective complexes compute right derived functors -/

namespace Functor

/-- Let each complex over `A` have a quasi-isomorphism to a K-injective complex. Then every functor
`F` on `K(A)` has a pointwise right derived functor for the quasi-isomorphisms, and for each right
derived functor `RF` the canonical map `F(I) ⟶ RF(I)` is an isomorphism if `I` is K-injective
([Stacks, Tag 070K]). -/
@[stacks 070K]
theorem hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    {A : Type u₁} [Category.{v₁} A] [Abelian A] {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H)
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ∧
      ∀ {D : Type u₃} [Category.{v₃} D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
        [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
        (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
        [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
        (I : CochainComplex A ℤ), I.IsKInjective →
          IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) := by
  have h₁ : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
    intro X
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨I, f, hI, hf⟩ := hA K
    rw [F.hasPointwiseRightDerivedFunctorAt_iff_of_mem _
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f)
      (by rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff])]
    exact hasPointwiseRightDerivedFunctorAt_of_isKInjective F hI
  refine ⟨h₁, ?_⟩
  intro D _ L _ RF α _ I hI
  have hpt := Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
    (W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (L := L) (F' := RF) (α := α)
  have hI' := hpt (L.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))
  simpa using hI'.isIso_ι_app_of_isTerminal _ (isTerminalMkIdOfIsKInjective L hI)

end Functor

end CategoryTheory

universe w v u

open CategoryTheory Limits Pretriangulated ZeroObject

/-- An object with the property `P` is zero in a localization at the morphisms whose cone has the
property `P`. -/
private lemma isZero_obj_of_isLocalization_trW {C : Type*} [Category C] {D : Type*} [Category D]
    [HasZeroMorphisms D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    (L : C ⥤ D) [L.PreservesZeroMorphisms] [L.IsLocalization P.trW] {X : C} (hX : P X) :
    IsZero (L.obj X) :=
  have : IsIso (L.map (0 : (0 : C) ⟶ X)) :=
    Localization.inverts L P.trW _ (ObjectProperty.trW.mk P (contractible_distinguished₁ X) hX)
  (L.map_isZero (isZero_zero C)).of_iso (asIso (L.map (0 : (0 : C) ⟶ X))).symm

namespace CochainComplex

/-- **Characterization of K-injective complexes.** For a complex `I` over an abelian category these
are equivalent: `I` is K-injective; precomposition with each quasi-isomorphism of `K(A)` is
bijective on the morphisms to `I`; the morphisms to `I` in `K(A)` and in `D(A)` are the same. -/
@[stacks 070I]
theorem isKInjective_tfae {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (I : CochainComplex A ℤ) :
    List.TFAE
      [I.IsKInjective,
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).isLocal
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I),
        ∀ N : HomotopyCategory A (ComplexShape.up ℤ),
          Function.Bijective (DerivedCategory.Qh.map :
            (N ⟶ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) → _)] := by
  tfae_have 1 ↔ 2 := isKInjective_iff_isLocal_quasiIso I
  tfae_have 1 → 3 := fun _ N ↦ IsKInjective.Qh_map_bijective N I
  tfae_have 3 → 1 := fun h ↦ (isKInjective_iff_rightOrthogonal I).2 fun {_} f hM ↦
    (h _).injective ((isZero_obj_of_isLocalization_trW _ _ hM).eq_of_src _ _)
  tfae_finish

/-- If two complexes of a distinguished triangle of `K(A)` are K-injective, then so is the third. -/
@[stacks 090X]
theorem isKInjective_two_out_of_three_of_distTriang
    {A : Type u} [Category.{v} A] [Abelian A] {K L M : CochainComplex A ℤ}
    (f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)
    (g : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M)
    (h : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M ⟶
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang (HomotopyCategory A (ComplexShape.up ℤ))) :
    (L.IsKInjective → M.IsKInjective → K.IsKInjective) ∧
      (K.IsKInjective → M.IsKInjective → L.IsKInjective) ∧
      (K.IsKInjective → L.IsKInjective → M.IsKInjective) := by
  simp only [isKInjective_iff_rightOrthogonal]
  exact ⟨ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ hT,
    ObjectProperty.ext_of_isTriangulatedClosed₂ _ _ hT,
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT⟩

end CochainComplex

end
