/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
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
# K-injective complexes

Let `A` be an abelian category.

## Main results

* `CochainComplex.isKInjective_tfae`: a complex `I` is K-injective if and only if `Hom_{K(A)}(-, I)`
  inverts quasi-isomorphisms, if and only if `Hom_{K(A)}(K, I) → Hom_{D(A)}(K, I)` is bijective for
  all `K`.
* `CochainComplex.isKInjective_two_out_of_three_of_distTriang`: if two complexes of a distinguished
  triangle of `K(A)` are K-injective, so is the third.
* `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective`:
  if every complex has a quasi-isomorphism to a K-injective one, every functor on `K(A)` has a right
  derived functor, computed by K-injective complexes.

## References

* [Stacks Project, Tag 05SV](https://stacks.math.columbia.edu/tag/05SV)
* [Stacks Project, Tag 05SX](https://stacks.math.columbia.edu/tag/05SX)
* [Stacks Project, Tag 070I](https://stacks.math.columbia.edu/tag/070I)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 090X](https://stacks.math.columbia.edu/tag/090X)
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

/-! ### Terminal indices and locality -/

/-- If a functor `S : C ⥤ D` is bijective on morphisms into a fixed object `Y : C`, then
`𝟙 (S.obj Y)` is a terminal object of `CostructuredArrow S (S.obj Y)`. This is
`CategoryTheory.CostructuredArrow.mkIdTerminal` with the full-and-faithful hypothesis on `S`
weakened to bijectivity at the single object `Y`. -/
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

/-- A cochain complex is K-injective iff its image in the homotopy category is local for the
quasi-isomorphisms, i.e. precomposition with a quasi-isomorphism of `K(A)` is bijective on
morphisms into it. -/
private lemma isKInjective_iff_isLocal_quasiIso {A : Type u₁} [Category.{v₁} A] [Abelian A]
    (I : CochainComplex A ℤ) :
    I.IsKInjective ↔ (HomotopyCategory.quasiIso A (.up ℤ)).isLocal
      ((HomotopyCategory.quotient A (.up ℤ)).obj I) := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.isLocal_trW]

/-- **Stacks 070I**, condition (3), for an arbitrary localization functor. If `I` is a K-injective
complex and `L : K(A) ⥤ D` is a localization functor for the quasi-isomorphisms of `K(A)`, then
`L` is bijective on morphisms into the image of `I` in `K(A)`: being K-injective says that this
image is right orthogonal to the acyclic complexes, and the class of morphisms attached to that
triangulated subcategory is the quasi-isomorphisms. -/
@[sga "4½ Etat_0 2.5.3" "(b), special case"]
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

/-- For `I` K-injective, `𝟙 (L I)` is a terminal object of the index category
`CostructuredArrow L (L I)` computing the left Kan extension along `L` at `L I`. -/
private noncomputable def isTerminalMkIdOfIsKInjective {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {D : Type u₃} [Category.{v₃} D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {I : CochainComplex A ℤ} (hI : I.IsKInjective) :
    IsTerminal (CostructuredArrow.mk
      (𝟙 (L.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :=
  costructuredArrowMkIdTerminalOfBijective L (map_bijective_of_isKInjective L hI)

/-- Every functor on `K(A)` has a pointwise right derived functor at a K-injective complex: the
colimit computing the pointwise left Kan extension there is a colimit over an index category with
a terminal object. -/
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

/-- Let `A` be an abelian category such that every complex admits a quasi-isomorphism towards a
K-injective complex, and let `F : K(A) ⥤ D'` be a functor on the homotopy category of
`ℤ`-indexed cochain complexes. Then, in Mathlib's language of Kan extensions:

* `F` has a pointwise right derived functor with respect to the quasi-isomorphisms `Qis(A)` of
  `K(A)`; in particular `F.HasRightDerivedFunctor Qis(A)` holds, i.e. `F` has a right derived
  functor `RF : D(A) ⥤ D'`, a left Kan extension of `F` along the localization `K(A) ⥤ D(A)`;
* every K-injective complex `I` computes `RF`: for any localization functor `L` for `Qis(A)` and
  any right derived functor `RF` of `F` with unit `α : F ⟶ L ⋙ RF`, the canonical map
  `α.app I : F(I) ⟶ RF(I)` is an isomorphism, which is the source's `RF(I) = F(I)`.

These are the Mathlib-side conclusions of Stacks 070K; the statement in the source's own
terms (Tags 05SV and 05SX) is
`CategoryTheory.Functor.isRightDerivable_and_computesRightDerived_of_exists_quasiIso_isKInjective`,
which carries them as well. -/
public theorem hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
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

end

section

universe w v u

open CategoryTheory Limits Pretriangulated ZeroObject

/-- An object of a pretriangulated category satisfying an object property `P` becomes a zero object
in any localization at the class `P.trW` of morphisms whose cone satisfies `P`. -/
private lemma isZero_obj_of_isLocalization_trW {C : Type*} [Category C] {D : Type*} [Category D]
    [HasZeroMorphisms D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    (L : C ⥤ D) [L.PreservesZeroMorphisms] [L.IsLocalization P.trW] {X : C} (hX : P X) :
    IsZero (L.obj X) :=
  have : IsIso (L.map (0 : (0 : C) ⟶ X)) :=
    Localization.inverts L P.trW _ (ObjectProperty.trW.mk P (contractible_distinguished₁ X) hX)
  (L.map_isZero (isZero_zero C)).of_iso (asIso (L.map (0 : (0 : C) ⟶ X))).symm

namespace CochainComplex

/-- **Stacks 070I.** Let `A` be an abelian category and `I` a cochain complex in `A`. The
following are equivalent: (1) `I` is K-injective; (2) for every quasi-isomorphism `M ⟶ N` in
`K(A)`, precomposition `Hom_{K(A)}(N, I) → Hom_{K(A)}(M, I)` is bijective; (3) for every `N` in
`K(A)`, the localization map `Hom_{K(A)}(N, I) → Hom_{D(A)}(N, I)` is bijective. -/
@[stacks 070I]
public theorem isKInjective_tfae {A : Type u} [Category.{v} A] [Abelian A]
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

/-- **Stacks 090X.** Let `A` be an abelian category and let `(K, L, M, f, g, h)` be a
distinguished triangle of the homotopy category `K(A)` of cochain complexes in `A`, where `K`,
`L`, `M` are cochain complexes. If two out of `K`, `L`, `M` are K-injective, then so is the
third. -/
@[stacks 090X]
public theorem isKInjective_two_out_of_three_of_distTriang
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
