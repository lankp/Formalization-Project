/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import Preliminaries.DerivedCategories.Quotient
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived categories

Let `A` be an abelian category, `K(A)` its homotopy category of cochain complexes, `Ac(A)` the
subcategory of acyclic complexes and `Qis(A)` the class of quasi-isomorphisms.  The derived category
`D(A)` is the localization of `K(A)` at `Qis(A)`, or equivalently the Verdier quotient
`K(A)/Ac(A)`.  The bounded derived categories `D⁺(A)`, `D⁻(A)`, `Dᵇ(A)` are the localizations of
`K⁺(A)`, `K⁻(A)`, `Kᵇ(A)`.

## Main results

* `HomotopyCategory.isSaturated_subcategoryAcyclic_inverseImage_and_quasiIso_and_isLocalization`:
  the acyclic objects and the quasi-isomorphisms of a triangulated subcategory of `K(A)`, and the
  three localizations.
* `DerivedCategory.plus_iff`, `DerivedCategory.minus_iff`: the objects of `D⁺(A)` and `D⁻(A)` by the
  vanishing of their cohomology.

## Implementation notes

`K⁻(A)` and `Kᵇ(A)` are the strict images in `K(A)` of the bounded above and the bounded complexes,
as in `HomotopyCategory.isTriangulated_minus_bounded`.  A comparison functor `K*(A) ⥤ D*(A)` is an
equivalence `Qis*(A)⁻¹K*(A) ≌ D*(A)` in the form of `Functor.IsLocalization`.

## References

* [Stacks Project, Tag 05RS](https://stacks.math.columbia.edu/tag/05RS)
* [Stacks Project, Tag 05RU](https://stacks.math.columbia.edu/tag/05RU)
* [Stacks Project, Tag 05RW](https://stacks.math.columbia.edu/tag/05RW)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe w w' v v' u u'

/-! ### `H⁰` on the homotopy category is a homological functor -/

add_to_stacks 05RS "Hⁿ : K(A) ⥤ A is homological"
  HomotopyCategory.instIsHomologicalIntUpHomologyFunctor

/-! ### The bounded homotopy categories and the bounded derived categories -/

namespace CategoryTheory.ObjectProperty

/-- The inclusion of a full subcategory commutes strictly with the shift. -/
private lemma ι_obj_shift {C : Type*} [Category C] [HasShift C ℤ] (P : ObjectProperty C)
    [P.IsStableUnderShift ℤ] (X : P.FullSubcategory) (n : ℤ) :
    P.ι.obj (X⟦n⟧) = (P.ι.obj X)⟦n⟧ := by
  with_unfolding_all rfl

/-- For triangulated subcategories `Q ≤ P` of a pretriangulated category, the objects of `P` that
lie in `Q` form a triangulated subcategory of `P`. -/
private lemma isTriangulated_inverseImage_ι {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated] (hQP : Q ≤ P) :
    (Q.inverseImage P.ι).IsTriangulated := by
  obtain ⟨Z, hZ, hZQ⟩ := Q.exists_prop_of_containsZero
  have : (Q.inverseImage P.ι).ContainsZero :=
    ⟨⟨Z, hQP _ hZQ⟩, IsZero.of_full_of_faithful_of_isZero P.ι _ hZ, hZQ⟩
  have : (Q.inverseImage P.ι).IsStableUnderShift ℤ :=
    ⟨fun n ↦ ⟨fun X hX ↦ by
      rw [ObjectProperty.prop_shift_iff, ObjectProperty.prop_inverseImage_iff, ι_obj_shift]
      exact Q.le_shift n _ hX⟩⟩
  have : (Q.inverseImage P.ι).IsTriangulatedClosed₂ :=
    ⟨fun T hT h₁ h₃ ↦ by
      obtain ⟨W, hW, ⟨e⟩⟩ := Q.ext_of_isTriangulatedClosed₂' (P.ι.mapTriangle.obj T)
        (P.ι.map_distinguished T hT) h₁ h₃
      exact ⟨⟨W, hQP _ hW⟩, hW, ⟨(ObjectProperty.fullyFaithfulι P).preimageIso e⟩⟩⟩
  exact { }

end CategoryTheory.ObjectProperty

namespace HomotopyCategory

section

variable {A : Type u} {D : Type u'} [Category.{v} A] [Category.{v'} D] [Abelian A]

/-- The quasi-isomorphisms of a triangulated subcategory `P` of `K(A)` are the morphisms with an
acyclic cone. -/
private lemma quasiIso_inverseImage_eq_trW
    (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated] :
    (quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
      = ((subcategoryAcyclic A).inverseImage P.ι).trW := by
  ext K L f
  rw [ObjectProperty.inverseImage_trW_iff, ← quasiIso_eq_trW_subcategoryAcyclic]
  exact Iff.rfl

/-- The acyclic objects of a triangulated subcategory `P` of `K(A)` are those on which all shifts of
`H⁰` vanish. -/
private lemma homologicalKernel_eq
    (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated] :
    (P.ι ⋙ homologyFunctor A (ComplexShape.up ℤ) 0).homologicalKernel
      = (subcategoryAcyclic A).inverseImage P.ι := by
  ext X
  exact forall_congr' fun n ↦ Iso.isZero_iff
    ((homologyFunctor A (ComplexShape.up ℤ) 0).mapIso ((P.ι.commShiftIso n).app X))

/-- A localization of a triangulated subcategory `P` of `K(A)` at the quasi-isomorphisms is a
localization at the morphisms with an acyclic cone. -/
private lemma isLocalization_trW_inverseImage
    (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated]
    (L : P.FullSubcategory ⥤ D)
    [L.IsLocalization ((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι)] :
    L.IsLocalization ((subcategoryAcyclic A).inverseImage P.ι).trW := by
  rw [← quasiIso_inverseImage_eq_trW]
  infer_instance

/-- For a triangulated subcategory `P` of `K(A)`, the acyclic objects form a strictly full saturated
triangulated subcategory, the quasi-isomorphisms are the saturated multiplicative system that it
defines, and the acyclic objects are the kernel of every localization at them. -/
private lemma isSaturated_and_kernel_eq
    (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated]
    (L : P.FullSubcategory ⥤ D)
    [L.IsLocalization ((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι)] :
    (((subcategoryAcyclic A).inverseImage P.ι).IsClosedUnderIsomorphisms ∧
        ((subcategoryAcyclic A).inverseImage P.ι).IsTriangulated ∧
        ((subcategoryAcyclic A).inverseImage P.ι).IsSaturated) ∧
      (((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι).IsSaturated ∧
        ((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι).IsCompatibleWithTriangulation ∧
        ((subcategoryAcyclic A).inverseImage P.ι).trW =
          (quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι) ∧
      L.kernel = (subcategoryAcyclic A).inverseImage P.ι := by
  have hQis := quasiIso_inverseImage_eq_trW P
  have hker := homologicalKernel_eq P
  have hAc := isLocalization_trW_inverseImage P L
  have hH : L.IsLocalization
      (P.ι ⋙ homologyFunctor A (ComplexShape.up ℤ) 0).homologicalKernel.trW := by
    rwa [hker]
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, -⟩, -, -⟩ :=
    CategoryTheory.Functor.isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift
      (P.ι ⋙ homologyFunctor A (ComplexShape.up ℤ) 0) L
  rw [hker] at h1 h2 h3 h4 h5
  rw [hQis]
  exact ⟨⟨h1, h2, h3⟩, ⟨h4, h5, rfl⟩,
    ObjectProperty.isLeast_trW_kernel_and_kernel_eq_self.2 _ L⟩

variable (A) in
/-- `K⁻(A)`, the objects of `K(A)` represented by a bounded above complex. -/
private abbrev Kminus : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  (CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))

variable (A) in
/-- `Kᵇ(A)`, the objects of `K(A)` represented by a bounded complex. -/
private abbrev Kbounded : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  (CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))

private instance isTriangulated_Kminus : (Kminus A).IsTriangulated :=
  (isTriangulated_minus_bounded A).1

/-- The bounded objects of `K(A)` are those that are both bounded below and bounded above. -/
private lemma Kbounded_iff (X : HomotopyCategory A (ComplexShape.up ℤ)) :
    Kbounded A X ↔ plus A X ∧ Kminus A X := by
  obtain ⟨K : CochainComplex _ _, rfl⟩ := quotient_obj_surjective X
  constructor
  · intro hX
    obtain ⟨h₁, h₂⟩ := (strictMap_quotient_obj_iff _ K).1 hX
    exact ⟨(plus_quotient_obj_iff K).2 h₁, (strictMap_quotient_obj_iff _ K).2 h₂⟩
  · intro ⟨h₁, h₂⟩
    exact (strictMap_quotient_obj_iff _ K).2
      ⟨(plus_quotient_obj_iff K).1 h₁, (strictMap_quotient_obj_iff _ K).1 h₂⟩

/-- The bounded complexes are bounded above. -/
private lemma Kbounded_le_Kminus : Kbounded A ≤ Kminus A :=
  fun X hX ↦ ((Kbounded_iff X).1 hX).2

/-- A morphism from a complex that is strictly `≤ n` factors through the canonical truncation
`τ_{≤ n}` of its target. -/
private lemma exists_comp_ιTruncLE {K L : CochainComplex A ℤ} (n : ℤ) [K.IsStrictlyLE n]
    (φ : K ⟶ L) : ∃ ψ : K ⟶ L.truncLE n, ψ ≫ L.ιTruncLE n = φ :=
  ⟨inv (K.ιTruncLE n) ≫ CochainComplex.truncLEMap φ n, by
    rw [Category.assoc, CochainComplex.ιTruncLE_naturality, IsIso.inv_hom_id_assoc]⟩

/-- A morphism to a complex that is strictly `≥ n` factors through the canonical truncation
`τ_{≥ n}` of its source. -/
private lemma exists_πTruncGE_comp {K L : CochainComplex A ℤ} (n : ℤ) [L.IsStrictlyGE n]
    (φ : K ⟶ L) : ∃ ψ : K.truncGE n ⟶ L, K.πTruncGE n ≫ ψ = φ :=
  ⟨CochainComplex.truncGEMap φ n ≫ inv (L.πTruncGE n), by
    rw [← Category.assoc, CochainComplex.πTruncGE_naturality, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]⟩

/-- A morphism from a bounded above complex to an acyclic complex factors through an acyclic bounded
above complex. -/
private lemma isVerdierLeftLocalizing_Kminus :
    (Kminus A).IsVerdierLeftLocalizing (subcategoryAcyclic A) where
  fac {K L} φ hK hL := by
    obtain ⟨K : CochainComplex _ _, rfl⟩ := quotient_obj_surjective K
    obtain ⟨L : CochainComplex _ _, rfl⟩ := quotient_obj_surjective L
    obtain ⟨n, _⟩ := (strictMap_quotient_obj_iff _ K).1 hK
    obtain ⟨φ, rfl⟩ := (quotient _ _).map_surjective φ
    rw [quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hL
    obtain ⟨ψ, hψ⟩ := exists_comp_ιTruncLE n φ
    exact ⟨(quotient _ _).obj (L.truncLE n), (quotient _ _).map ψ,
      (quotient _ _).map (L.ιTruncLE n),
      (strictMap_quotient_obj_iff _ _).2 ⟨n, inferInstance⟩,
      (quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 (hL.truncLE _),
      by rw [← Functor.map_comp, hψ]⟩

/-- A morphism of `K⁻(A)` from an acyclic complex to a bounded below complex factors through an
acyclic bounded below complex. -/
private lemma isVerdierRightLocalizing_plus_inverseImage_Kminus :
    ((plus A).inverseImage (Kminus A).ι).IsVerdierRightLocalizing
      ((subcategoryAcyclic A).inverseImage (Kminus A).ι) where
  fac {X Y} f hX hY := by
    obtain ⟨X, hXm⟩ := X
    obtain ⟨Y, hYm⟩ := Y
    obtain ⟨K : CochainComplex _ _, rfl⟩ := quotient_obj_surjective X
    obtain ⟨L : CochainComplex _ _, rfl⟩ := quotient_obj_surjective Y
    obtain ⟨m, _⟩ := (strictMap_quotient_obj_iff _ K).1 hXm
    obtain ⟨n, _⟩ := (plus_quotient_obj_iff L).1 hY
    replace hX : subcategoryAcyclic A ((quotient A (ComplexShape.up ℤ)).obj K) := hX
    rw [quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hX
    obtain ⟨φ, hφ⟩ := (quotient A (ComplexShape.up ℤ)).map_surjective f.hom
    obtain ⟨ψ, hψ⟩ := exists_πTruncGE_comp n φ
    refine ⟨⟨(quotient _ _).obj (K.truncGE n),
        (strictMap_quotient_obj_iff _ _).2 ⟨m, inferInstance⟩⟩,
      ObjectProperty.homMk ((quotient _ _).map (K.πTruncGE n)),
      ObjectProperty.homMk ((quotient _ _).map ψ),
      (plus_quotient_obj_iff _).2 ⟨n, inferInstance⟩,
      (quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 (hX.truncGE _),
      ObjectProperty.hom_ext _ ?_⟩
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      ObjectProperty.homMk_hom, ← Functor.map_comp, hψ, hφ]

/-- The bounded below objects of `K⁻(A)` form a triangulated subcategory. -/
private instance isTriangulated_plus_inverseImage_Kminus :
    ((plus A).inverseImage (Kminus A).ι).IsTriangulated := by
  have := (isTriangulated_minus_bounded A).2
  have h : (plus A).inverseImage (Kminus A).ι = (Kbounded A).inverseImage (Kminus A).ι := by
    ext X
    exact ⟨fun hX ↦ (Kbounded_iff _).2 ⟨hX, X.property⟩, fun hX ↦ ((Kbounded_iff _).1 hX).1⟩
  rw [h]
  exact CategoryTheory.ObjectProperty.isTriangulated_inverseImage_ι _ _ Kbounded_le_Kminus

/-- `Kᵇ(A)` is the full subcategory of `K⁻(A)` on the bounded below objects. -/
private def KboundedInKminusEquiv :
    ((plus A).inverseImage (Kminus A).ι).FullSubcategory ≌ (Kbounded A).FullSubcategory where
  functor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _)
    (fun X ↦ (Kbounded_iff _).2 ⟨X.property, X.obj.property⟩)
  inverse := ObjectProperty.lift _
    (ObjectProperty.lift _ (ObjectProperty.ι _) (fun Y ↦ ((Kbounded_iff _).1 Y.property).2))
    (fun Y ↦ ((Kbounded_iff _).1 Y.property).1)
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp := by cat_disch

section

variable [HasDerivedCategory.{w} A]

/-- Let `Qh` send the objects with `P` to objects with `Q`.  The induced functor is essentially
surjective if every object with `Q` is the image of a complex whose class has `P`. -/
private lemma essSurj_lift {P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))}
    {Q : ObjectProperty (DerivedCategory A)} (hPQ : ∀ ⦃X⦄, P X → Q (DerivedCategory.Qh.obj X))
    (h : ∀ Y : Q.FullSubcategory, ∃ K : CochainComplex A ℤ,
      P ((quotient A (ComplexShape.up ℤ)).obj K) ∧
        Nonempty (Y.obj ≅ DerivedCategory.Q.obj K)) :
    (Q.lift (P.ι ⋙ DerivedCategory.Qh) (fun X ↦ hPQ X.property)).EssSurj where
  mem_essImage Y := by
    obtain ⟨K, hK, ⟨e⟩⟩ := h Y
    exact ⟨⟨_, hK⟩, ⟨Q.ι.preimageIso ((DerivedCategory.quotientCompQhIso A).app K ≪≫ e.symm)⟩⟩

/-- The image under `Qh` of a bounded above complex lies in `D⁻(A)`. -/
private lemma mem_minus_Qh_obj {X : HomotopyCategory A (ComplexShape.up ℤ)} (hX : Kminus A X) :
    DerivedCategory.TStructure.t.minus (DerivedCategory.Qh.obj X) := by
  obtain ⟨K : CochainComplex _ _, rfl⟩ := quotient_obj_surjective X
  obtain ⟨n, _⟩ := (strictMap_quotient_obj_iff _ K).1 hX
  exact ⟨n, DerivedCategory.TStructure.t.isLE_of_iso
    ((DerivedCategory.quotientCompQhIso A).symm.app K) n⟩

/-- The image under `Qh` of a bounded complex lies in `Dᵇ(A)`. -/
private lemma mem_bounded_Qh_obj {X : HomotopyCategory A (ComplexShape.up ℤ)}
    (hX : Kbounded A X) :
    DerivedCategory.TStructure.t.bounded (DerivedCategory.Qh.obj X) :=
  ⟨(DerivedCategory.Plus.Qh.obj ⟨X, ((Kbounded_iff X).1 hX).1⟩).property,
    mem_minus_Qh_obj ((Kbounded_iff X).1 hX).2⟩

/-- The functor `K⁻(A) ⥤ D⁻(A)` induced by `DerivedCategory.Qh`. -/
private noncomputable def QhMinus : (Kminus A).FullSubcategory ⥤ DerivedCategory.Minus A :=
  DerivedCategory.TStructure.t.minus.lift ((Kminus A).ι ⋙ DerivedCategory.Qh)
    (fun X ↦ mem_minus_Qh_obj X.property)

/-- The functor `K⁻(A) ⥤ D⁻(A)` is the restriction of `DerivedCategory.Qh`. -/
private noncomputable def QhMinusCompιIso :
    QhMinus (A := A) ⋙ DerivedCategory.Minus.ι ≅ (Kminus A).ι ⋙ DerivedCategory.Qh := Iso.refl _

private instance essSurj_QhMinus : (QhMinus (A := A)).EssSurj :=
  essSurj_lift (P := Kminus A) (Q := DerivedCategory.TStructure.t.minus)
    (fun _ hX ↦ mem_minus_Qh_obj hX) (fun Y ↦ by
      obtain ⟨n, hn⟩ := Y.property
      have : DerivedCategory.TStructure.t.IsLE Y.obj n := hn
      obtain ⟨K, _, ⟨e⟩⟩ := Y.obj.exists_iso_Q_obj_of_isLE n
      exact ⟨K, (strictMap_quotient_obj_iff _ K).2 ⟨n, inferInstance⟩, ⟨e⟩⟩)

/-- The functor `K⁻(A) ⥤ D⁻(A)` is a localization at the quasi-isomorphisms. -/
private lemma isLocalization_QhMinus :
    (QhMinus (A := A)).IsLocalization
      ((quasiIso A (ComplexShape.up ℤ)).inverseImage (Kminus A).ι) := by
  have := isVerdierLeftLocalizing_Kminus (A := A)
  rw [quasiIso_inverseImage_eq_trW]
  exact ((Kminus A).triangulatedLocalizerMorphism
    (subcategoryAcyclic A)).isLocalization_of_isLocalizedFullyFaithful QhMinusCompιIso.symm

/-- The functor `Kᵇ(A) ⥤ Dᵇ(A)` induced by `DerivedCategory.Qh`. -/
private noncomputable def QhBounded : (Kbounded A).FullSubcategory ⥤ DerivedCategory.Bounded A :=
  DerivedCategory.TStructure.t.bounded.lift ((Kbounded A).ι ⋙ DerivedCategory.Qh)
    (fun X ↦ mem_bounded_Qh_obj X.property)

/-- The functor `Kᵇ(A) ⥤ Dᵇ(A)` is the restriction of `DerivedCategory.Qh`. -/
private noncomputable def QhBoundedCompιIso :
    QhBounded (A := A) ⋙ DerivedCategory.Bounded.ι ≅ (Kbounded A).ι ⋙ DerivedCategory.Qh :=
  Iso.refl _

private instance essSurj_QhBounded : (QhBounded (A := A)).EssSurj :=
  essSurj_lift (P := Kbounded A) (Q := DerivedCategory.TStructure.t.bounded)
    (fun _ hX ↦ mem_bounded_Qh_obj hX) (fun Y ↦ by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Y.property
      have : DerivedCategory.TStructure.t.IsGE Y.obj a := ha
      have : DerivedCategory.TStructure.t.IsLE Y.obj b := hb
      obtain ⟨K, _, _, ⟨e⟩⟩ := Y.obj.exists_iso_Q_obj_of_isGE_of_isLE a b
      exact ⟨K, (strictMap_quotient_obj_iff _ K).2 ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩, ⟨e⟩⟩)

/-- The bounded below objects of `K⁻(A)` localize onto `Dᵇ(A)`. -/
private lemma isLocalization_KboundedInKminusEquiv_comp_QhBounded :
    (KboundedInKminusEquiv.functor ⋙ QhBounded (A := A)).IsLocalization
      (((subcategoryAcyclic A).inverseImage (Kminus A).ι).inverseImage
        ((plus A).inverseImage (Kminus A).ι).ι).trW := by
  have := isVerdierRightLocalizing_plus_inverseImage_Kminus (A := A)
  have := isLocalization_QhMinus (A := A)
  have := isLocalization_trW_inverseImage (Kminus A) (QhMinus (A := A))
  exact (ObjectProperty.triangulatedLocalizerMorphism _
    _).isLocalization_of_isLocalizedFullyFaithful
      (L₂ := QhMinus) (F := ObjectProperty.ιOfLE (fun _ hX ↦ hX.2)) (Iso.refl _)

/-- The functor `Kᵇ(A) ⥤ Dᵇ(A)` is a localization at the quasi-isomorphisms. -/
private lemma isLocalization_QhBounded :
    (QhBounded (A := A)).IsLocalization
      ((quasiIso A (ComplexShape.up ℤ)).inverseImage (Kbounded A).ι) := by
  have := isLocalization_KboundedInKminusEquiv_comp_QhBounded (A := A)
  refine Functor.IsLocalization.of_equivalence_source
    (KboundedInKminusEquiv.functor ⋙ QhBounded (A := A))
    (((subcategoryAcyclic A).inverseImage (Kminus A).ι).inverseImage
      ((plus A).inverseImage (Kminus A).ι).ι).trW
    _ _ KboundedInKminusEquiv (fun X Y f hf ↦ ?_) (fun X Y f hf ↦ ?_) (Iso.refl _)
  · rw [ObjectProperty.inverseImage_trW_iff, ObjectProperty.inverseImage_trW_iff,
      ← quasiIso_eq_trW_subcategoryAcyclic] at hf
    exact MorphismProperty.le_isoClosure _ _ hf
  · rw [MorphismProperty.inverseImage_iff] at hf
    have : IsIso (DerivedCategory.Bounded.ι.map ((QhBounded (A := A)).map f)) :=
      Localization.inverts DerivedCategory.Qh (quasiIso A (ComplexShape.up ℤ)) _ hf
    exact isIso_of_reflects_iso _ DerivedCategory.Bounded.ι

/-- Let `A` be an abelian category and `P` a triangulated subcategory of `K(A)`, for example
`K⁺(A)`, `K⁻(A)` or `Kᵇ(A)`.  The acyclic objects of `P` form a strictly full saturated triangulated
subcategory; the quasi-isomorphisms of `P` form a saturated multiplicative system compatible with
the triangulation, namely the morphisms with an acyclic cone; and the kernel of every localization
of `P` at the quasi-isomorphisms consists of the acyclic objects.  Moreover the functors
`K⁺(A) ⥤ D⁺(A)`, `K⁻(A) ⥤ D⁻(A)` and `Kᵇ(A) ⥤ Dᵇ(A)` induced by `Qh` are localizations at the
quasi-isomorphisms. -/
@[stacks 05RW]
public theorem isSaturated_subcategoryAcyclic_inverseImage_and_quasiIso_and_isLocalization :
    (∀ (P : ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ))) [P.IsTriangulated]
        (L : P.FullSubcategory ⥤ D)
        [L.IsLocalization ((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι)],
      (((subcategoryAcyclic A).inverseImage P.ι).IsClosedUnderIsomorphisms ∧
          ((subcategoryAcyclic A).inverseImage P.ι).IsTriangulated ∧
          ((subcategoryAcyclic A).inverseImage P.ι).IsSaturated) ∧
        (((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι).IsSaturated ∧
          ((quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι).IsCompatibleWithTriangulation ∧
          ((subcategoryAcyclic A).inverseImage P.ι).trW =
            (quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι) ∧
        L.kernel = (subcategoryAcyclic A).inverseImage P.ι) ∧
    (DerivedCategory.Plus.Qh (C := A)).IsLocalization (HomotopyCategory.Plus.quasiIso A) ∧
    (∃ F : ((CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))).FullSubcategory ⥤
        DerivedCategory.Minus A,
      Nonempty (F ⋙ DerivedCategory.Minus.ι ≅
          ((CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))).ι ⋙
            DerivedCategory.Qh) ∧
        F.IsLocalization ((quasiIso A (ComplexShape.up ℤ)).inverseImage
          ((CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))).ι)) ∧
    (∃ F : ((CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
          (quotient A (ComplexShape.up ℤ))).FullSubcategory ⥤
        DerivedCategory.Bounded A,
      Nonempty (F ⋙ DerivedCategory.Bounded.ι ≅
          ((CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
            (quotient A (ComplexShape.up ℤ))).ι ⋙ DerivedCategory.Qh) ∧
        F.IsLocalization ((quasiIso A (ComplexShape.up ℤ)).inverseImage
          ((CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
            (quotient A (ComplexShape.up ℤ))).ι)) :=
  ⟨fun P _ L _ ↦ isSaturated_and_kernel_eq P L, inferInstance,
    ⟨QhMinus, ⟨QhMinusCompιIso⟩, isLocalization_QhMinus⟩,
    ⟨QhBounded, ⟨QhBoundedCompιIso⟩, isLocalization_QhBounded⟩⟩

end

end

end HomotopyCategory

/-! ### The bounded derived categories, described by vanishing of cohomology -/

section Bounded

open Triangulated

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `X` of `D(A)` lies in `D⁺(A)` if and only if `Hⁿ(X) = 0` for all small `n`. -/
@[stacks 05RU "Ob(D^+(A)) = {X | H^n(X) = 0 for all n ≪ 0}", sga "6 I 1.1.5" "D^+ degree condition"]
public theorem plus_iff (X : DerivedCategory C) :
    (TStructure.t (C := C)).plus X ↔
      ∃ N : ℤ, ∀ n ≤ N, IsZero ((homologyFunctor C n).obj X) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, fun n hn ↦ (isGE_iff X m).1 hm n (by lia)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N + 1, (isGE_iff X (N + 1)).2 fun i hi ↦ hN i (by lia)⟩⟩

/-- An object `X` of `D(A)` lies in `D⁻(A)` if and only if `Hⁿ(X) = 0` for all large `n`. -/
@[stacks 05RU "Ob(D^-(A)) = {X | H^n(X) = 0 for all n ≫ 0}", sga "6 I 1.1.5" "D^- degree condition"]
public theorem minus_iff (X : DerivedCategory C) :
    (TStructure.t (C := C)).minus X ↔
      ∃ N : ℤ, ∀ n, N ≤ n → IsZero ((homologyFunctor C n).obj X) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, fun n hn ↦ (isLE_iff X m).1 hm n (by lia)⟩,
    fun ⟨N, hN⟩ ↦ ⟨N - 1, (isLE_iff X (N - 1)).2 fun i hi ↦ hN i (by lia)⟩⟩

end DerivedCategory

add_to_stacks 05RU "D(A), the derived category of an abelian category" DerivedCategory
add_to_sga "4½ Etat_0 3.1.1" DerivedCategory
add_to_sga "4½ Etat_0 3.1.3" DerivedCategory
add_to_sga "4½ Rapport 4.1" DerivedCategory
add_to_sga "5 I App.1.1" DerivedCategory
add_to_sga "5 IIIB 5.1" DerivedCategory
add_to_sga "6 I 1.1.5" "the derived fiber D(C_X)" DerivedCategory
add_to_sga "6 II 2.2.10" DerivedCategory
add_to_sga "6 II 2.3.2" DerivedCategory
add_to_sga "6 III 1.1" DerivedCategory
add_to_sga "6 III 5.1" DerivedCategory
add_to_stacks 05RU "H^0 : D(A) ⥤ A, and its shifts H^n" DerivedCategory.homologyFunctor
add_to_sga "4½ Etat_0 3.1.6" DerivedCategory.homologyFunctor
add_to_stacks 05RU "D^+(A), the bounded below derived category" DerivedCategory.Plus
add_to_sga "4 Vbis 1.3.8" DerivedCategory.Plus
add_to_sga "4 Vbis 2.4.1" DerivedCategory.Plus
add_to_sga "4½ Etat_0 3.1.1" DerivedCategory.Plus
add_to_sga "4½ Etat_0 3.1.3" DerivedCategory.Plus
add_to_sga "4½ Rapport 4.1" DerivedCategory.Plus
add_to_stacks 05RU "D^-(A), the bounded above derived category" DerivedCategory.Minus
add_to_sga "4½ Etat_0 3.1.2" DerivedCategory.Minus
add_to_sga "4½ Etat_0 3.1.3" DerivedCategory.Minus
add_to_sga "4½ Rapport 4.1" DerivedCategory.Minus
add_to_sga "6 I 1.1.5" "the fiber D⁻(C_X)" DerivedCategory.Minus
add_to_stacks 05RU "D^b(A), the bounded derived category" DerivedCategory.Bounded
add_to_sga "4½ Etat_0 3.1.2" DerivedCategory.Bounded
add_to_sga "4½ Etat_0 3.1.3" DerivedCategory.Bounded

end Bounded

end
