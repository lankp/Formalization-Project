/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedIndexing/Composite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.DerivedCategories.RightDerivedEdge
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.Shift.ComputesShift

/-!
# Values of the right derived functors at the chosen injective resolution

Let `P : 𝒜 ⥤ ℬ` and `Q : ℬ ⥤ 𝒞` be additive functors between abelian categories, with `𝒜` and `ℬ`
having enough injectives. The canonical transformation `R(Q ∘ P) ⟶ RQ ∘ RP` of functors
`D⁺(𝒜) ⥤ D⁺(𝒞)` is an isomorphism when `P` maps injective objects to objects acyclic for `Q`
(`CategoryTheory.Functor.isIso_iff_rightAcyclic_obj_injective`). This file has the computations with
which this isomorphism is compared with Mathlib's `ℕ`-indexed derived functors.

## Main results

* `DCAG.DerivedIndexing.isoRightDerivedObj_injectiveResolution`: at the chosen injective
  resolution, `CategoryTheory.InjectiveResolution.isoRightDerivedObj` is the comparison
  `HomotopyCategory.homologyFunctorFactors` between homology computed in the homotopy category
  and homology computed on complexes.
* `DCAG.DerivedIndexing.mapHomotopyCategorySingleFunctor_inv_app_degree`: a comparison of single
  functors, as `HomologicalComplex.singleMapHomologicalComplex`.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits ComplexShape DerivedCategory

namespace DCAG.DerivedIndexing

universe w w' w'' v v' v'' u u' u''

/-! ### The chosen injective resolution -/

section Chosen

variable {A : Type u} {B : Type u'} [Category.{v} A] [Category.{v'} B]
  [Abelian A] [Abelian B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] (X : A) (i : ℕ)

/-- The comparison `CategoryTheory.InjectiveResolution.iso` of the chosen injective resolution
of `X` with itself is the identity. -/
theorem injectiveResolution_iso_hom : ((injectiveResolution X).iso).hom =
    𝟙 ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj
      (injectiveResolution X).cocomplex) :=
  HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descIdHomotopy _ _)

/-- `injectiveResolution_iso_hom` after an additive functor. -/
theorem map_injectiveResolution_iso_hom :
    (F.mapHomotopyCategory (ComplexShape.up ℕ)).map ((injectiveResolution X).iso).hom =
      𝟙 ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj
          (injectiveResolution X).cocomplex)) := by
  rw [injectiveResolution_iso_hom]
  exact (F.mapHomotopyCategory (ComplexShape.up ℕ)).map_id _

/-- At the chosen injective resolution,
`CategoryTheory.InjectiveResolution.isoRightDerivedToHomotopyCategoryObj` is the identity. -/
theorem isoRightDerivedToHomotopyCategoryObj_injectiveResolution :
    ((injectiveResolution X).isoRightDerivedToHomotopyCategoryObj F).hom =
      𝟙 ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj
        ((HomotopyCategory.quotient A (ComplexShape.up ℕ)).obj
          (injectiveResolution X).cocomplex)) :=
  (congrArg (fun w ↦ w ≫ ((F.mapHomotopyCategoryFactors (ComplexShape.up ℕ)).app
      (injectiveResolution X).cocomplex).hom) (map_injectiveResolution_iso_hom F X)).trans
    (Category.id_comp _)

/-- At the chosen injective resolution, `CategoryTheory.InjectiveResolution.isoRightDerivedObj`
is the comparison between homology computed in the homotopy category and homology computed on
complexes. -/
theorem isoRightDerivedObj_injectiveResolution :
    ((injectiveResolution X).isoRightDerivedObj F i).hom =
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℕ) i).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex) :=
  (congrArg (fun w ↦ w ≫ (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℕ) i).hom.app
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex))
    (((congrArg (HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) i).map
        (isoRightDerivedToHomotopyCategoryObj_injectiveResolution F X)).trans
      ((HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) i).map_id _)) :
      (HomotopyCategory.homologyFunctor B (ComplexShape.up ℕ) i).map
        ((injectiveResolution X).isoRightDerivedToHomotopyCategoryObj F).hom = _)).trans
    (Category.id_comp _)

/-- `isoRightDerivedObj_injectiveResolution`, for the inverse. -/
theorem isoRightDerivedObj_injectiveResolution_inv :
    ((injectiveResolution X).isoRightDerivedObj F i).inv =
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℕ) i).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex) := by
  have h : ((injectiveResolution X).isoRightDerivedObj F i) =
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℕ) i).app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (injectiveResolution X).cocomplex) :=
    Iso.ext (isoRightDerivedObj_injectiveResolution F X i)
  exact congrArg Iso.inv h

end Chosen

/-! ### The comparison of the single functors with the single functors on complexes -/

section SingleUnwind

/-- Six identity morphisms, given as hypotheses, cancelled out of a left-associated composite of
seven. -/
private lemma cancel_ids₆ {X : Type*} [Category* X] {a b : X} (q : a ⟶ b)
    (i₁ i₂ : a ⟶ a) (i₃ i₄ i₅ i₆ : b ⟶ b) (h₁ : i₁ = 𝟙 a) (h₂ : i₂ = 𝟙 a)
    (h₃ : i₃ = 𝟙 b) (h₄ : i₄ = 𝟙 b) (h₅ : i₅ = 𝟙 b) (h₆ : i₆ = 𝟙 b) :
    (((((i₁ ≫ i₂) ≫ q) ≫ i₃) ≫ i₄) ≫ i₅) ≫ i₆ = q := by
  subst h₁ h₂ h₃ h₄ h₅ h₆; simp

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] (P : C ⥤ D) [P.Additive]

omit [Abelian D] [P.Additive] in
/-- `HomotopyCategory.singleFunctorPostcompQuotientIso` has identity components. -/
lemma singleFunctorPostcompQuotientIso_hom_app_degree (n : ℤ) (X : C) :
    (HomotopyCategory.singleFunctorPostcompQuotientIso C n).hom.app X =
      𝟙 ((HomotopyCategory.singleFunctor C n).obj X) := rfl

omit [Abelian D] [P.Additive] in
/-- `HomotopyCategory.singleFunctorPostcompQuotientIso` has identity components. -/
lemma singleFunctorPostcompQuotientIso_inv_app_degree (n : ℤ) (X : C) :
    (HomotopyCategory.singleFunctorPostcompQuotientIso C n).inv.app X =
      𝟙 ((HomotopyCategory.singleFunctor C n).obj X) := rfl

omit [Abelian D] [P.Additive] in
/-- `HomotopyCategory.singleFunctorPostcompQuotientIso` has identity components. -/
lemma singleFunctorPostcompQuotientIso_hom_app (X : C) :
    (HomotopyCategory.singleFunctorPostcompQuotientIso C 0).hom.app X =
      𝟙 ((HomotopyCategory.singleFunctor C 0).obj X) := rfl

omit [Abelian D] [P.Additive] in
/-- `HomotopyCategory.singleFunctorPostcompQuotientIso` has identity components. -/
lemma singleFunctorPostcompQuotientIso_inv_app (X : C) :
    (HomotopyCategory.singleFunctorPostcompQuotientIso C 0).inv.app X =
      𝟙 ((HomotopyCategory.singleFunctor C 0).obj X) := rfl

/-- `CategoryTheory.Functor.mapHomotopyCategoryFactors` has identity components. -/
lemma mapHomotopyCategoryFactors_inv_app (K : HomologicalComplex C (ComplexShape.up ℤ)) :
    (P.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K =
      𝟙 ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := rfl

/-- `CategoryTheory.Functor.mapHomotopyCategorySingleFunctor` is the class of
`HomologicalComplex.singleMapHomologicalComplex`: the identification of `P(ℱ[n])` with
`(Pℱ)[n]` in the homotopy category is the one on complexes, read through the quotient. -/
lemma mapHomotopyCategorySingleFunctor_inv_app_degree (n : ℤ) (X : C) :
    (P.mapHomotopyCategorySingleFunctor n).inv.app X =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) n).inv.app X) := by
  simp only [Functor.mapHomotopyCategorySingleFunctor, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, singleFunctorPostcompQuotientIso_hom_app_degree,
    singleFunctorPostcompQuotientIso_inv_app_degree, mapHomotopyCategoryFactors_inv_app]
  exact cancel_ids₆ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    (CategoryTheory.Functor.map_id (P.mapHomotopyCategory (ComplexShape.up ℤ))
      ((HomotopyCategory.singleFunctor C n).obj X))

/-- `CategoryTheory.Functor.mapHomotopyCategorySingleFunctor` is the class of
`HomologicalComplex.singleMapHomologicalComplex` in degree zero: the case `n = 0` of
`mapHomotopyCategorySingleFunctor_inv_app_degree`. -/
lemma mapHomotopyCategorySingleFunctor_inv_app (X : C) :
    (P.mapHomotopyCategorySingleFunctor 0).inv.app X =
      (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) 0).inv.app X) :=
  mapHomotopyCategorySingleFunctor_inv_app_degree P 0 X

end SingleUnwind

end DCAG.DerivedIndexing
