/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/AdjointAndProducts.lean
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
# Adjoint functors and products of K-injective complexes

A right adjoint of an exact functor preserves K-injective complexes, and so do products.

## Main definitions

* `CategoryTheory.Adjunction.mapHomologicalComplex`: the adjunction between categories of complexes
  that an adjunction of additive functors induces.
* `DCAG.Injectives.KInjectiveProduct.derivedHomComparison`: the comparison of the morphisms in
  `D(A)` to a product of complexes with families of morphisms.
* `DCAG.Injectives.KInjectiveProduct.productHomotopyIsLimit`: a product of complexes is their
  product in `K(A)`.

## Main results

* `CochainComplex.isKInjective_mapHomologicalComplex`: a functor whose left adjoint preserves
  acyclic complexes preserves K-injective complexes.
* `CochainComplex.isKInjective_mapHomologicalComplex_of_exact`: this holds if the left adjoint is
  exact.
* `DCAG.Injectives.KInjectiveProduct.product_mathlib_isKInjective`: a product of K-injective
  complexes is K-injective.
* `DCAG.Injectives.KInjectiveProduct.product_repr_derived`: it is their product in `D(A)`.

## References

* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 0BK6](https://stacks.math.columbia.edu/tag/0BK6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]

/-- The adjunction `F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c` that an adjunction
`F ⊣ G` of additive functors induces degreewise. -/
noncomputable def Adjunction.mapHomologicalComplex
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (adj : F ⊣ G)
    {ι : Type*} (c : ComplexShape ι) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
    { unit := NatTrans.mapHomologicalComplex adj.unit c
      counit := NatTrans.mapHomologicalComplex adj.counit c
      left_triangle := by ext X i; simp
      right_triangle := by ext X i; simp }

end CategoryTheory

namespace HomologicalComplex

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]

/-- An exact functor preserves acyclic complexes. -/
theorem Acyclic.map (v : B ⥤ A) [v.Additive] [PreservesFiniteLimits v]
    [PreservesFiniteColimits v] {ι : Type*} {c : ComplexShape ι} {M : HomologicalComplex B c}
    (hM : M.Acyclic) : ((v.mapHomologicalComplex c).obj M).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff]
  exact ((HomologicalComplex.exactAt_iff _ n).1 (hM n)).map v

end HomologicalComplex

namespace CochainComplex

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]

/-- Let `v ⊣ u` be an adjunction of additive functors between abelian categories. If `v` preserves
acyclic complexes, then `u` preserves K-injective complexes. -/
theorem isKInjective_mapHomologicalComplex
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive] (adj : v ⊣ u)
    (hv : ∀ M : CochainComplex B ℤ, M.Acyclic →
      HomologicalComplex.Acyclic ((v.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((u.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
  refine ⟨fun {M} f hM ↦ ?_⟩
  let c := ComplexShape.up ℤ
  let adj' := adj.mapHomologicalComplex c
  have hg : (HomotopyCategory.quotient A c).map ((adj'.homEquiv M I).symm f) = 0 :=
    (HomotopyCategory.quotient_map_eq_zero_iff _).2
      (CochainComplex.IsKInjective.nonempty_homotopy_zero _ (hv M hM))
  have key : (HomotopyCategory.quotient B c).map
      ((u.mapHomologicalComplex c).map ((adj'.homEquiv M I).symm f)) = 0 := by
    have h := (u.mapHomotopyCategoryFactors c).hom.naturality ((adj'.homEquiv M I).symm f)
    simp only [Functor.comp_map, hg, Functor.map_zero, zero_comp] at h
    exact (cancel_epi ((u.mapHomotopyCategoryFactors c).hom.app _)).1 (h.symm.trans comp_zero.symm)
  rw [← HomotopyCategory.quotient_map_eq_zero_iff, ← (adj'.homEquiv M I).apply_symm_apply f,
    adj'.homEquiv_unit, Functor.map_comp, key, comp_zero]

/-- **Adjoints and K-injective complexes.** Let `v ⊣ u` be an adjunction of additive functors
between abelian categories. If `v` is exact, then `u` preserves K-injective complexes. -/
@[stacks 08BJ]
theorem isKInjective_mapHomologicalComplex_of_exact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive] (adj : v ⊣ u)
    [PreservesFiniteLimits v] [PreservesFiniteColimits v]
    (I : CochainComplex A ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((u.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  isKInjective_mapHomologicalComplex u v adj (fun _ hM ↦ hM.map v) I

end CochainComplex

namespace DCAG.Injectives.KInjectiveProduct

variable {C : Type*} [Category C] [Abelian C]

/-- The comparison `Hom(K, ∏ᶜ X) → ∏ₜ Hom(K, X t)` in the derived category that the projections of
the product of complexes induce. -/
noncomputable def derivedHomComparison [HasDerivedCategory C]
    {T : Type} (X : T → CochainComplex C ℤ) [HasProduct X] (K : CochainComplex C ℤ) :
    (DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (∏ᶜ X)) →
      (∀ t, DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (X t)) :=
  fun φ t ↦ φ ≫ DerivedCategory.Q.map (Pi.π X t)

/-- The term of degree `n` of a product of complexes is the product of the terms of degree `n`. -/
noncomputable def productEvalIsLimit {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X] (n : ℤ) :
    IsLimit (Fan.mk ((∏ᶜ X : CochainComplex C ℤ).X n)
      (fun t ↦ (Pi.π X t).f n)) := by
  haveI hl : ∀ i : ℤ,
      HasLimit (Discrete.functor X ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) i) :=
    fun i ↦ hasLimit_of_iso (F := Discrete.functor (fun t ↦ (X t).X i))
      (Discrete.natIso (fun ⟨t⟩ ↦ Iso.refl _))
  let α : Discrete.functor X ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) n
      ≅ Discrete.functor (fun t ↦ (X t).X n) := Discrete.natIso (fun ⟨t⟩ ↦ Iso.refl _)
  refine ((IsLimit.postcomposeHomEquiv α _).symm
    (isLimitOfPreserves _ (limit.isLimit (Discrete.functor X)))).ofIsoLimit
      (Cone.ext (Iso.refl _) ?_)
  rintro ⟨t⟩
  simp [α]

/-- The term of degree `n` of a product of complexes is isomorphic to the product of the terms of
degree `n`. -/
theorem productComplex_degreewise {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X] (n : ℤ) :
    Nonempty ((∏ᶜ X : CochainComplex C ℤ).X n ≅ ∏ᶜ (fun t ↦ (X t).X n)) :=
  ⟨(productEvalIsLimit X n).conePointUniqueUpToIso (limit.isLimit _)⟩

/-- A morphism of complexes to a product is null-homotopic if its composites with the projections
are so. -/
theorem product_homotopyZero_of_componentwise {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X]
    {M : CochainComplex C ℤ} (g : M ⟶ (∏ᶜ X : CochainComplex C ℤ))
    (H : ∀ t, Homotopy (g ≫ Pi.π X t) 0) : Nonempty (Homotopy g 0) := by
  let h (i j : ℤ) : M.X i ⟶ (∏ᶜ X : CochainComplex C ℤ).X j :=
    (productEvalIsLimit X j).lift (Fan.mk (M.X i) fun t ↦ (H t).hom i j)
  have key (i j : ℤ) (t : T) : h i j ≫ (Pi.π X t).f j = (H t).hom i j :=
    (productEvalIsLimit X j).fac (Fan.mk (M.X i) fun t ↦ (H t).hom i j) ⟨t⟩
  refine ⟨{ hom := h, zero := fun i j hij ↦ ?_, comm := fun i ↦ ?_ }⟩
  · refine (productEvalIsLimit X j).hom_ext fun ⟨t⟩ ↦ ?_
    exact (key i j t).trans (((H t).zero i j hij).trans zero_comp.symm)
  · refine (productEvalIsLimit X i).hom_ext fun ⟨t⟩ ↦ ?_
    have h' := (H t).comm i
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero] at h'
    simp only [Fan.mk_pt, Fan.mk_π_app, Preadditive.add_comp, ← dNext_comp_right,
      ← prevD_comp_right, key, HomologicalComplex.zero_f, add_zero, h']

/-- A product of K-injective complexes is K-injective. -/
theorem product_mathlib_isKInjective {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X]
    (hX : ∀ t, (X t).IsKInjective) : (∏ᶜ X : CochainComplex C ℤ).IsKInjective :=
  ⟨fun f hM ↦ product_homotopyZero_of_componentwise X f
    fun t ↦ (hX t).homotopyZero (f ≫ Pi.π X t) hM⟩

/-- Two morphisms in `K(A)` to a product of complexes are equal if their composites with the
projections are. -/
lemma quotient_map_eq_of_forall_comp_π {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X] {K : CochainComplex C ℤ}
    (g h : K ⟶ ∏ᶜ X)
    (H : ∀ t, (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (g ≫ Pi.π X t) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (h ≫ Pi.π X t)) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map h := by
  rw [← sub_eq_zero, ← Functor.map_sub, HomotopyCategory.quotient_map_eq_zero_iff]
  refine product_homotopyZero_of_componentwise X _ fun t ↦
    ((HomotopyCategory.quotient_map_eq_zero_iff _).1 ?_).some
  rw [Preadditive.sub_comp, Functor.map_sub, H, sub_self]

/-- A product of complexes, with its projections, is their product in the homotopy category. -/
noncomputable def productHomotopyIsLimit {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X] :
    IsLimit (Fan.mk ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (∏ᶜ X))
      (fun t ↦ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Pi.π X t))) := by
  classical
  set q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  refine Fan.IsLimit.mk _
    (fun s ↦ q.map (Pi.lift (fun t ↦
      ((Quot.exists_rep (s.proj t)).choose : s.pt.as ⟶ X t)))) ?_ ?_
  · intro s t
    change q.map _ ≫ q.map (Pi.π X t) = s.proj t
    rw [← q.map_comp, Pi.lift_comp_π]
    exact (Quot.exists_rep (s.proj t)).choose_spec
  · intro s m hm
    obtain ⟨h, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective
      (X := s.pt.as) (Y := ∏ᶜ X) m
    refine quotient_map_eq_of_forall_comp_π X _ _ fun t ↦ ?_
    rw [Pi.lift_comp_π, Functor.map_comp]
    exact (hm t).trans (Quot.exists_rep (s.proj t)).choose_spec.symm

/-- Morphisms in `K(A)` to a product of complexes are families of morphisms. -/
private lemma bijective_comp_quotient_map_π {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X] (K : CochainComplex C ℤ) :
    Function.Bijective fun (g : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K ⟶
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (∏ᶜ X)) (t : T) ↦
      g ≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Pi.π X t) := by
  have hl := productHomotopyIsLimit X
  refine ⟨fun g₁ g₂ h ↦ hl.hom_ext fun ⟨t⟩ ↦ congrFun h t, fun f ↦ ?_⟩
  exact ⟨hl.lift (Fan.mk _ f), funext fun t ↦ hl.fac (Fan.mk _ f) ⟨t⟩⟩

/-- **Products of K-injective complexes.** A product of K-injective complexes, formed degreewise, is
their product in the derived category. -/
@[stacks 0BK6]
theorem product_repr_derived [HasDerivedCategory C]
    {T : Type} (X : T → CochainComplex C ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X]
    (hX : ∀ t, (X t).IsKInjective) (K : CochainComplex C ℤ) :
    Function.Bijective (derivedHomComparison X K) := by
  let e (L : CochainComplex C ℤ) (hL : L.IsKInjective) :=
    (Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) L)).trans
      (Iso.homCongr ((DerivedCategory.quotientCompQhIso C).app K)
        ((DerivedCategory.quotientCompQhIso C).app L))
  refine (Function.Bijective.of_comp_iff _
    (e _ (product_mathlib_isKInjective X hX)).bijective).1 ?_
  convert (Function.Bijective.piMap fun t ↦ (e (X t) (hX t)).bijective).comp
    (bijective_comp_quotient_map_π X K) using 1
  funext g t
  simp only [Function.comp_apply, derivedHomComparison, e, Equiv.trans_apply,
    Equiv.ofBijective_apply, Iso.homCongr_apply, Iso.app_hom, Iso.app_inv, Pi.map_apply,
    Functor.map_comp, Category.assoc]
  rw [← DerivedCategory.quotientCompQhIso_hom_naturality (Pi.π X t)]

/-- A product of K-injective complexes, with its projections, is their product in the derived
category. -/
noncomputable def productDerivedIsLimit [HasDerivedCategory C] {T : Type}
    (X : T → CochainComplex C ℤ) [∀ n : ℤ, HasProduct fun t ↦ (X t).X n] [HasProduct X]
    (hX : ∀ t, (X t).IsKInjective) :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (∏ᶜ X)) fun t ↦ DerivedCategory.Q.map (Pi.π X t)) :=
  have h (Z : DerivedCategory C) : Function.Bijective
      fun (φ : Z ⟶ DerivedCategory.Q.obj (∏ᶜ X)) t ↦ φ ≫ DerivedCategory.Q.map (Pi.π X t) := by
    let e := DerivedCategory.Q.objObjPreimageIso Z
    have H := product_repr_derived X hX (DerivedCategory.Q.objPreimage Z)
    refine ⟨fun φ ψ hφ ↦ (cancel_epi e.hom).1 (H.1 (funext fun t ↦ ?_)), fun g ↦ ?_⟩
    · simpa [derivedHomComparison] using congrFun hφ t
    · obtain ⟨φ, hφ⟩ := H.2 fun t ↦ e.hom ≫ g t
      exact ⟨e.inv ≫ φ, funext fun t ↦
        (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 (congrFun hφ t))⟩
  Fan.IsLimit.mk _ (fun s ↦ ((h s.pt).2 s.proj).choose)
    (fun s t ↦ congrFun ((h s.pt).2 s.proj).choose_spec t)
    fun s m hm ↦ (h s.pt).1 ((funext hm).trans ((h s.pt).2 s.proj).choose_spec.symm)

end DCAG.Injectives.KInjectiveProduct
