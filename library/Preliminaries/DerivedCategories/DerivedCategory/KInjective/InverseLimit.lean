/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/InverseLimit.lean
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
# Limits of inverse systems of K-injective complexes

The limit of an inverse system of K-injective complexes whose transition maps are split epimorphisms
in each degree is K-injective.

## Main results

* `acyclic_shiftFunctor`: a shift of an acyclic complex is acyclic.
* `isKInjective_limit_of_inverseSystem`: the limit of the inverse system is K-injective.

## References

* [Stacks Project, Tag 070L](https://stacks.math.columbia.edu/tag/070L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

variable {A : Type*} [Category A] [Abelian A]

open CochainComplex.HomComplex

/-- A shift of an acyclic complex is acyclic. -/
lemma acyclic_shiftFunctor (M : CochainComplex A ℤ) (hM : M.Acyclic) (a : ℤ) :
    ((shiftFunctor (CochainComplex A ℤ) a).obj M).Acyclic := fun i ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hM (i + a)).isZero_homology.of_iso
    ((CochainComplex.ShiftSequence.shiftIso A a i (i + a) (add_comm a i)).app M)

/-- Let `p : I ⟶ J` be a morphism of K-injective complexes that is a split epimorphism in each
degree, and let `M` be acyclic. A cochain with boundary `f ≫ p` lifts along `p` to a cochain with
boundary `f : M ⟶ I`. -/
private lemma exists_cochain_lift {M I J : CochainComplex A ℤ} (hM : M.Acyclic) [I.IsKInjective]
    [J.IsKInjective] (p : I ⟶ J) (hp : ∀ m, IsSplitEpi (p.f m)) (f : M ⟶ I)
    (z : Cochain M J (-1)) (hz : δ (-1) 0 z = Cochain.ofHom (f ≫ p)) :
    ∃ y : Cochain M I (-1), δ (-1) 0 y = Cochain.ofHom f ∧
      y.comp (Cochain.ofHom p) (add_zero _) = z := by
  obtain ⟨y, hy⟩ :=
    CochainComplex.IsKInjective.eq_δ_of_cocycle (Cocycle.ofHom f) hM (-1) (by simp)
  have hc : δ (-1) 0 (z - y.comp (Cochain.ofHom p) (add_zero _)) = 0 := by
    rw [δ_sub, hz, δ_comp_ofHom, hy]
    simp
  obtain ⟨w, hw⟩ :=
    CochainComplex.IsKInjective.eq_δ_of_cocycle (Cocycle.mk _ 0 (by simp) hc) hM (-2) (by simp)
  let w' : Cochain M I (-2) := .mk fun i j hij ↦ w.v i j hij ≫ section_ (p.f j)
  have hw' : w'.comp (Cochain.ofHom p) (add_zero _) = w := by
    ext i j hij
    simp [w']
  refine ⟨y + δ (-2) (-1) w', by rw [δ_add, hy, δ_δ, add_zero]; simp, ?_⟩
  rw [Cochain.add_comp, ← δ_comp_ofHom, hw', hw]
  simp

/-- Morphisms from an acyclic complex to an inverse system as in
`isKInjective_limit_of_inverseSystem` are boundaries of cochains that are compatible with the
transition maps. -/
private lemma exists_compatible_cochains (F : ℕᵒᵖ ⥤ CochainComplex A ℤ)
    (hF : ∀ n : ℕ, (F.obj (op n)).IsKInjective)
    (hs : ∀ (n : ℕ) (m : ℤ), IsSplitEpi ((F.map (homOfLE (Nat.le_succ n)).op).f m))
    {M : CochainComplex A ℤ} (hM : M.Acyclic) (f : ∀ n : ℕ, M ⟶ F.obj (op n))
    (hf : ∀ n, f (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op = f n) :
    ∃ z : ∀ n, { z : Cochain M (F.obj (op n)) (-1) // δ (-1) 0 z = Cochain.ofHom (f n) },
      ∀ n, (z (n + 1)).1.comp (Cochain.ofHom (F.map (homOfLE (Nat.le_succ n)).op)) (add_zero _) =
        (z n).1 := by
  obtain ⟨z₀, h₀⟩ :=
    CochainComplex.IsKInjective.eq_δ_of_cocycle (Cocycle.ofHom (f 0)) hM (-1) (by simp)
  have step (n : ℕ)
      (z : { z : Cochain M (F.obj (op n)) (-1) // δ (-1) 0 z = Cochain.ofHom (f n) }) :
      ∃ y : { y : Cochain M (F.obj (op (n + 1))) (-1) // δ (-1) 0 y = Cochain.ofHom (f (n + 1)) },
        y.1.comp (Cochain.ofHom (F.map (homOfLE (Nat.le_succ n)).op)) (add_zero _) = z.1 := by
    obtain ⟨y, hy, h⟩ := exists_cochain_lift hM _ (hs n) (f (n + 1)) z.1 (by rw [z.2, hf])
    exact ⟨⟨y, hy⟩, h⟩
  choose next h using step
  exact ⟨fun n ↦ Nat.rec ⟨z₀, h₀⟩ next n, fun n ↦ h n _⟩

/-- The null-homotopy of `f` that a cochain with boundary `f` defines, as a morphism from the cone
of the identity. -/
private noncomputable def coneDesc {M I : CochainComplex A ℤ} (f : M ⟶ I)
    (z : { z : Cochain M I (-1) // δ (-1) 0 z = Cochain.ofHom f }) : homotopyCofiber (𝟙 M) ⟶ I :=
  homotopyCofiber.desc (𝟙 M) f
    ((Cochain.equivHomotopy (𝟙 M ≫ f) 0).symm ⟨z.1, by simp [z.2]⟩)

/-- The morphisms `coneDesc` are natural in the target. -/
private lemma coneDesc_comp {M I J : CochainComplex A ℤ} {f : M ⟶ I} {g : M ⟶ J} (p : I ⟶ J)
    (hp : f ≫ p = g) (z : { z : Cochain M I (-1) // δ (-1) 0 z = Cochain.ofHom f })
    (y : { y : Cochain M J (-1) // δ (-1) 0 y = Cochain.ofHom g })
    (h : z.1.comp (Cochain.ofHom p) (add_zero _) = y.1) : coneDesc f z ≫ p = coneDesc g y := by
  ext j
  have hz := Cochain.congr_v h (j + 1) j (by lia)
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at hz
  apply homotopyCofiber.ext_from_X (𝟙 M) (j + 1) j (by simp)
  · simp only [coneDesc, HomologicalComplex.comp_f, ← Category.assoc, homotopyCofiber.inlX_desc_f]
    simpa [Cochain.equivHomotopy] using hz
  · simp only [coneDesc, HomologicalComplex.comp_f, ← Category.assoc, homotopyCofiber.inrX_desc_f]
    rw [← HomologicalComplex.comp_f, hp]

/-- **The limit of an inverse system of K-injective complexes.** Let `F` be an inverse system,
indexed by the natural numbers, of K-injective complexes over an abelian category, whose transition
maps are split epimorphisms in each degree. If the limit exists, it is K-injective. -/
@[stacks 070L]
theorem isKInjective_limit_of_inverseSystem
    (F : ℕᵒᵖ ⥤ CochainComplex A ℤ) [HasLimit F]
    (hKInj : ∀ n : ℕ, (F.obj (op n)).IsKInjective)
    (hSplit : ∀ (n : ℕ) (m : ℤ),
      IsSplitEpi ((F.map (homOfLE (Nat.le_succ n)).op).f m)) :
    (limit F).IsKInjective := by
  refine ⟨fun {M} f hM ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_compatible_cochains F hKInj hSplit hM
    (fun n ↦ f ≫ limit.π F (op n)) (fun n ↦ by simp)
  let c : Cone F := ⟨homotopyCofiber (𝟙 M), NatTrans.ofOpSequence (fun n ↦ coneDesc _ (z n))
    (fun n ↦ (Category.id_comp _).trans (coneDesc_comp _ (by simp) _ _ (hz n)).symm)⟩
  have hc : homotopyCofiber.inr (𝟙 M) ≫ limit.lift F c = f := by
    refine limit.hom_ext fun ⟨n⟩ ↦ ?_
    rw [Category.assoc, limit.lift_π]
    exact homotopyCofiber.inr_desc _ _ _
  have H := (homotopyCofiber.inrCompHomotopy (𝟙 M) fun j ↦ ⟨j - 1, by simp⟩).compRight
    (limit.lift F c)
  rw [Category.id_comp, hc, zero_comp] at H
  exact ⟨H⟩
