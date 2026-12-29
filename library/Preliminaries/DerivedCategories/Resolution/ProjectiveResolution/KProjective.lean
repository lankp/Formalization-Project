/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/ProjectiveResolution/KProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove

/-!
# Morphisms out of K-projective complexes

Let `P` be a K-projective complex.

## Main results

* `CochainComplex.IsKProjective.exists_lift_of_quasiIso`: a morphism `P ⟶ K` lifts along a
  quasi-isomorphism `L ⟶ K` up to homotopy, and strictly if the terms of `P` are projective and
  `L ⟶ K` is an epimorphism in each degree.
* `CochainComplex.IsKProjective.Q_map_surjective`: every morphism from `P` in the derived category
  comes from a morphism of complexes.
* `CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE`: every morphism `P ⟶ K` in
  `K(A)` or `D(A)` is zero if `P` is zero below degree `n` and `K` has no cohomology above some
  `m < n`.
* `bijective_postcomp_quotient_map`: a quasi-isomorphism `L ⟶ K` induces a bijection
  `Hom(P, L) → Hom(P, K)` in the homotopy category.

## References

* [Stacks Project, Tag 05TF](https://stacks.math.columbia.edu/tag/05TF)
* [Stacks Project, Tag 0648](https://stacks.math.columbia.edu/tag/0648)
* [Stacks Project, Tag 0649](https://stacks.math.columbia.edu/tag/0649)
* [Stacks Project, Tag 064A](https://stacks.math.columbia.edu/tag/064A)
* [Stacks Project, Tag 064B](https://stacks.math.columbia.edu/tag/064B)
* [Stacks Project, Tag 064D](https://stacks.math.columbia.edu/tag/064D)
-/

section

@[expose] public section

universe w v u u' v'

open CategoryTheory

section Homotopy

/-- Correcting a factorization by a null homotopic map. If `h` is a homotopy from `β ≫ α` to `γ`
and the family `hom` of morphisms `P.X i ⟶ L.X j` factors the components of `h` through `α`, i.e.
`hom i j ≫ α.f j = h.hom i j`, then subtracting the null homotopic map of `hom` from `β` turns
the homotopy into an equality: `(β - nullHomotopicMap hom) ≫ α = γ`.

Indeed postcomposition with `α` takes the null homotopic map of `hom` to the null homotopic map
of `fun i j => hom i j ≫ α.f j`, which is that of `h.hom` by hypothesis, hence is `β ≫ α - γ`
because a homotopy exhibits the difference of the two maps it connects as a null homotopic map. -/
private lemma sub_nullHomotopicMap_comp_eq {ι : Type*} {V : Type u} [Category.{v} V]
    [Preadditive V] {c : ComplexShape ι} {P K L : HomologicalComplex V c} {α : L ⟶ K} {β : P ⟶ L}
    {γ : P ⟶ K} (h : Homotopy (β ≫ α) γ) (hom : ∀ i j, P.X i ⟶ L.X j)
    (hα : ∀ i j, hom i j ≫ α.f j = h.hom i j) :
    (β - Homotopy.nullHomotopicMap hom) ≫ α = γ := by
  rw [Preadditive.sub_comp, Homotopy.nullHomotopicMap_comp, funext₂ hα,
    ← Homotopy.sub_eq_nullHomotopicMap h, sub_sub_cancel]

/-- A homotopy can be removed from a factorization through a degreewise epimorphism when the
source has projective terms: if `α` is an epimorphism in every degree, every term of `P` is a
projective object and `β₀ ≫ α` is homotopic to `γ`, then `γ = β ≫ α` for some `β`. Each component
of the homotopy factors through `α` by projectivity, and subtracting the null homotopic map of
the family of factorizations from `β₀` gives such a `β`. -/
private lemma exists_comp_eq_of_homotopy {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V]
    {c : ComplexShape ι} {P K L : HomologicalComplex V c} [∀ n, Projective (P.X n)] {α : L ⟶ K}
    [∀ n, Epi (α.f n)] {β₀ : P ⟶ L} {γ : P ⟶ K} (h : Homotopy (β₀ ≫ α) γ) :
    ∃ β : P ⟶ L, β ≫ α = γ :=
  ⟨β₀ - Homotopy.nullHomotopicMap fun i j => Projective.factorThru (h.hom i j) (α.f j),
    sub_nullHomotopicMap_comp_eq h _ fun _ _ => Projective.factorThru_comp _ _⟩

end Homotopy

section KProjective

/-- The image in the homotopy category of a K-projective cochain complex is colocal for the
quasi-isomorphisms: postcomposition with a quasi-isomorphism of `K(A)` is bijective on morphisms
out of it. This is K-projectivity, read as left orthogonality to the acyclic complexes, through
the identification of the quasi-isomorphisms with the class of morphisms attached to the
triangulated subcategory of acyclic complexes. -/
private lemma isColocal_quasiIso {A : Type u} [Category.{v} A] [Abelian A]
    (P : CochainComplex A ℤ) [P.IsKProjective] :
    (HomotopyCategory.quasiIso A (.up ℤ)).isColocal
      ((HomotopyCategory.quotient A (.up ℤ)).obj P) := by
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic, ObjectProperty.isColocal_trW]
  exact CochainComplex.IsKProjective.leftOrthogonal P

/-- **Remark [Stacks 0648]** for a K-projective complex, the dual of [Stacks 05TF]. If `P` is a
K-projective cochain complex and `α : L ⟶ K` is a quasi-isomorphism, then postcomposition with
the image of `α` in the homotopy category is a bijection
`Hom_{K(A)}(P, L) → Hom_{K(A)}(P, K)`.

Its surjectivity is the first assertion of [Stacks 0649] and its injectivity is
[Stacks 064A]. -/
@[stacks 0648]
lemma bijective_postcomp_quotient_map {A : Type u} [Category.{v} A] [Abelian A]
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] :
    Function.Bijective (fun β : (HomotopyCategory.quotient A (.up ℤ)).obj P ⟶
        (HomotopyCategory.quotient A (.up ℤ)).obj L ↦
      β ≫ (HomotopyCategory.quotient A (.up ℤ)).map α) :=
  isColocal_quasiIso P _ <| (HomotopyCategory.quotient_map_mem_quasiIso_iff α).2 <|
    (HomologicalComplex.mem_quasiIso_iff α).2 inferInstance

/-- The first assertion of [Stacks 0649]: a morphism `γ : P ⟶ K` out of a K-projective complex
factors, up to homotopy, through any quasi-isomorphism `α : L ⟶ K`. -/
private lemma exists_nonempty_homotopy_comp {A : Type u} [Category.{v} A] [Abelian A]
    {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α] (γ : P ⟶ K) :
    ∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ) := by
  obtain ⟨β, hβ⟩ := (bijective_postcomp_quotient_map α).surjective
    ((HomotopyCategory.quotient A (.up ℤ)).map γ)
  obtain ⟨β, rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ <|
    by rw [CategoryTheory.Functor.map_comp]; exact hβ⟩⟩

/-- **Stacks 0649.** Let `A` be an abelian category, let `α : L ⟶ K` be a quasi-isomorphism of
cochain complexes in `A` and let `P` be a K-projective cochain complex — for instance one which
is bounded above and consists of projective objects, by
`CochainComplex.isKProjective_of_projective`. Then, given `γ : P ⟶ K`:
(1) there is a `β : P ⟶ L` with `β ≫ α` homotopic to `γ`, and
(2) if the terms of `P` are projective and `α` is epimorphic in every degree, there is a
`β : P ⟶ L` with `β ≫ α = γ`. -/
@[stacks 0649]
public theorem CochainComplex.IsKProjective.exists_lift_of_quasiIso {A : Type u} [Category.{v} A]
    [Abelian A] {P K L : CochainComplex A ℤ} [P.IsKProjective] (α : L ⟶ K) [QuasiIso α]
    (γ : P ⟶ K) :
    (∃ β : P ⟶ L, Nonempty (Homotopy (β ≫ α) γ)) ∧
      ((∀ n : ℤ, Projective (P.X n)) → (∀ n : ℤ, Epi (α.f n)) → ∃ β : P ⟶ L, β ≫ α = γ) :=
  ⟨exists_nonempty_homotopy_comp α γ, fun _ _ =>
    have ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
    exists_comp_eq_of_homotopy h⟩

end KProjective

section Vanishing

/-- A morphism of cochain complexes from a complex concentrated in degrees `≥ n` to a complex
concentrated in degrees `≤ m` is zero as soon as `m < n`: in every degree `i`, one of the two
objects `P^i` and `L^i` is zero. -/
private lemma hom_eq_zero_of_isStrictlyGE_of_isStrictlyLE {A : Type u} [Category.{v} A]
    [Abelian A] (P L : CochainComplex A ℤ) (n m : ℤ) (hmn : m < n) [P.IsStrictlyGE n]
    [L.IsStrictlyLE m] (f : P ⟶ L) : f = 0 := by
  ext i
  rcases lt_or_ge i n with hi | hi
  · exact (P.isZero_of_isStrictlyGE n i hi).eq_of_src _ _
  · exact (L.isZero_of_isStrictlyLE m i (by omega)).eq_of_tgt _ _

/-- If `P` is K-projective, every morphism `Q P ⟶ Q L` in the derived category is the image of a
morphism of cochain complexes `P ⟶ L`. This is [Stacks 064B]
(`CochainComplex.IsKProjective.Qh_map_bijective`), stated along `DerivedCategory.Q` on cochain
complexes rather than along `DerivedCategory.Qh` on the homotopy category. -/
theorem CochainComplex.IsKProjective.Q_map_surjective {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (P L : CochainComplex A ℤ) [P.IsKProjective] :
    Function.Surjective (DerivedCategory.Q.map : (P ⟶ L) → _) := by
  intro g
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L)).surjective
    ((DerivedCategory.quotientCompQhIso A).hom.app P ≫ g ≫
      (DerivedCategory.quotientCompQhIso A).inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective β
  refine ⟨φ, ?_⟩
  have h := DerivedCategory.quotientCompQhIso_hom_naturality (C := A) φ
  rw [hβ] at h
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at h
  exact ((cancel_epi ((DerivedCategory.quotientCompQhIso A).hom.app P)).1 h).symm

/-- The vanishing in the derived category for a target which is *strictly* `≤ m`: such a target
receives no nonzero morphism from `P` even at the level of complexes. -/
private lemma hom_Q_eq_zero_of_isStrictlyLE {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (P L : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n)
    [P.IsStrictlyGE n] [L.IsStrictlyLE m]
    (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) : g = 0 := by
  obtain ⟨φ, rfl⟩ := CochainComplex.IsKProjective.Q_map_surjective P L g
  rw [hom_eq_zero_of_isStrictlyGE_of_isStrictlyLE P L n m hmn φ,
    CategoryTheory.Functor.map_zero]

/-- The vanishing in the derived category, for a target with no cohomology above `m`: the
canonical map `τ_{≤ m} K ⟶ K` is a quasi-isomorphism, hence invertible in `D(A)`. -/
private lemma hom_Q_eq_zero {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (P K : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n) [P.IsStrictlyGE n]
    [K.IsLE m] (g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj K) : g = 0 := by
  have h : g ≫ inv (DerivedCategory.Q.map (K.ιTruncLE m)) = 0 :=
    hom_Q_eq_zero_of_isStrictlyLE P (K.truncLE m) n m hmn _
  rw [← cancel_mono (inv (DerivedCategory.Q.map (K.ιTruncLE m))), h, Limits.zero_comp]

/-- The vanishing in the homotopy category: a morphism dying in `D(A)` dies in `K(A)`, because
`Qh` is injective on morphisms out of the K-projective complex `P` ([Stacks 064B]). -/
private lemma quotient_hom_eq_zero {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (P K : CochainComplex A ℤ) [P.IsKProjective] (n m : ℤ) (hmn : m < n)
    [P.IsStrictlyGE n] [K.IsLE m]
    (f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) : f = 0 := by
  refine (CochainComplex.IsKProjective.Qh_map_bijective P _).injective ?_
  have h := hom_Q_eq_zero P K n m hmn ((DerivedCategory.quotientCompQhIso A).inv.app P ≫
    DerivedCategory.Qh.map f ≫ (DerivedCategory.quotientCompQhIso A).hom.app K)
  rw [CategoryTheory.Functor.map_zero,
    ← cancel_epi ((DerivedCategory.quotientCompQhIso A).inv.app P),
    ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app K)]
  simp [h]

/-- **Stacks 064D.** Let `A` be an abelian category, let `P` be a K-projective cochain complex of
`A` with `P^i = 0` for `i < n` — for instance a bounded complex of projective objects with that
property, by `CochainComplex.isKProjective_of_projective` — and let `K` be a cochain complex with
`H^i(K) = 0` for `i > m`, where `m < n`. Then `Mor_{K(A)}(P, K) = Mor_{D(A)}(P, K) = 0`: every
morphism from `P` to `K` in the homotopy category, and every morphism from `P` to `K` in the
derived category, is zero. -/
@[stacks 064D]
public theorem CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE {A : Type u}
    [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] (P K : CochainComplex A ℤ)
    [P.IsKProjective] (n : ℤ) [P.IsStrictlyGE n] (m : ℤ) (hmn : m < n) [K.IsLE m] :
    (∀ f : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj P ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, f = 0) ∧
      (∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj K, f = 0) :=
  ⟨fun f ↦ quotient_hom_eq_zero P K n m hmn f, fun f ↦ hom_Q_eq_zero P K n m hmn f⟩

end Vanishing

end

end
