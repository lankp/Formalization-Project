/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/DegreewiseSplit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus

import Preliminaries.Tags.StacksAttribute

/-!
# Cones and termwise split sequences

Let `𝒜` be an additive category, let `Comp(𝒜) = CochainComplex 𝒜 ℤ` be the category of
`ℤ`-indexed cochain complexes of `𝒜` and let `K(𝒜) = HomotopyCategory 𝒜 (ComplexShape.up ℤ)` be
its homotopy category. There are two ways of attaching a triangle of `K(𝒜)` to data in `Comp(𝒜)`:

* from a morphism `φ : K ⟶ L`, the *cone triangle*
  `K ⟶ L ⟶ C(φ) --(-p)--> K⟦1⟧`, where `C(φ)ⁿ = Kⁿ⁺¹ ⊕ Lⁿ` is the mapping cone
  (`CochainComplex.mappingCone.triangle`);
* from a *termwise split short exact sequence* `S : A --α--> B --β--> C`, that is a short complex
  of complexes together with a splitting `σ n` of each of its degreewise evaluations, the
  triangle `A ⟶ B ⟶ C --δ--> A⟦1⟧` with `δⁿ = πⁿ⁺¹ ∘ d_Bⁿ ∘ sⁿ`
  (`CochainComplex.triangleOfDegreewiseSplit`).

This file compares the two constructions and proves replacement lemmas for morphisms of
complexes.

Two *replacement* lemmas say that a morphism of complexes may always be improved, up to homotopy
equivalence, to a termwise split injection or surjection: every `α : K ⟶ L` factors as
`α = α' ≫ π` with `α'` termwise split injective and `π` admitting a section which is a homotopy
inverse, and dually as `α = i ≫ α'` with `α'` termwise split surjective and `i` admitting a
retraction which is a homotopy inverse. The witnesses are `L ⊞ C(𝟙 K)` and `K ⊞ C(𝟙 L)⟦-1⟧`,
whose second summands are contractible, so the vanishing bounds of `K` and `L` are inherited and
bounded below, bounded above and bounded complexes stay in their class. Iterating the first
lemma replaces a whole sequence of composable morphisms by a sequence of termwise split
injections.

The *comparison* is exact, in both directions and over the identity in the outer positions. The
rotation of a cone triangle **is** the triangle of a termwise split sequence, namely of
`0 → L → C(φ) → K⟦1⟧ → 0` split by the biproduct decomposition of the cone, whose connecting
morphism is `-φ⟦1⟧` on the nose; conversely the inverse rotation of the triangle of a termwise
split sequence is the cone triangle of its own first map, and the cone triangle of the first map
`α` of a termwise split sequence is isomorphic in `K(𝒜)` to the triangle of that sequence, by an
isomorphism which is the identity on `A` and on `B` and whose third component is the canonical
map `C(α) ⟶ C` given by the projection onto `Bⁿ` followed by `βⁿ`. Every cone triangle is
therefore, over the identity of its first object, the triangle of a termwise split sequence.

Finally two lemmas about morphisms rather than triangles: a morphism of cone triangles in `K(𝒜)`
which is invertible in two positions is invertible in the third, and a composition of two
morphisms of `K(𝒜)` through the middle term of a termwise split sequence vanishes as soon as it
vanishes on both sides of the splitting.

## Implementation notes

Additivity of `𝒜` is spelled out in the form each statement uses: `Preadditive 𝒜` alone where
only homotopies and connecting morphisms occur, together with `HasBinaryBiproducts 𝒜` where cones
are built, and with `HasZeroObject 𝒜` in addition where the pretriangulated structure of `K(𝒜)`
is used.

"Termwise split injection" and "termwise split surjection" in the sense of [Stacks, Tag 014G]
(each component is isomorphic to the inclusion of, resp. the projection onto, a direct summand)
are `HomologicalComplex.Hom.IsDegreewiseSummandInclusion` and
`HomologicalComplex.Hom.IsDegreewiseSummandProjection`. The statements below mostly use the
weaker predicates `HomologicalComplex.Hom.IsDegreewiseSplitMono` and
`HomologicalComplex.Hom.IsDegreewiseSplitEpi` (each component is a split monomorphism, resp.
epimorphism), which agree with the Stacks notions when idempotents split, e.g. in an abelian
category, but are strictly weaker in a general additive category: there a split monomorphism
need not have a complementary summand. In particular the factorization lemmas below conclude
only that the improved morphism is degreewise split mono, resp. epi.

"Is a homotopy equivalence" is either Mathlib's morphism property
`HomologicalComplex.homotopyEquivalences` or, for a morphism of `K(𝒜)`, invertibility, the two
readings agreeing by `HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences`.

The vanishing bounds of the two factorizations are stated degree by degree, the shift by one
degree coming from the term of the cone in degree `n` involving a term of the original complex in
degree `n ± 1`; they imply the statements about bounded below and bounded above complexes by
`CochainComplex.isStrictlyGE_of_ge` and `CochainComplex.isStrictlyLE_of_le`.

Signs. `CochainComplex.mappingCone.triangle φ` has third map the one induced by `-fst φ`, and
`Pretriangulated.Triangle.invRotate` produces a first map carrying a sign of its own; the
statements below use both of Mathlib's conventions unchanged, so that the comparisons are the
identity on the outer objects.

## References

* [Stacks, Tag 013N], [Stacks, Tag 0642], [Stacks, Tag 014M] (the replacement lemmas)
* [Stacks, Tag 014K], [Stacks, Tag 086L] (morphisms of cone triangles)
* [Stacks, Tag 014L], [Stacks, Tag 014N], [Stacks, Tag 014O] (the comparison)
* [Stacks, Tag 011J] (the connecting morphism `δ`)
* [Stacks, Tag 014G] (termwise split injections and surjections)
* [Stacks, Definition 0104] (additive category)
-/

@[expose] public section

/-! ### Termwise split injections and surjections in the sense of Stacks -/

namespace CochainComplex

open CategoryTheory Limits

section Cofactorization

variable {A : Type*} [Category A] [Preadditive A]

/-- The mapping cone of `f : K ⟶ L` is strictly `≤ n` as soon as `K` is strictly `≤ n + 1`
and `L` is strictly `≤ n`; the dual of `CochainComplex.isStrictlyGE_mappingCone`. -/
public lemma isStrictlyLE_mappingCone {K L : CochainComplex A ℤ} (f : K ⟶ L)
    [HomologicalComplex.HasHomotopyCofiber f] (n₁ n₂ n : ℤ) [K.IsStrictlyLE n₁] [L.IsStrictlyLE n₂]
    (hn₁ : n₁ ≤ n + 1 := by lia) (hn₂ : n₂ ≤ n := by lia) :
    (mappingCone f).IsStrictlyLE n := by
  rw [isStrictlyLE_iff]
  intro i hi
  simp only [mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyLE n₁ _ (by lia), L.isZero_of_isStrictlyLE n₂ _ (by lia)⟩

end Cofactorization

end CochainComplex

-- The rotated cone triangle of `φ` is the triangle of the termwise split sequence
-- `0 → L → C(φ) → K[1] → 0`: Mathlib's comparison isomorphism is the identity in all three
-- positions, and its splitting is the biproduct decomposition `C(φ)ⁿ = Kⁿ⁺¹ ⊕ Lⁿ`.
add_to_stacks 014O "the rotated cone triangle is the triangle of a termwise split sequence"
  CochainComplex.mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit
add_to_stacks 014O "the degreewise splitting of that sequence"
  CochainComplex.mappingCone.triangleRotateShortComplexSplitting

namespace CochainComplex

open CategoryTheory Category Limits Pretriangulated HomologicalComplex
open CochainComplex.HomComplex

section Twist

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasBinaryBiproducts 𝒜]
  {A C : CochainComplex 𝒜 ℤ} (φ : C ⟶ A⟦(1 : ℤ)⟧)

/-- A family `u q : C^q ⟶ A^{q+1}` satisfying `u q ≫ d_A + d_C ≫ u (q+1) = 0` is exactly a
morphism of complexes `C^• ⟶ A^•⟦1⟧`, the shift contributing the sign. -/
public noncomputable def twistHom (u : ∀ q : ℤ, C.X q ⟶ A.X (q + 1))
    (hu : ∀ q : ℤ, u q ≫ A.d (q + 1) (q + 1 + 1) + C.d q (q + 1) ≫ u (q + 1) = 0) :
    C ⟶ A⟦(1 : ℤ)⟧ where
  f q := u q
  comm' q q' hqq' := by
    obtain rfl : q' = q + 1 := hqq'.symm
    rw [CochainComplex.shiftFunctor_obj_d']
    simp only [Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg]
    rw [neg_eq_iff_add_eq_zero]
    exact hu q

omit [HasBinaryBiproducts 𝒜] in
/-- The morphism `twistHom u hu` is `u` in every degree. -/
public lemma twistHom_f (u : ∀ q : ℤ, C.X q ⟶ A.X (q + 1))
    (hu : ∀ q : ℤ, u q ≫ A.d (q + 1) (q + 1 + 1) + C.d q (q + 1) ≫ u (q + 1) = 0) (q : ℤ) :
    (twistHom u hu).f q = u q := rfl

/-- The twist of `A^•` by `C^•` along a morphism `φ : C^• ⟶ A^•⟦1⟧`: the cochain complex whose
term in degree `n` is `Aⁿ ⊞ Cⁿ` and whose differential is `(a, x) ↦ (d a + φⁿ x, d x)`. It is
the shift by `-1` of the cone on `φ`. -/
public noncomputable abbrev twist : CochainComplex 𝒜 ℤ :=
  CochainComplex.of (fun n => A.X n ⊞ C.X n)
    (fun n => biprod.lift (biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ φ.f n)
      (biprod.snd ≫ C.d n (n + 1))) (fun n => by
        have h : φ.f n ≫ (A⟦(1 : ℤ)⟧).d n (n + 1) = C.d n (n + 1) ≫ φ.f (n + 1) := φ.comm _ _
        rw [CochainComplex.shiftFunctor_obj_d'] at h
        simp only [Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_neg] at h
        ext <;> simp [← h])

/-- The inclusion of `A^•` in the twist of `A^•` by `C^•` along `φ`. -/
public noncomputable abbrev twistι : A ⟶ twist φ where
  f _ := biprod.inl
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    ext <;> simp

/-- The projection of the twist of `A^•` by `C^•` along `φ` onto `C^•`. -/
public noncomputable abbrev twistπ : twist φ ⟶ C where
  f _ := biprod.snd
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    simp

public lemma twistι_comp_twistπ : twistι φ ≫ twistπ φ = 0 := by ext n; simp

/-- The degree-`n` term of the twist is the biproduct of the terms. -/
public lemma twist_X (n : ℤ) : (twist φ).X n = (A.X n ⊞ C.X n) := rfl

/-- The differential of the twist, in terms of the differentials of `A` and `C` and `φ`. -/
public lemma twist_d (n : ℤ) : (twist φ).d n (n + 1) =
    biprod.lift (biprod.fst ≫ A.d n (n + 1) + biprod.snd ≫ φ.f n)
      (biprod.snd ≫ C.d n (n + 1)) := by
  apply CochainComplex.of_d

/-- The inclusion of `A` in the twist is `biprod.inl` in every degree. -/
public lemma twistι_f (n : ℤ) : (twistι φ).f n = biprod.inl := rfl

/-- The projection of the twist onto `C` is `biprod.snd` in every degree. -/
public lemma twistπ_f (n : ℤ) : (twistπ φ).f n = biprod.snd := rfl

end Twist

end CochainComplex

end

section

@[expose] public section

end

end

section

@[expose] public section

end

end

section

@[expose] public section

end

end

section

@[expose] public section

/-!
### An explicit factorisation through the shifted cone

The shifted cone `C(g)[-1]` is Mathlib's `CochainComplex.mappingCocone g`, so a morphism into it
is built by `CochainComplex.mappingCocone.lift`, and its two components are read off by
`CochainComplex.mappingCocone.fst` and `CochainComplex.mappingCocone.snd`. The projection
`pShift g` is `-mappingCocone.fst g` (`pShift_eq_homOf_leftShift_fst`).
-/

end

end
