/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/StrongGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.ObjectProperty.ClosureShift
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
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
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Cyclic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension

@[expose] public section

/-!
# Strong generation of the perfect derived category, and regularity

Let `R` be a ring. Inside the derived category `D(R)` of `R`-modules, write `⟨R⟩` for the
triangulated envelope of the complex `R` placed in degree zero, and `⟨R⟩ₙ` for the `n`-th stage of
its construction. This file proves two facts about these stages.

The first is a "ghost-map" vanishing statement: a composite of `n` morphisms out of an object of
`⟨R⟩ₙ` is zero as soon as each of the `n` morphisms induces the zero map on cohomology in every
degree. The second uses it: if a *single* stage `⟨R⟩ₙ` already exhausts `⟨R⟩` — that is, if `R`
strongly generates its perfect derived category — and `R` is Noetherian, then `R` is a regular ring
of finite Krull dimension.

Conversely, over a regular ring of finite Krull dimension `d` there is no nonzero morphism between
bounded-above objects whose cohomological supports are separated by more than `d` degrees, and a
perfect complex whose cohomology vanishes across a window of `d - 1` consecutive degrees splits as
the biproduct of its two truncations.

These vanishing and splitting statements feed back into the generation question. Over a regular
ring of finite Krull dimension the stage `⟨R⟩ₙ` with `n` the global dimension already exhausts the
whole perfect derived category, so `R[0]` is a strong generator there; combined with the converse
above, regularity together with finite Krull dimension, the bare existence of a strong generator of
the perfect derived category, and `R[0]` being one are three equivalent conditions on a Noetherian
ring.

## Main results

All names below are in the namespace `StrongGeneration`.

## Implementation notes

A chain of `n` morphisms is represented by `CategoryTheory.ComposableArrows _ n`. Mathlib numbers
the stages of a triangulated envelope by the number of extensions used, starting at zero, so the
source's `⟨R⟩ₙ` is `ObjectProperty.triangEnvelopeIter _ (n - 1)`; correspondingly, Mathlib's stage
`n` is the source's `⟨R⟩_(n + 1)`.

Finite Krull dimension is stated as `ringKrullDim R ≠ ⊤`. This admits the zero ring, whose Krull
dimension is `⊥` rather than a natural number. In [stacks 0FXJ] and [stacks 0FXK] the dimension is
instead a fixed natural number `d` with `ringKrullDim R = d`, and the equality with a direct sum of
[stacks 0FXK] is recorded as a nonempty categorical isomorphism with a biproduct.

The perfect derived category is the object property `DCAG.Perfect.IsPerfect` on
`DerivedCategory (ModuleCat R)`; that it is the triangulated envelope of `R[0]`, which is what
makes equality with a finite stage express strong generation, is [stacks 0ATI]. An object `E`
strongly generates when one finite stage of the envelope of its singleton is exactly this
property, so [stacks 0FXM] is stated with the three conditions spelled out as `let`-bound
propositions rather than through an auxiliary definition.

## References

* [Kelly]
* [Stacks Project, Tag 0FXH](https://stacks.math.columbia.edu/tag/0FXH)
* [Stacks Project, Tag 0FXI](https://stacks.math.columbia.edu/tag/0FXI)
* [Stacks Project, Tag 0FXJ](https://stacks.math.columbia.edu/tag/0FXJ)
* [Stacks Project, Tag 0FXK](https://stacks.math.columbia.edu/tag/0FXK)
* [Stacks Project, Tag 0FXL](https://stacks.math.columbia.edu/tag/0FXL)
* [Stacks Project, Tag 0FXM](https://stacks.math.columbia.edu/tag/0FXM)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Abelian

namespace StrongGeneration

universe u v w

attribute [local instance] HasDerivedCategory.standard

/-! ## Detecting zero morphisms out of a shifted copy of the ring -/

section GhostDetect

variable {R : Type u} [Ring R]

private lemma projective_R : Projective (ModuleCat.of R R) := by
  apply ModuleCat.projective_of_free (Module.Free.chooseBasis R R)

/-- A chain map out of `R` placed in degree `p` which is zero on degree-`p` homology is
null-homotopic: a nullhomotopy is produced by lifting through the cycles of the target. -/
private lemma chainMap_from_single_eq_zero
    (p : ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (f : (CochainComplex.singleFunctor _ p).obj (ModuleCat.of R R) ⟶ L)
    (hf : HomologicalComplex.homologyMap f p = 0) :
    (HomotopyCategory.quotient _ _).map f = 0 := by
  let eX := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p (ModuleCat.of R R)
  let α : ModuleCat.of R R ⟶ L.X p := eX.inv ≫ f.f p
  have hcycle : α ≫ L.d p (p + 1) = 0 := by
    dsimp [α]
    rw [Category.assoc, f.comm]
    simp
  let z : ModuleCat.of R R ⟶ L.cycles p :=
    L.liftCycles α (p + 1) (by simp) hcycle
  have hz : z ≫ L.homologyπ p = 0 := by
    have he : z = (HomologicalComplex.singleObjCyclesSelfIso
        (ComplexShape.up ℤ) p (ModuleCat.of R R)).inv ≫
          HomologicalComplex.cyclesMap f p := by
      apply (cancel_mono (L.iCycles p)).1
      rw [L.liftCycles_i, Category.assoc, HomologicalComplex.cyclesMap_i]
      change eX.inv ≫ f.f p =
        ((HomologicalComplex.singleObjCyclesSelfIso
          (ComplexShape.up ℤ) p (ModuleCat.of R R)).inv ≫
          ((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) p).obj
            (ModuleCat.of R R)).iCycles p) ≫ f.f p
      simp [eX]
    rw [he, Category.assoc, ← HomologicalComplex.homologyπ_naturality, hf]
    simp
  let S := ShortComplex.mk (L.toCycles (p - 1) p) (L.homologyπ p)
    (L.toCycles_comp_homologyπ (p - 1) p)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _
      (L.homologyIsCokernel (p - 1) p (by simp))
  let : Projective (ModuleCat.of R R) := projective_R
  let g : ModuleCat.of R R ⟶ L.X (p - 1) := hS.liftFromProjective z hz
  have hg : g ≫ L.d (p - 1) p = α := by
    rw [← L.toCycles_i (p - 1) p, ← Category.assoc]
    change (hS.liftFromProjective z hz ≫ S.f) ≫ L.iCycles p = _
    rw [ShortComplex.Exact.liftFromProjective_comp]
    exact L.liftCycles_i _ _ _ _
  rw [HomotopyCategory.quotient_map_eq_zero_iff]
  let γ := CochainComplex.HomComplex.Cochain.fromSingleMk g
    (show p + (-1 : ℤ) = p - 1 by omega)
  exact ⟨(CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm
    ⟨γ, by
      apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
        (show p + 0 = p by simp)).injective
      simp only [map_add]
      change (CochainComplex.HomComplex.Cochain.fromSingleEquiv
        (show p + 0 = p by simp)) (CochainComplex.HomComplex.Cochain.ofHom f) =
          (CochainComplex.HomComplex.Cochain.fromSingleEquiv
            (show p + 0 = p by simp))
            (CochainComplex.HomComplex.δ (-1) 0 γ) + 0
      simp only [add_zero]
      dsimp [γ]
      rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk g
        (show p + (-1 : ℤ) = p - 1 by omega) 0 p (by omega)]
      rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
      change eX.inv ≫ f.f p = g ≫ L.d (p - 1) p
      exact hg.symm⟩⟩

/-- A morphism in `D(R)` out of `R` placed in degree `p` which vanishes on degree-`p` cohomology
is itself zero, because that complex is K-projective.

Stated at an arbitrary model `[HasDerivedCategory.{w} (ModuleCat.{u} R)]` rather than at the
file's ambient `CategoryTheory.HasDerivedCategory.standard`: the argument uses only
`DerivedCategory.Q.objPreimage`, `DerivedCategory.quotientCompQhIso`,
`CochainComplex.IsKProjective.Qh_map_bijective` and `DerivedCategory.homologyFunctorFactors`,
every one of which Mathlib states for an arbitrary chosen derived category. Consumers that need
`D(R)` with `R`-small morphisms — Brown representability asks for coproducts, which the standard
model of `D(ModuleCat R)` does not have at its own morphism universe — can instantiate this at
`ModuleCat.hasDerivedCategory`
(`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/DerivedTilde/Basic.lean`),
and a
statement proved only at the standard model says nothing about theirs. -/
private lemma derived_single_map_eq_zero [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (p : ℤ) {Y : DerivedCategory (ModuleCat.{u} R)}
    (f : (DerivedCategory.singleFunctor (ModuleCat R) p).obj (ModuleCat.of R R) ⟶ Y)
    (hf : (DerivedCategory.homologyFunctor (ModuleCat R) p).map f = 0) : f = 0 := by
  let K := (CochainComplex.singleFunctor (ModuleCat R) p).obj (ModuleCat.of R R)
  let : Projective (ModuleCat.of R R) := projective_R
  have (n : ℤ) : Projective (K.X n) := by
    change Projective (((HomologicalComplex.single (ModuleCat R) (ComplexShape.up ℤ) p).obj
      (ModuleCat.of R R)).X n)
    infer_instance
  let : K.IsKProjective := CochainComplex.isKProjective_of_projective K p
  let L := (DerivedCategory.Q (C := ModuleCat R)).objPreimage Y
  let eY := (DerivedCategory.Q (C := ModuleCat R)).objObjPreimageIso Y
  let e := DerivedCategory.quotientCompQhIso (ModuleCat R)
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let t : DerivedCategory.Qh.obj (q.obj K) ⟶ DerivedCategory.Qh.obj (q.obj L) :=
    e.hom.app K ≫ f ≫ eY.inv ≫ e.inv.app L
  obtain ⟨g, hg⟩ :=
    (CochainComplex.IsKProjective.Qh_map_bijective K (q.obj L)).surjective t
  obtain ⟨φ, hφ⟩ := q.map_surjective g
  have hQ : (DerivedCategory.Q (C := ModuleCat R)).map φ = f ≫ eY.inv := by
    apply (cancel_epi (e.hom.app K)).1
    apply (cancel_mono (e.inv.app L)).1
    simp only [← Category.assoc]
    rw [← e.hom.naturality φ]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    change DerivedCategory.Qh.map (q.map φ) = t
    rw [hφ, hg]
  have hφH : HomologicalComplex.homologyMap φ p = 0 := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors (ModuleCat R) p).hom.app K)).1
    rw [← DerivedCategory.homologyFunctorFactors_hom_naturality, hQ]
    simp only [Functor.map_comp, hf, zero_comp]
    exact comp_zero.symm
  have hφ0 := chainMap_from_single_eq_zero p L φ hφH
  have hQ0 : (DerivedCategory.Q (C := ModuleCat R)).map φ = 0 := by
    apply (cancel_epi (e.hom.app K)).1
    apply (cancel_mono (e.inv.app L)).1
    rw [← e.hom.naturality φ]
    simp [hφ0]
  rw [hQ] at hQ0
  exact (cancel_mono eY.inv).1 (by simpa using hQ0)

end GhostDetect

end StrongGeneration
