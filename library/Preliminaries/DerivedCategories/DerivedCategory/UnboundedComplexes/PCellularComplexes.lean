/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/PCellularComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Category.Grp.AB
import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.HomologicalAlgebra.FilteredComplex.CanonicalTruncation
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions

/-!
# Cellular complexes

Let `P` be a class of objects of an abelian category `A`. A `P`-cellular complex is the colimit of a
sequence of bounded above complexes with terms in `P` that compute its cohomology. If every object
of `A` is a quotient of an object of `P`, then every complex is quasi-isomorphic to a `P`-cellular
one.

## Main definitions

* `DCAG.UnboundedLeftDerivedFunctor.IsPCellular`: the `P`-cellular complexes.
* `DCAG.UnboundedLeftDerivedFunctor.cellularLocalizerMorphism`: their inclusion in the homotopy
  category, with the quasi-isomorphisms.

## Main results

* `DCAG.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE`: the colimit of
  compatible resolutions of the truncations `τ_{≤ n} K` is a resolution of `K`.
* `DCAG.UnboundedLeftDerivedFunctor.hasLeftResolutions_cellularLocalizerMorphism`: every complex has
  a `P`-cellular resolution.

## References

* [Stacks Project, Tag 0794](https://stacks.math.columbia.edu/tag/0794)
-/

@[expose] public section

open CategoryTheory Limits

namespace DCAG.UnboundedLeftDerivedFunctor

open Functor LocalizerMorphism
open CategoryTheory.LeftDerivedByResolutions

universe v₁ v₂ v₃ u₁ u₂ u₃

section Concrete

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [Abelian A] [Abelian B]

/-- A cochain complex `S` is *`P`-cellular* if it is the colimit of a sequence of complexes `Q n`
with terms in `P` and zero in degrees `> n`, such that `Q n ⟶ S` is an isomorphism on cohomology in
degrees `≤ n`. -/
public def IsPCellular (P : ObjectProperty A) : ObjectProperty (CochainComplex A ℤ) :=
  fun S ↦ ∃ (Q : ℕ → CochainComplex A ℤ) (g : ∀ n : ℕ, Q n ⟶ Q (n + 1))
    (c : Cocone (Functor.ofSequence g)) (_ : IsColimit c) (e : c.pt ≅ S),
      (∀ n : ℕ, (Q n).IsStrictlyLE (n : ℤ)) ∧ (∀ (n : ℕ) (i : ℤ), P ((Q n).X i)) ∧
        ∀ (n : ℕ) (i : ℤ), i ≤ (n : ℤ) → QuasiIsoAt (c.ι.app n ≫ e.hom) i

/-- The objects of the homotopy category isomorphic to a `P`-cellular complex. -/
public def cellular (P : ObjectProperty A) :
    ObjectProperty (HomotopyCategory A (ComplexShape.up ℤ)) :=
  fun X ↦ ∃ S : CochainComplex A ℤ, IsPCellular P S ∧
    Nonempty (X ≅ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj S)

/-- The inclusion of the `P`-cellular objects in the homotopy category, as a morphism of localizers
for the quasi-isomorphisms. It is an abbreviation so that the instances for
`CategoryTheory.LeftDerivedByResolutions.inclusionLocalizerMorphism` apply. -/
public abbrev cellularLocalizerMorphism (P : ObjectProperty A) :=
  CategoryTheory.LeftDerivedByResolutions.inclusionLocalizerMorphism
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (cellular P)

/-- A morphism to `K` that extends a resolution of `τ_{≤ n} K` is an isomorphism on cohomology in
degrees `≤ n`. -/
private lemma quasiIsoAt_comp_of_eq_ιTruncLE {K Q C : CochainComplex A ℤ} {n : ℤ}
    (f : Q ⟶ K.truncLE n) [QuasiIso f] (ι : Q ⟶ C) (α : C ⟶ K)
    (hα : ι ≫ α = f ≫ K.ιTruncLE n) (i : ℤ) (hi : i ≤ n) : QuasiIsoAt (ι ≫ α) i := by
  have := CochainComplex.quasiIsoAt_ιTruncLE K n i hi
  rw [hα]
  infer_instance

/-- The colimit of compatible resolutions of the truncations `τ_{≤ n} K` is a resolution of `K`. -/
public lemma quasiIso_of_isColimit_of_quasiIso_truncLE
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
    {K : CochainComplex A ℤ} {Q : ℕ → CochainComplex A ℤ} {g : ∀ n : ℕ, Q n ⟶ Q (n + 1)}
    (f : ∀ n : ℕ, Q n ⟶ K.truncLE (n : ℤ)) (hf : ∀ n, QuasiIso (f n))
    {c : Cocone (Functor.ofSequence g)} (hc : IsColimit c) (α : c.pt ⟶ K)
    (hα : ∀ n : ℕ, c.ι.app n ≫ α = f n ≫ K.ιTruncLE (n : ℤ)) :
    QuasiIso α := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor
    (A := A) (J := ℕ) (ComplexShape.up ℤ) i
  have hiso (n : ℕ) (hn : i ≤ n) : IsIso (H.map (c.ι.app n) ≫ H.map α) := by
    have := hf n
    rw [← H.map_comp]
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (quasiIsoAt_comp_of_eq_ιTruncLE (f n) (c.ι.app n) α (hα n) i hn)
  have hev : (Functor.ofSequence g ⋙ H).IsEventuallyConstantFrom i.toNat := fun j φ ↦ by
    have := hiso j ((Int.self_le_toNat i).trans (mod_cast leOfHom φ))
    have := hiso i.toNat (Int.self_le_toNat i)
    have w : (Functor.ofSequence g ⋙ H).map φ ≫ H.map (c.ι.app j) ≫ H.map α =
        H.map (c.ι.app i.toNat) ≫ H.map α := by
      rw [Functor.comp_map, ← H.map_comp_assoc, c.w φ]
    exact IsIso.of_isIso_fac_right w
  have : IsIso (H.map (c.ι.app i.toNat)) := hev.isIso_ι_of_isColimit (isColimitOfPreserves H hc)
  have := hiso i.toNat (Int.self_le_toNat i)
  exact IsIso.of_isIso_comp_left (H.map (c.ι.app i.toNat)) (H.map α)

/-- If every object is a quotient of an object of `P`, then every complex has a `P`-cellular
resolution. -/
public lemma hasLeftResolutions_cellularLocalizerMorphism (P : ObjectProperty A)
    [P.ContainsZero] (hsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p)
    [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] :
    (cellularLocalizerMorphism P).HasLeftResolutions := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨Q, f, g, hf, -, hle, hQ, -, hladder⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE P hsum hP K
  let c := colimit.cocone (Functor.ofSequence g)
  have hc : IsColimit c := colimit.isColimit _
  let s : Cocone (Functor.ofSequence g) :=
    Cocone.mk K (NatTrans.ofSequence (fun n ↦ f n ≫ CochainComplex.ιTruncLE K (n : ℤ))
      (fun n ↦ by
        rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
        exact (hladder n).trans (Category.comp_id _).symm))
  have hα : ∀ n : ℕ, (c.ι.app n : Q n ⟶ c.pt) ≫ hc.desc s
      = f n ≫ CochainComplex.ιTruncLE K (n : ℤ) :=
    fun n ↦ hc.fac s n
  have hqi : QuasiIso (hc.desc s) :=
    quasiIso_of_isColimit_of_quasiIso_truncLE f hf hc _ hα
  have hstage : ∀ (n : ℕ) (i : ℤ), i ≤ (n : ℤ) →
      QuasiIsoAt (c.ι.app n ≫ (Iso.refl c.pt).hom) i := by
    intro n i hi
    have := hqi
    have := hf n
    have := quasiIsoAt_comp_of_eq_ιTruncLE (f n) (c.ι.app n) (hc.desc s) (hα n) i hi
    simpa using quasiIsoAt_of_comp_right (c.ι.app n) (hc.desc s) i (hφφ' := this)
  exact ⟨{ X₁ := ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj c.pt,
             ⟨c.pt, ⟨Q, g, c, hc, Iso.refl _, hle, hQ, hstage⟩, ⟨Iso.refl _⟩⟩⟩
           w := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (hc.desc s)
           hw := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hqi }⟩

/-- If every complex has a `P`-cellular resolution, then the inclusion of the `P`-cellular objects
is a left derivability structure. -/
public lemma isLeftDerivabilityStructure_cellularLocalizerMorphism (P : ObjectProperty A)
    (hres : (cellularLocalizerMorphism P).HasLeftResolutions) :
    (cellularLocalizerMorphism P).IsLeftDerivabilityStructure :=
  have := hres
  isLeftDerivabilityStructure_inclusionLocalizerMorphism _ _

end Concrete

end DCAG.UnboundedLeftDerivedFunctor
