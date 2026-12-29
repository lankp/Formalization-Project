/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ProjectiveDimension/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Amplitude
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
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
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Detecting projective amplitude by Ext vanishing

For an object of the derived category of modules, having projective amplitude in a fixed
integer interval is equivalent to several progressively smaller collections of cohomology and
Ext vanishing conditions: vanishing of `Ext^i(K, N)` for every module `N` and every `i` outside
`[-b, -a]`, or upper cohomology vanishing together with Ext vanishing above degree `-a`, or
cohomology vanishing outside `[a - 1, b]` together with vanishing of the single Ext degree
`-a + 1`.

## Main definitions

There are no new definitions.

## Implementation notes

An `R`-module in an Ext group is regarded as the corresponding object of the derived category
concentrated in degree zero. Vanishing of an Ext group is expressed by its underlying type being
a subsingleton.

## References

* [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P)
-/

open CategoryTheory Limits

namespace DCAG.ProjectiveDimension

universe w v u

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

omit [HasDerivedCategory.{w} (ModuleCat.{v} R)] in
/-- A map of complexes with disjoint supports vanishes. -/
public lemma hom_eq_zero_of_strictly_disjoint
    {P L : CochainComplex (ModuleCat.{v} R) ℤ} {a b : ℤ}
    [P.IsStrictlyGE a] [L.IsStrictlyLE b] (h : b < a)
    (f : P ⟶ L) : f = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i < a
  · exact (P.isZero_of_isStrictlyGE a i hi).eq_of_src _ _
  · exact (L.isZero_of_isStrictlyLE b i (by omega)).eq_of_tgt _ _

/-- A projective complex supported in `[a, b]` is K-projective, so morphisms out of it in the
derived category to a complex supported in degrees `≤ a - 1` are computed by maps of complexes,
and those vanish. -/
public lemma subsingleton_hom_of_projective_strictly_disjoint
    {P L : CochainComplex (ModuleCat.{v} R) ℤ} {a b : ℤ}
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] [L.IsStrictlyLE (a - 1)]
    [∀ i, CategoryTheory.Projective (P.X i)] :
    Subsingleton (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) := by
  let : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  let Qh := DerivedCategory.Qh (C := ModuleCat.{v} R)
  let H := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)
  suffices ∀ f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L, f = 0 from
    subsingleton_of_forall_eq 0 this
  intro f
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (H.obj L)).surjective
    ((e.app P).hom ≫ f ≫ (e.app L).inv)
  obtain ⟨g', rfl⟩ := H.map_surjective g
  have hg' : g' = 0 := hom_eq_zero_of_strictly_disjoint (a := a) (b := a - 1)
    (by omega) g'
  subst g'
  simp only [Functor.map_zero] at hg
  rw [← cancel_epi (e.app P).hom, ← cancel_mono (e.app L).inv]
  simpa only [Category.assoc, comp_zero, zero_comp] using hg.symm

/-- Ext vanishing into a module follows from vanishing of maps from a representative to the
shifted module. -/
private lemma subsingleton_ext_of_subsingleton_hom_shift
    {K : DerivedCategory (ModuleCat.{v} R)} {P : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : DerivedCategory.Q.obj P ≅ K) (N : ModuleCat.{v} R) (i : ℤ)
    (hs : Subsingleton (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj
      (((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧))) :
    Subsingleton (DerivedCategory.Ext K
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) i) := by
  let S := (CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj N
  let eN : ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧ ≅
      DerivedCategory.Q.obj (S⟦i⟧) :=
    ((shiftFunctor (DerivedCategory (ModuleCat.{v} R)) i).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) 0).app N)) ≪≫
      ((DerivedCategory.Q (C := ModuleCat.{v} R)).commShiftIso i).symm.app S
  change Subsingleton (K ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧)
  exact Equiv.subsingleton (Iso.homCongr e.symm eN)

/-- **[stacks 0A5P], (1) implies (2).** Projective amplitude in `[a, b]` makes every Ext group
outside the degrees `[-b, -a]` vanish. -/
public lemma ext_vanishes_of_hasProjectiveAmplitude
    {K : DerivedCategory (ModuleCat.{v} R)} {a b : ℤ}
    (h : HasProjectiveAmplitude K a b)
    (N : ModuleCat.{v} R) (i : ℤ) (hi : i ∉ Set.Icc (-b) (-a)) :
    Subsingleton (DerivedCategory.Ext K
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) i) := by
  obtain ⟨P, ⟨e⟩, hproj, hGE, hLE⟩ := h
  let S := (CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj N
  let L := S⟦i⟧
  have : P.IsStrictlyGE a := hGE
  have : P.IsStrictlyLE b := hLE
  have : ∀ j, CategoryTheory.Projective (P.X j) := by
    intro j
    let : Module.Projective R (P.X j) := hproj j
    exact (P.X j).projective_of_categoryTheory_projective
  refine subsingleton_ext_of_subsingleton_hom_shift e N i ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hi
  rcases hi with hi | hi
  · have : L.IsStrictlyGE (-i) :=
      CochainComplex.isStrictlyGE_shift S 0 i (-i) (by omega)
    exact DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE P L
      b (-i) (by omega)
  · have : L.IsStrictlyLE (a - 1) := by
      let : L.IsStrictlyLE (-i) :=
        CochainComplex.isStrictlyLE_shift S 0 i (-i) (by omega)
      exact CochainComplex.isStrictlyLE_of_le L (-i) (a - 1) (by omega)
    exact subsingleton_hom_of_projective_strictly_disjoint
      (P := P) (L := L) (a := a) (b := b)

/-- Ext vanishing from `K` into a module in degree `i` gives vanishing of maps from a
representative of `K` to the module placed in degree `n`, when `i + n = 0`. -/
private lemma subsingleton_hom_single_of_subsingleton_ext
    {K : DerivedCategory (ModuleCat.{v} R)} {P : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : DerivedCategory.Q.obj P ≅ K) (N : ModuleCat.{v} R) (n i : ℤ) (hni : i + n = 0)
    (h : Subsingleton (DerivedCategory.Ext K
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) i)) :
    Subsingleton (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj
      ((CochainComplex.singleFunctor (ModuleCat.{v} R) n).obj N)) := by
  let eN : ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧ ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{v} R) n).obj N) :=
    ((DerivedCategory.singleFunctors (ModuleCat.{v} R)).shiftIso i n 0 hni).app N ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) n).app N)
  have : Subsingleton (K ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N)⟦i⟧) := h
  exact Equiv.subsingleton (Iso.homCongr e eN.symm)

/-- Vanishing of every map in the derived category from a projective complex supported in degrees
`≤ b` to a module placed in degree `a - 1` makes the degree-`a` opcycles projective: a lift is
built from a null-homotopy of the map of complexes detecting the obstruction. -/
public lemma opcycles_projective_of_ext_endpoint [Small.{v} R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyLE b] [∀ i, CategoryTheory.Projective (P.X i)]
    (h : ∀ N : ModuleCat.{v} R, Subsingleton
      (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{v} R) (a - 1)).obj N))) :
    CategoryTheory.Projective (P.opcycles a) := by
  let : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  refine ⟨fun {E X} f e _ => ?_⟩
  obtain ⟨g, hg⟩ := CategoryTheory.Projective.factors (P.pOpcycles a ≫ f) e
  let N := kernel e
  have hdg : P.d (a - 1) a ≫ g ≫ e = 0 := by
    rw [hg, ← Category.assoc, P.d_pOpcycles]
    simp
  let φ₀ : P.X (a - 1) ⟶ N := kernel.lift e (P.d (a - 1) a ≫ g) hdg
  have hφ₀ : ∀ i, (ComplexShape.up ℤ).Rel i (a - 1) → P.d i (a - 1) ≫ φ₀ = 0 := by
    intro i hi
    apply (cancel_mono (kernel.ι e)).mp
    simp [φ₀, Category.assoc]
  let S := (CochainComplex.singleFunctor (ModuleCat.{v} R) (a - 1)).obj N
  let φ : P ⟶ S := HomologicalComplex.mkHomToSingle φ₀ hφ₀
  have hQφ : DerivedCategory.Q.map φ = 0 := (h N).elim _ _
  let H := HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)
  let η := DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)
  have hHφ : H.map φ = 0 := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective P (H.obj S)).injective
    apply (cancel_mono (η.hom.app S)).mp
    simpa only [Functor.comp_map, Functor.map_zero, zero_comp, comp_zero, hQφ] using
      (η.hom.naturality φ)
  obtain ⟨τ⟩ := (HomotopyCategory.quotient_map_eq_zero_iff φ).mp hHφ
  let t : P.X a ⟶ N := τ.hom a (a - 1) ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (a - 1) N).hom
  have ht : P.d (a - 1) a ≫ t = φ₀ := by
    have hprev : prevD (a - 1) τ.hom = 0 := by
      rw [prevD_eq τ.hom (show (ComplexShape.up ℤ).Rel (a - 2) (a - 1) by
        simp; omega)]
      simp [S]
    have hc := τ.comm (a - 1)
    simp only [hprev, HomologicalComplex.zero_f, add_zero] at hc
    rw [dNext_eq τ.hom (show (ComplexShape.up ℤ).Rel (a - 1) a by simp)] at hc
    calc
      P.d (a - 1) a ≫ t =
          (P.d (a - 1) a ≫ τ.hom a (a - 1)) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (a - 1) N).hom := by
              simp [t, Category.assoc]
      _ = φ.f (a - 1) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (a - 1) N).hom := by
              rw [hc]
      _ = φ₀ := by simp [φ, HomologicalComplex.mkHomToSingle_f]
  let g' : P.X a ⟶ E := g - t ≫ kernel.ι e
  have hg' : P.d (a - 1) a ≫ g' = 0 := by
    calc
      P.d (a - 1) a ≫ g' = P.d (a - 1) a ≫ g -
          (P.d (a - 1) a ≫ t) ≫ kernel.ι e := by simp [g', Category.assoc]
      _ = 0 := by rw [ht, kernel.lift_ι, sub_self]
  let lift : P.opcycles a ⟶ E := P.descOpcycles g' (a - 1) (by simp) hg'
  refine ⟨lift, ?_⟩
  apply (cancel_epi (P.pOpcycles a)).mp
  calc
    P.pOpcycles a ≫ lift ≫ e = g' ≫ e := by
      simp only [lift, ← Category.assoc, P.p_descOpcycles]
    _ = g ≫ e := by simp [g', Category.assoc]
    _ = P.pOpcycles a ≫ f := hg

/-- The Ext form of `opcycles_projective_of_ext_endpoint`. -/
public lemma opcycles_projective_of_ext_subsingleton [Small.{v} R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (K : DerivedCategory (ModuleCat.{v} R)) (e : DerivedCategory.Q.obj P ≅ K)
    (a b : ℤ) [P.IsStrictlyLE b] [∀ i, CategoryTheory.Projective (P.X i)]
    (h : ∀ N : ModuleCat.{v} R,
      Subsingleton (DerivedCategory.Ext K
        ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj N) (-a + 1))) :
    CategoryTheory.Projective (P.opcycles a) := by
  apply opcycles_projective_of_ext_endpoint P a b
  intro N
  exact subsingleton_hom_single_of_subsingleton_ext e N (a - 1) (-a + 1) (by omega) (h N)

end DCAG.ProjectiveDimension
