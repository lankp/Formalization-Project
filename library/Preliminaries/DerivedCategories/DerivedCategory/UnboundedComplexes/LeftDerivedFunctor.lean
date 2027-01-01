/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/LeftDerivedFunctor.lean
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
import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.Computing

/-!
# Left derived functors on the unbounded derived category

Let `F : A ⥤ B` be a right exact functor of abelian categories, and let `P` be a class of objects of
`A` such that every object of `A` is a quotient of an object of `P` and `F` preserves the acyclicity
of bounded above complexes with terms in `P`. If `F` commutes with sequential colimits and these are
exact, then `F` has a left derived functor on the unbounded derived category, computed by
`P`-cellular complexes.

## Main results

* `DCAG.UnboundedLeftDerivedFunctor.derives_cellularLocalizerMorphism`: `F` preserves
  quasi-isomorphisms of `P`-cellular complexes.
* `CategoryTheory.Functor.hasPointwiseLeftDerivedFunctor_of_acyclic_mapHomologicalComplex`: the left
  derived functor exists.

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

/-! ### Bounded above complexes -/

section BoundedAbove

variable (F : A ⥤ B) [F.Additive]

/-- The functor `K ↦ Hⁱ(F(K))` on complexes. -/
private noncomputable abbrev homologyComp (i : ℤ) : CochainComplex A ℤ ⥤ B :=
  F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) i

/-- Homotopic morphisms have the same image under `K ↦ Hⁱ(F(K))`. -/
private lemma homologyComp_map_eq_of_quotient_map_eq (i : ℤ) {X Y : CochainComplex A ℤ}
    {u v : X ⟶ Y} (h : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map u =
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map v) :
    (homologyComp F i).map u = (homologyComp F i).map v :=
  (F.mapHomotopy (HomotopyCategory.homotopyOfEq _ _ h)).homologyMap_eq i

variable {F} {P : ObjectProperty A} (hsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
  (hFP : ∀ (a : ℤ) (L : CochainComplex A ℤ), L.IsStrictlyLE a → (∀ n, P (L.X n)) →
    L.Acyclic → ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic)

include hsum hFP

/-- `F` preserves quasi-isomorphisms of bounded above complexes with terms in `P`. -/
private lemma quasiIso_map_of_isStrictlyLE (a : ℤ) {X Y : CochainComplex A ℤ} [X.IsStrictlyLE a]
    [Y.IsStrictlyLE a] (hX : ∀ i, P (X.X i)) (hY : ∀ i, P (Y.X i)) (φ : X ⟶ Y) [hφ : QuasiIso φ] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have hle : (CochainComplex.mappingCone φ).IsStrictlyLE a := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨X.isZero_of_isStrictlyLE a (i + 1) (by lia), Y.isZero_of_isStrictlyLE a i hi⟩
  have hP (i : ℤ) : P ((CochainComplex.mappingCone φ).X i) := by
    have h : (CochainComplex.mappingCone φ).X i =
        (X.X ((ComplexShape.up ℤ).next i) ⊞ Y.X i) := dite_eq_left (by simp)
    exact h ▸ hsum _ _ (hX _) (hY i)
  have h := hFP a _ hle hP ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 hφ)
  refine (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2 fun i ↦ ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (h i).isZero_homology.of_iso
    ((HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) i).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)).symm

private lemma isIso_homologyComp_map (i a : ℤ) {X Y : CochainComplex A ℤ} [X.IsStrictlyLE a]
    [Y.IsStrictlyLE a] (hX : ∀ j, P (X.X j)) (hY : ∀ j, P (Y.X j)) (φ : X ⟶ Y) [QuasiIso φ] :
    IsIso ((homologyComp F i).map φ) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1
    ((quasiIso_iff _).1 (quasiIso_map_of_isStrictlyLE hsum hFP a hX hY φ) i)

omit hsum hFP [Abelian B] [F.Additive] in
/-- Morphisms of complexes that agree in the derived category are homotopic after a
quasi-isomorphism. -/
private lemma exists_quasiIso_quotient_map_eq [HasDerivedCategory A] {X Y : CochainComplex A ℤ}
    {u v : X ⟶ Y} (h : DerivedCategory.Q.map u = DerivedCategory.Q.map v) :
    ∃ (Z : CochainComplex A ℤ) (s : Z ⟶ X), QuasiIso s ∧
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (s ≫ u) =
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (s ≫ v) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso A
  have h' : DerivedCategory.Qh.map (q.map u) = DerivedCategory.Qh.map (q.map v) :=
    (cancel_mono (e.hom.app Y)).1 ((e.hom.naturality u).trans
      (congr(_ ≫ $h).trans (e.hom.naturality v).symm))
  obtain ⟨Z, s, hs, hfac⟩ := (MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) _ _).1 h'
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨s, rfl⟩ := q.map_surjective s
  exact ⟨Z, s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs,
    (q.map_comp _ _).trans (hfac.trans (q.map_comp _ _).symm)⟩

variable [P.ContainsZero] (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p)

include hP

/-- Morphisms out of a bounded above complex with terms in `P` that agree in the derived category
have the same image under `K ↦ Hⁱ(F(K))`. -/
private lemma homologyComp_map_eq_of_Q_map_eq [HasDerivedCategory A] (i a : ℤ)
    {X Y : CochainComplex A ℤ} [X.IsStrictlyLE a] (hX : ∀ j, P (X.X j)) {u v : X ⟶ Y}
    (h : DerivedCategory.Q.map u = DerivedCategory.Q.map v) :
    (homologyComp F i).map u = (homologyComp F i).map v := by
  obtain ⟨Z, s, hs, hsuv⟩ := exists_quasiIso_quotient_map_eq h
  have hZ : Z.IsLE a := (HomologicalComplex.isSupported_iff_of_quasiIso s _).2 inferInstance
  obtain ⟨Z', r, hr, hZ', hle⟩ := (CochainComplex.exists_quasiIso_prop P hP a).2 Z
  have : QuasiIso r := hr
  have := isIso_homologyComp_map hsum hFP i a hZ' hX (r ≫ s)
  rw [← cancel_epi ((homologyComp F i).map (r ≫ s)), ← (homologyComp F i).map_comp,
    ← (homologyComp F i).map_comp]
  refine homologyComp_map_eq_of_quotient_map_eq F i ?_
  rw [Category.assoc, Category.assoc, Functor.map_comp, hsuv, ← Functor.map_comp]

end BoundedAbove

/-! ### Comparison of cellular presentations -/

section Comparison

variable [HasDerivedCategory A]

private lemma comp_eq_comp_of_comp_eq {D : Type*} [Category* D] {U V V' X X' Y Y' : D}
    {a : V ⟶ X} {b : V ⟶ Y} {a' : V' ⟶ X'} {b' : V' ⟶ Y'} {g : X ⟶ X'} {g' : Y ⟶ Y'}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {u : U ⟶ V} {k : U ⟶ V'} [IsIso a] [IsIso u]
    (hw : a ≫ w = b) (hw' : a' ≫ w' = b') (h : k ≫ a' = u ≫ a ≫ g) (h' : k ≫ b' = u ≫ b ≫ g') :
    g ≫ w' = w ≫ g' := by
  rw [← cancel_epi a, ← cancel_epi u, reassoc_of% hw, ← h', ← hw', reassoc_of% h]

/-- Morphisms in the derived category from an object in degrees `≤ n` to `τ_{≤ m} T` with `n ≤ m`
are determined by their composition with `τ_{≤ m} T ⟶ T`. -/
private lemma eq_of_comp_Q_map_ιTruncLE
    {X : DerivedCategory A} {n m : ℤ} (hnm : n ≤ m) (hX : X.IsLE n)
    (T : CochainComplex A ℤ) {h₁ h₂ : X ⟶ DerivedCategory.Q.obj (T.truncLE m)}
    (h : h₁ ≫ DerivedCategory.Q.map (T.ιTruncLE m) =
      h₂ ≫ DerivedCategory.Q.map (T.ιTruncLE m)) :
    h₁ = h₂ := by
  have := hX
  have : X.IsLE m := DerivedCategory.TStructure.t.isLE_of_le X n m hnm
  suffices hz : h₁ - h₂ = 0 by rwa [sub_eq_zero] at hz
  have hSE := T.shortComplexTruncLE_shortExact m
  have hd : (h₁ - h₂) ≫ DerivedCategory.Q.map (T.ιTruncLE m) = 0 := by
    rw [Preadditive.sub_comp, h, sub_self]
  obtain ⟨w, hw⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (Pretriangulated.inv_rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hSE))
    (h₁ - h₂) hd
  have hGE : DerivedCategory.TStructure.t.IsGE
      (DerivedCategory.Q.obj ((T.shortComplexTruncLE m).X₃)) (m + 1) :=
    DerivedCategory.TStructure.t.isGE_of_iso
      (asIso (DerivedCategory.Q.map
        (T.shortComplexTruncLEX₃ToTruncGE m (m + 1) (by lia)))).symm (m + 1)
  have hGE' : DerivedCategory.TStructure.t.IsGE (Pretriangulated.Triangle.invRotate
      (DerivedCategory.triangleOfSES hSE)).obj₁ (m + 2) :=
    DerivedCategory.TStructure.t.isGE_shift
      (DerivedCategory.Q.obj ((T.shortComplexTruncLE m).X₃)) (m + 1) (-1) (m + 2) (by lia)
  rw [hw, DerivedCategory.TStructure.t.zero w m (m + 2) (by lia)]
  exact zero_comp

/-- A morphism `ρ : R ⟶ T` that is an isomorphism on cohomology in degrees `≤ m`, with `R` zero in
degrees `> m`, is the composition of an isomorphism `R ≅ τ_{≤ m} T` in the derived category with
`τ_{≤ m} T ⟶ T`. -/
private lemma exists_isIso_comp_Q_map_ιTruncLE {m : ℤ}
    {R T : CochainComplex A ℤ} (hR : R.IsStrictlyLE m) (ρ : R ⟶ T)
    (hρ : ∀ i : ℤ, i ≤ m → QuasiIsoAt ρ i) :
    ∃ σ : DerivedCategory.Q.obj R ⟶ DerivedCategory.Q.obj (T.truncLE m),
      IsIso σ ∧ σ ≫ DerivedCategory.Q.map (T.ιTruncLE m) = DerivedCategory.Q.map ρ := by
  have hq : QuasiIso (CochainComplex.truncLEMap ρ m) := by
    rw [CochainComplex.quasiIso_truncLEMap_iff]
    exact hρ
  have : IsIso (DerivedCategory.Q.map (R.ιTruncLE m)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  have : IsIso (DerivedCategory.Q.map (CochainComplex.truncLEMap ρ m)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  refine ⟨inv (DerivedCategory.Q.map (R.ιTruncLE m)) ≫
    DerivedCategory.Q.map (CochainComplex.truncLEMap ρ m), inferInstance, ?_⟩
  rw [Category.assoc, ← DerivedCategory.Q.map_comp,
    CochainComplex.ιTruncLE_naturality, DerivedCategory.Q.map_comp, IsIso.inv_hom_id_assoc]

/-- Morphisms in the derived category from an object in degrees `≤ n` to `R` are determined by their
composition with `ρ : R ⟶ T` if `R` is zero in degrees `> m` and `ρ` is an isomorphism on cohomology
in degrees `≤ m`, where `n ≤ m`. -/
private lemma eq_of_comp_Q_map
    {X : DerivedCategory A} {n m : ℤ} (hnm : n ≤ m) (hX : X.IsLE n)
    {R T : CochainComplex A ℤ} (hR : R.IsStrictlyLE m) (ρ : R ⟶ T)
    (hρ : ∀ i : ℤ, i ≤ m → QuasiIsoAt ρ i)
    {h₁ h₂ : X ⟶ DerivedCategory.Q.obj R}
    (h : h₁ ≫ DerivedCategory.Q.map ρ = h₂ ≫ DerivedCategory.Q.map ρ) :
    h₁ = h₂ := by
  obtain ⟨σ, hσiso, hσι⟩ := exists_isIso_comp_Q_map_ιTruncLE hR ρ hρ
  have := hσiso
  refine (cancel_mono σ).1 (eq_of_comp_Q_map_ιTruncLE hnm hX T ?_)
  rw [Category.assoc, Category.assoc, hσι]
  exact h

/-- A morphism `X ⟶ Y` in the derived category, with `X` zero in degrees `> m`, is represented by a
morphism of complexes out of a resolution of `X` with terms in `P`. -/
private lemma exists_quasiIso_comp_eq_Q_map
    (P : ObjectProperty A) [P.ContainsZero]
    (hP : ∀ Z : A, ∃ (W : A) (_ : P W) (p : W ⟶ Z), Epi p) (m : ℤ)
    {X Y : CochainComplex A ℤ} (hX : X.IsStrictlyLE m)
    (φ : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    ∃ (V : CochainComplex A ℤ) (_ : V.IsStrictlyLE m) (_ : ∀ j, P (V.X j))
      (a : V ⟶ X) (_ : QuasiIso a) (b : V ⟶ Y),
      DerivedCategory.Q.map a ≫ φ = DerivedCategory.Q.map b := by
  obtain ⟨X', hX'LE, s, hs, g, hfac⟩ := DerivedCategory.right_fac_of_isStrictlyLE φ m
  obtain ⟨V, r, -, hr, hVP, hVLE⟩ := (CochainComplex.exists_quasiIso_prop P hP m).1 X'
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hs
  refine ⟨V, hVLE, hVP, r ≫ s, inferInstance, r ≫ g, ?_⟩
  rw [hfac]
  simp

/-- A common resolution of `X` and `Y` over `α : S ⟶ T`: a complex with terms in `P` and zero in
degrees `> m`, with quasi-isomorphisms to `X` and `Y` that commute with `α` in the derived
category. -/
private structure CommonResolution (P : ObjectProperty A) {S T X Y : CochainComplex A ℤ}
    (α : S ⟶ T) (σ : X ⟶ S) (ρ : Y ⟶ T) (m : ℤ) where
  /-- The resolution. -/
  V : CochainComplex A ℤ
  isStrictlyLE : V.IsStrictlyLE m
  prop (j : ℤ) : P (V.X j)
  /-- The morphism to `X`. -/
  a : V ⟶ X
  quasiIso_a : QuasiIso a
  /-- The morphism to `Y`. -/
  b : V ⟶ Y
  quasiIso_b : QuasiIso b
  comm : DerivedCategory.Q.map (a ≫ σ ≫ α) = DerivedCategory.Q.map (b ≫ ρ)

variable {P : ObjectProperty A} [P.ContainsZero]
  (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p)
  {S T X X' Y Y' : CochainComplex A ℤ} {α : S ⟶ T} {g : X ⟶ X'} {g' : Y ⟶ Y'}
  {σ : X ⟶ S} {σ' : X' ⟶ S} {ρ : Y ⟶ T} {ρ' : Y' ⟶ T}

include hP in
private lemma nonempty_commonResolution (α : S ⟶ T) [hα : QuasiIso α] (m : ℤ) [X.IsStrictlyLE m]
    [Y.IsStrictlyLE m] (hσ : ∀ j ≤ m, QuasiIsoAt σ j) (hρ : ∀ j ≤ m, QuasiIsoAt ρ j) :
    Nonempty (CommonResolution P α σ ρ m) := by
  obtain ⟨σ₁, _, h₁⟩ := exists_isIso_comp_Q_map_ιTruncLE ‹_› (σ ≫ α) fun j hj ↦
    have := hσ j hj
    have := hα.quasiIsoAt j
    inferInstance
  obtain ⟨σ₂, _, h₂⟩ := exists_isIso_comp_Q_map_ιTruncLE ‹_› ρ hρ
  obtain ⟨V, hV, hVP, a, ha, b, hab⟩ :=
    exists_quasiIso_comp_eq_Q_map P hP m (X := X) ‹_› (σ₁ ≫ inv σ₂)
  have : IsIso (DerivedCategory.Q.map b) := by
    rw [← hab]
    infer_instance
  refine ⟨⟨V, hV, hVP, a, ha, b, (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 this, ?_⟩⟩
  rw [DerivedCategory.Q.map_comp a, ← h₁, DerivedCategory.Q.map_comp b, ← h₂, ← hab]
  simp

omit [P.ContainsZero] in
/-- A morphism between common resolutions that is compatible with `g` is compatible with `g'`. -/
private lemma Q_map_comp_b_eq {n m : ℤ} (hnm : n ≤ m) [Y'.IsStrictlyLE m]
    (hσ : g ≫ σ' = σ) (hρ : g' ≫ ρ' = ρ) (hρ' : ∀ j ≤ m, QuasiIsoAt ρ' j)
    (c : CommonResolution P α σ ρ n) (c' : CommonResolution P α σ' ρ' m)
    {U : CochainComplex A ℤ} [U.IsStrictlyLE n] {u : U ⟶ c.V} {k : U ⟶ c'.V}
    (hk : DerivedCategory.Q.map (k ≫ c'.a) = DerivedCategory.Q.map (u ≫ c.a ≫ g)) :
    DerivedCategory.Q.map (k ≫ c'.b) = DerivedCategory.Q.map (u ≫ c.b ≫ g') := by
  have h := c.comm
  have h' := c'.comm
  subst hσ hρ
  refine eq_of_comp_Q_map (X := DerivedCategory.Q.obj U) hnm inferInstance ‹_› ρ' hρ' ?_
  simp only [Functor.map_comp, Category.assoc] at h h' hk ⊢
  rw [← h', reassoc_of% hk, h]

variable {F : A ⥤ B} [F.Additive] (hsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
  (hFP : ∀ (a : ℤ) (L : CochainComplex A ℤ), L.IsStrictlyLE a → (∀ n, P (L.X n)) →
    L.Acyclic → ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic)

include hP hsum hFP

/-- A common resolution of `X` and `Y` gives an isomorphism `Hⁱ(F(X)) ≅ Hⁱ(F(Y))` over `α`. -/
private lemma CommonResolution.exists_isIso {m : ℤ} [X.IsStrictlyLE m] [Y.IsStrictlyLE m]
    (hX : ∀ j, P (X.X j)) (hY : ∀ j, P (Y.X j)) (c : CommonResolution P α σ ρ m) (i : ℤ) :
    ∃ w : (homologyComp F i).obj X ⟶ (homologyComp F i).obj Y, IsIso w ∧
      (homologyComp F i).map c.a ≫ w = (homologyComp F i).map c.b ∧
      (homologyComp F i).map σ ≫ (homologyComp F i).map α = w ≫ (homologyComp F i).map ρ := by
  have := c.isStrictlyLE
  have := c.quasiIso_a
  have := c.quasiIso_b
  have := isIso_homologyComp_map hsum hFP i m c.prop hX c.a
  have := isIso_homologyComp_map hsum hFP i m c.prop hY c.b
  refine ⟨inv ((homologyComp F i).map c.a) ≫ (homologyComp F i).map c.b, inferInstance,
    IsIso.hom_inv_id_assoc _ _, ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp]
  exact homologyComp_map_eq_of_Q_map_eq hsum hFP hP i m c.prop c.comm

/-- The isomorphisms of common resolutions of consecutive stages are compatible. -/
private lemma CommonResolution.map_comp_eq {n m : ℤ} (hnm : n ≤ m) [X.IsStrictlyLE n]
    [Y'.IsStrictlyLE m] (hX : ∀ j, P (X.X j)) (hσ : g ≫ σ' = σ) (hρ : g' ≫ ρ' = ρ)
    (hρ' : ∀ j ≤ m, QuasiIsoAt ρ' j) (c : CommonResolution P α σ ρ n)
    (c' : CommonResolution P α σ' ρ' m) {i : ℤ}
    {w : (homologyComp F i).obj X ⟶ (homologyComp F i).obj Y}
    {w' : (homologyComp F i).obj X' ⟶ (homologyComp F i).obj Y'}
    (hw : (homologyComp F i).map c.a ≫ w = (homologyComp F i).map c.b)
    (hw' : (homologyComp F i).map c'.a ≫ w' = (homologyComp F i).map c'.b) :
    (homologyComp F i).map g ≫ w' = w ≫ (homologyComp F i).map g' := by
  have := c.isStrictlyLE
  have := c.quasiIso_a
  have : IsIso (DerivedCategory.Q.map c'.a) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 c'.quasiIso_a
  obtain ⟨U, _, hU, u, _, k, hk⟩ := exists_quasiIso_comp_eq_Q_map P hP n (X := c.V) ‹_›
    (DerivedCategory.Q.map (c.a ≫ g) ≫ inv (DerivedCategory.Q.map c'.a))
  have hk : DerivedCategory.Q.map (k ≫ c'.a) = DerivedCategory.Q.map (u ≫ c.a ≫ g) := by
    rw [DerivedCategory.Q.map_comp, ← hk]
    simp
  have h₁ := homologyComp_map_eq_of_Q_map_eq hsum hFP hP i n hU hk
  have h₂ := homologyComp_map_eq_of_Q_map_eq hsum hFP hP i n hU
    (Q_map_comp_b_eq hnm hσ hρ hρ' c c' hk)
  have := isIso_homologyComp_map hsum hFP i n hU c.prop u
  have := isIso_homologyComp_map hsum hFP i n c.prop hX c.a
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₁ h₂
  exact comp_eq_comp_of_comp_eq hw hw' h₁ h₂

end Comparison

/-! ### The left derived functor -/

/-- A morphism of colimits of sequences induced by isomorphisms is an isomorphism. -/
private lemma isIso_of_isColimit_of_nat {C : Type*} [Category* C] {X Y : ℕ ⥤ C} {c : Cocone X}
    {c' : Cocone Y} (hc : IsColimit c) (hc' : IsColimit c') (w : ∀ n, X.obj n ⟶ Y.obj n)
    (hw' : ∀ n, IsIso (w n)) (hw : ∀ n, X.map (homOfLE (Nat.le_add_right n 1)) ≫ w (n + 1) =
      w n ≫ Y.map (homOfLE (Nat.le_add_right n 1)))
    (f : c.pt ⟶ c'.pt) (hf : ∀ n, c.ι.app n ≫ f = w n ≫ c'.ι.app n) : IsIso f := by
  let φ : X ⟶ Y := NatTrans.ofSequence w hw
  have (n : ℕ) : IsIso (φ.app n) := hw' n
  have := NatIso.isIso_of_isIso_app φ
  have : f = (IsColimit.coconePointsIsoOfNatIso hc hc' (asIso φ)).hom :=
    hc.hom_ext fun n ↦ (hf n).trans
      (IsColimit.comp_coconePointsIsoOfNatIso_hom hc hc' (asIso φ) n).symm
  rw [this]
  infer_instance

section CellularComplexes

variable (F : A ⥤ B) [F.Additive] (P : ObjectProperty A)
  [P.ContainsZero] (hsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
  (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p)
  (hFP : ∀ (a : ℤ) (L : CochainComplex A ℤ), L.IsStrictlyLE a → (∀ n, P (L.X n)) →
    L.Acyclic → ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic)
  [HasDerivedCategory A] [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
  [HasExactColimitsOfShape ℕ B] [PreservesColimitsOfShape ℕ F]

include hsum hP hFP

/-- `F` preserves quasi-isomorphisms of `P`-cellular complexes. -/
private lemma quasiIso_mapHomologicalComplex_of_isPCellular {S T : CochainComplex A ℤ}
    (hS : IsPCellular P S) (hT : IsPCellular P T) (α : S ⟶ T) [QuasiIso α] :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α) := by
  obtain ⟨Q, g, c, hc, e, hQ, hQP, hσ⟩ := hS
  obtain ⟨R, g', c', hc', e', hR, hRP, hρ⟩ := hT
  let d := c.extend e.hom
  let d' := c'.extend e'.hom
  have hd : IsColimit d := hc.ofIsoColimit (Cocone.ext e fun _ ↦ rfl)
  have hd' : IsColimit d' := hc'.ofIsoColimit (Cocone.ext e' fun _ ↦ rfl)
  let σ (n : ℕ) : Q n ⟶ S := d.ι.app n
  let ρ (n : ℕ) : R n ⟶ T := d'.ι.app n
  have hg (n : ℕ) : g n ≫ σ (n + 1) = σ n :=
    congr($(Functor.ofSequence_map_homOfLE_succ g n) ≫ d.ι.app (n + 1)).symm.trans (d.w _)
  have hg' (n : ℕ) : g' n ≫ ρ (n + 1) = ρ n :=
    congr($(Functor.ofSequence_map_homOfLE_succ g' n) ≫ d'.ι.app (n + 1)).symm.trans (d'.w _)
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have r (n : ℕ) : CommonResolution P α (σ n) (ρ n) n :=
    (nonempty_commonResolution hP (σ := σ n) (ρ := ρ n) α n (hσ n) (hρ n)).some
  choose w hw hwr hwα using fun n ↦ (r n).exists_isIso hP hsum hFP (hQP n) (hRP n) i
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor
    (A := B) (J := ℕ) (ComplexShape.up ℤ) i
  refine isIso_of_isColimit_of_nat (isColimitOfPreserves (homologyComp F i) hd)
    (isColimitOfPreserves (homologyComp F i) hd') w hw (fun n ↦ ?_)
    ((homologyComp F i).map α) hwα
  have h := (r n).map_comp_eq hP hsum hFP (m := (n + 1 : ℕ)) (by lia) (hQP n) (hg n) (hg' n)
    (hρ (n + 1)) (r (n + 1)) (hwr n) (hwr (n + 1))
  exact congr((homologyComp F i).map $(Functor.ofSequence_map_homOfLE_succ g n) ≫ w (n + 1)).trans
    (h.trans congr(w n ≫ (homologyComp F i).map
      $((Functor.ofSequence_map_homOfLE_succ g' n).symm)))

variable [HasDerivedCategory B]

/-- The functor to the derived category of `B` that `F` induces inverts the quasi-isomorphisms of
`P`-cellular objects. -/
public lemma derives_cellularLocalizerMorphism :
    (cellularLocalizerMorphism P).Derives
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) := by
  intro X Y f hf
  obtain ⟨S, hS, ⟨eS⟩⟩ := X.property
  obtain ⟨T, hT, ⟨eT⟩⟩ := Y.property
  obtain ⟨α, hα⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
    (eS.inv ≫ (cellular P).ι.map f ≫ eT.hom)
  let e : Arrow.mk ((cellular P).ι.map f) ≅
      Arrow.mk ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α) :=
    Arrow.isoMk eS eT ((eS.eq_inv_comp).1 hα)
  have : QuasiIso α := (HomotopyCategory.quotient_map_mem_quasiIso_iff α).1
    ((MorphismProperty.arrow_mk_iso_iff _ e).1 hf)
  refine (DerivedCategory.isIso_Qh_map_iff _).2 ((MorphismProperty.arrow_mk_iso_iff
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))
    ((F.mapHomotopyCategory (ComplexShape.up ℤ)).mapArrow.mapIso e)).2 ?_)
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    (quasiIso_mapHomologicalComplex_of_isPCellular F P hsum hP hFP hS hT α)

end CellularComplexes

end Concrete

end DCAG.UnboundedLeftDerivedFunctor

namespace CategoryTheory.Functor

open DCAG.UnboundedLeftDerivedFunctor LocalizerMorphism CategoryTheory.LeftDerivedByResolutions

variable {A : Type*} [Category A] {B : Type*} [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- Let `F : A ⥤ B` be an additive functor of abelian categories with exact sequential colimits,
which `F` preserves. Let `P` be a class of objects of `A` that contains a zero object, is closed
under binary direct sums, and has every object of `A` as a quotient of one of its members. If `F`
preserves the acyclicity of bounded above complexes with terms in `P`, then the left derived functor
of `F` is defined on the whole derived category. -/
@[stacks 0794]
public theorem hasPointwiseLeftDerivedFunctor_of_acyclic_mapHomologicalComplex
    (F : A ⥤ B) [F.Additive]
    (P : ObjectProperty A) [P.ContainsZero]
    (hsum : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p)
    (hFP : ∀ (a : ℤ) (L : CochainComplex A ℤ), L.IsStrictlyLE a → (∀ n, P (L.X n)) →
      L.Acyclic → ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L).Acyclic)
    [HasColimitsOfShape ℕ A] [HasColimitsOfShape ℕ B]
    [HasExactColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ B]
    [PreservesColimitsOfShape ℕ F] :
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have := isLeftDerivabilityStructure_cellularLocalizerMorphism P
    (hasLeftResolutions_cellularLocalizerMorphism P hsum hP)
  exact hasPointwiseLeftDerivedFunctor_of_derives _ _
    (derives_cellularLocalizerMorphism F P hsum hP hFP)

end CategoryTheory.Functor

universe v u w

namespace CochainComplex

/-- The morphism `τ_{≤ n} K ⟶ K` is a monomorphism. -/
instance mono_ιTruncLE {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) (n : ℤ) : Mono (K.ιTruncLE n) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE n)))

/-- The isomorphism in the derived category that a quasi-isomorphism of complexes induces. -/
noncomputable def derivedIsoOfQuasiIso {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A]
    {S T : CochainComplex A ℤ} (φ : S ⟶ T) (hφ : QuasiIso φ) :
    DerivedCategory.Q.obj S ≅ DerivedCategory.Q.obj T :=
  haveI := (DerivedCategory.isIso_Q_map_iff_quasiIso A φ).mpr hφ
  asIso (DerivedCategory.Q.map φ)

end CochainComplex

end
