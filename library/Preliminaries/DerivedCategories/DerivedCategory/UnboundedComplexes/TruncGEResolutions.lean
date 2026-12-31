/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/UnboundedComplexes/TruncGEResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Category.Grp.AB
import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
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
import Preliminaries.DerivedCategories.ChainComplexAsCochainComplex

/-!
# Compatible right resolutions of the truncations of a complex

Let `P` be a class of objects of an abelian category such that every object embeds in an object of
`P`. The truncations `τ_{≥ -n} K` of a complex have compatible right resolutions with terms in `P`,
whose transition morphisms are split epimorphisms in each degree. This is dual to
`CochainComplex.exists_sequence_quasiIso_truncLE`.

## Main results

* `CochainComplex.exists_sequence_quasiIso_truncGE`: the sequence of resolutions.

## References

* [Stacks Project, Tag 070F](https://stacks.math.columbia.edu/tag/070F)
-/

@[expose] public section

open CategoryTheory Limits

namespace CochainComplex

universe v u

/-! ### Replacing the terms of a complex by isomorphic objects -/

section ReplaceTerms

open Opposite ComplexShape HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {A : Type u} [Category.{v} A] [HasZeroMorphisms A]

/-- The complex with terms `Y i` obtained from `K` along isomorphisms `K.X i ≅ Y i`. -/
private noncomputable def replaceTerms (K : HomologicalComplex A c) (Y : ι → A)
    (e : ∀ i, K.X i ≅ Y i) : HomologicalComplex A c where
  X := Y
  d i j := (e i).inv ≫ K.d i j ≫ (e j).hom
  shape i j h := by rw [K.shape i j h]; simp
  d_comp_d' i j k _ _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.d_comp_d_assoc,
      Limits.comp_zero, Limits.zero_comp]

private lemma replaceTerms_X (K : HomologicalComplex A c) (Y : ι → A) (e : ∀ i, K.X i ≅ Y i)
    (i : ι) : (replaceTerms K Y e).X i = Y i := rfl

attribute [local simp] replaceTerms_X

/-- The isomorphism of `K` with `replaceTerms K Y e`. -/
private noncomputable def replaceTermsIso (K : HomologicalComplex A c) (Y : ι → A)
    (e : ∀ i, K.X i ≅ Y i) : K ≅ replaceTerms K Y e where
  hom := { f := fun i ↦ (e i).hom, comm' := fun i j _ ↦ by simp [replaceTerms] }
  inv := { f := fun i ↦ (e i).inv, comm' := fun i j _ ↦ by simp [replaceTerms] }
  hom_inv_id := by ext i; simp
  inv_hom_id := by ext i; simp

private lemma replaceTermsIso_hom_f (K : HomologicalComplex A c) (Y : ι → A)
    (e : ∀ i, K.X i ≅ Y i) (i : ι) : (replaceTermsIso K Y e).hom.f i = (e i).hom := rfl

private lemma replaceTermsIso_inv_f (K : HomologicalComplex A c) (Y : ι → A)
    (e : ∀ i, K.X i ≅ Y i) (i : ι) : (replaceTermsIso K Y e).inv.f i = (e i).inv := rfl

end ReplaceTerms

/-! ### Duality -/

section TruncGE

open Opposite ComplexShape HomologicalComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

section Duality

/-- The biproduct of `X` and `Y` in `Aᵒᵖ` is opposite to the biproduct of `X.unop` and
`Y.unop`. -/
private noncomputable def biprodUnopIso (X Y : Aᵒᵖ) : (X ⊞ Y).unop ≅ X.unop ⊞ Y.unop where
  hom := biprod.lift (biprod.inl : X ⟶ X ⊞ Y).unop (biprod.inr : Y ⟶ X ⊞ Y).unop
  inv := biprod.desc (biprod.fst : X ⊞ Y ⟶ X).unop (biprod.snd : X ⊞ Y ⟶ Y).unop
  hom_inv_id := by
    rw [biprod.lift_desc, ← unop_comp, ← unop_comp, ← unop_add, biprod.total]
    simp
  inv_hom_id := by ext <;> simp [← unop_comp]

private lemma biprodUnopIso_inv_unop_inl (X Y : Aᵒᵖ) :
    (biprodUnopIso X Y).inv ≫ (biprod.inl : X ⟶ X ⊞ Y).unop = biprod.fst := by
  ext <;> simp [biprodUnopIso, ← unop_comp]

omit [Abelian A] in
/-- The objects of `Aᵒᵖ` isomorphic to the opposite of an object of `P` include a zero object if `P`
does. -/
private lemma containsZero_op_isoClosure (P : ObjectProperty A) [P.ContainsZero] :
    (P.op.isoClosure).ContainsZero := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  exact ⟨op Z, hZ.op, P.op.le_isoClosure _ hPZ⟩

/-- The objects of `Aᵒᵖ` isomorphic to the opposite of an object of `P` are closed under binary
direct sums if `P` is. -/
private lemma biprod_op_isoClosure (P : ObjectProperty A)
    (hprod : ∀ X Y : A, P X → P Y → P (X ⊞ Y)) (X Y : Aᵒᵖ)
    (hX : P.op.isoClosure X) (hY : P.op.isoClosure Y) : P.op.isoClosure (X ⊞ Y) := by
  obtain ⟨X', hX', ⟨εX⟩⟩ := hX
  obtain ⟨Y', hY', ⟨εY⟩⟩ := hY
  exact ⟨op (X'.unop ⊞ Y'.unop), hprod _ _ hX' hY',
    ⟨biprod.mapIso εX εY ≪≫ (biprodUnopIso X' Y').op.symm⟩⟩

omit [Abelian A] in
/-- If every object of `A` embeds in an object of `P`, then every object of `Aᵒᵖ` is a quotient of
the opposite of one. -/
private lemma exists_epi_op_isoClosure (P : ObjectProperty A)
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (X : Aᵒᵖ) :
    ∃ (Y : Aᵒᵖ) (_ : P.op.isoClosure Y) (p : Y ⟶ X), Epi p := by
  obtain ⟨Y, hY, i, hi⟩ := hP X.unop
  exact ⟨op Y, P.op.le_isoClosure _ hY, i.op, inferInstance⟩

/-- The chain complex of `Aᵒᵖ` opposite to a cochain complex `K` of `A`. -/
private noncomputable abbrev opCC (K : CochainComplex A ℤ) : ChainComplex Aᵒᵖ ℤ := K.op

/-- The morphism of chain complexes of `Aᵒᵖ` opposite to `φ`. -/
private noncomputable abbrev opCCMap {K L : CochainComplex A ℤ} (φ : K ⟶ L) : opCC L ⟶ opCC K :=
  (opFunctor A (ComplexShape.up ℤ)).map φ.op

/-- The chain complex of `A` opposite to a cochain complex `Q` of `Aᵒᵖ`. -/
private noncomputable abbrev unopCC (Q : CochainComplex Aᵒᵖ ℤ) : ChainComplex A ℤ := Q.unop

/-- The morphism of chain complexes of `A` opposite to `φ`. -/
private noncomputable abbrev unopCCMap {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') :
    unopCC Q' ⟶ unopCC Q := (unopFunctor A (ComplexShape.up ℤ)).map φ.op

/-- The cochain complex of `Aᵒᵖ` opposite to `K`; its term in degree `n` is `op (K.X (-n))`. -/
private noncomputable abbrev opCx (K : CochainComplex A ℤ) : CochainComplex Aᵒᵖ ℤ :=
  (opCC K).restriction embeddingUpIntDownInt

/-- The morphism of cochain complexes of `Aᵒᵖ` opposite to `φ`. -/
private noncomputable abbrev opCxMap {K L : CochainComplex A ℤ} (φ : K ⟶ L) : opCx L ⟶ opCx K :=
  restrictionMap (opCCMap φ) embeddingUpIntDownInt

/-- The cochain complex of `A` opposite to a cochain complex `Q` of `Aᵒᵖ`; its term in degree
`n` is `(Q.X (-n)).unop`. -/
private noncomputable abbrev unopCx (Q : CochainComplex Aᵒᵖ ℤ) : CochainComplex A ℤ :=
  (unopCC Q).restriction embeddingUpIntDownInt

/-- The morphism of cochain complexes of `A` opposite to `φ`. -/
private noncomputable abbrev unopCxMap {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') :
    unopCx Q' ⟶ unopCx Q := restrictionMap (unopCCMap φ) embeddingUpIntDownInt

private lemma unopCxMap_f {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') (n : ℤ) :
    (unopCxMap φ).f n = (φ.f (-n)).unop := rfl

private lemma unopCxMap_comp {Q Q' Q'' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') (ψ : Q' ⟶ Q'') :
    unopCxMap (φ ≫ ψ) = unopCxMap ψ ≫ unopCxMap φ := rfl

/-- A morphism of complexes of `Aᵒᵖ` is a quasi-isomorphism in degree `-i` if and only if its
opposite is one in degree `i`. -/
private lemma quasiIsoAt_unopCxMap_iff {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') (i : ℤ) :
    QuasiIsoAt (unopCxMap φ) i ↔ QuasiIsoAt φ (-i) :=
  (DCAG.ChainComplex.quasiIsoAt_restrictionMap_iff (unopCCMap φ) embeddingUpIntDownInt
    (i - 1) i (i + 1)
    (by simp) (by simp) (i' := -i + 1) (j' := -i) (k' := -i - 1) (by simp; lia) (by simp)
    (by simp; lia) (by simp) (by simp)).trans (quasiIsoAt_unopFunctor_map_iff φ (-i))

private lemma quasiIso_unopCxMap {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') [QuasiIso φ] :
    QuasiIso (unopCxMap φ) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_unopCxMap_iff]
  infer_instance

private lemma mono_unopCxMap_f {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') (i : ℤ)
    (h : Epi (φ.f (-i))) : Mono ((unopCxMap φ).f i) := by
  rw [unopCxMap_f]
  exact unop_mono_of_epi _

private lemma isStrictlyGE_unopCx (Q : CochainComplex Aᵒᵖ ℤ) (n : ℤ) [Q.IsStrictlyLE n] :
    (unopCx Q).IsStrictlyGE (-n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (Q.isZero_of_isStrictlyLE n (-i) (by lia)).unop

/-- Two comparison isomorphisms of the terms of a complex are compatible with the
differentials. -/
private lemma XIsoOfEq_hom_comp_d {B : Type*} [Category B] [HasZeroMorphisms B] {ι : Type*}
    {c : ComplexShape ι} (M : HomologicalComplex B c) {i i' j j' : ι} (hi : i = i')
    (hj : j = j') : (M.XIsoOfEq hi).hom ≫ M.d i' j' = M.d i j ≫ (M.XIsoOfEq hj).hom := by
  subst hi
  subst hj
  simp

/-- A complex is isomorphic to its double opposite. -/
private noncomputable def doubleOpIso (M : CochainComplex A ℤ) : M ≅ unopCx (opCx M) :=
  Hom.isoOfComponents (fun i ↦ M.XIsoOfEq (neg_neg i).symm)
    (fun i j _ ↦ XIsoOfEq_hom_comp_d M (neg_neg i).symm (neg_neg j).symm)

private lemma doubleOpIso_hom_naturality {M N : CochainComplex A ℤ} (φ : M ⟶ N) :
    (doubleOpIso M).hom ≫ unopCxMap (opCxMap φ) = φ ≫ (doubleOpIso N).hom := by
  ext i
  exact (XIsoOfEq_hom_naturality φ (neg_neg i).symm).symm

private lemma isStrictlyLE_opCx (M : CochainComplex A ℤ) (b : ℤ) [M.IsStrictlyGE (-b)] :
    (opCx M).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (M.isZero_of_isStrictlyGE (-b) (-i) (by lia)).op

private lemma epi_unopCxMap_f {Q Q' : CochainComplex Aᵒᵖ ℤ} (φ : Q ⟶ Q') (i : ℤ)
    (h : Mono (φ.f (-i))) : Epi ((unopCxMap φ).f i) := by
  rw [unopCxMap_f]
  exact unop_epi_of_mono _

omit [Abelian A] in
/-- An object of `Aᵒᵖ` isomorphic to the opposite of an object of `P` is opposite to an object
isomorphic to one of `P`. -/
private lemma isoClosure_unop_of_op_isoClosure (P : ObjectProperty A) {X : Aᵒᵖ}
    (hX : P.op.isoClosure X) : P.isoClosure X.unop := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := hX
  exact ⟨Y.unop, hY, ⟨e.symm.unop⟩⟩

/-- The factorization of a morphism to a complex zero in degrees `< a` through the truncation
`M ⟶ τ_{≥ a} M`. -/
private noncomputable def descTruncGE {B : Type*} [Category B] [Abelian B]
    {M N : CochainComplex B ℤ} (u : M ⟶ N) (a : ℤ) [N.IsStrictlyGE a] : M.truncGE a ⟶ N :=
  CochainComplex.truncGEMap u a ≫ inv (N.πTruncGE a)

private lemma πTruncGE_comp_descTruncGE {B : Type*} [Category B] [Abelian B]
    {M N : CochainComplex B ℤ} (u : M ⟶ N) (a : ℤ) [N.IsStrictlyGE a] :
    M.πTruncGE a ≫ descTruncGE u a = u := by
  rw [show descTruncGE u a = CochainComplex.truncGEMap u a ≫ inv (N.πTruncGE a) from rfl,
    ← Category.assoc, CochainComplex.πTruncGE_naturality, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

/-- The truncation `τ_{≥ -n} K` is opposite to the truncation `τ_{≤ n}` of the opposite of `K`. -/
private lemma exists_truncGE_iso (K : CochainComplex A ℤ) (n : ℤ) :
    ∃ ε : K.truncGE (-n) ≅ unopCx ((opCx K).truncLE n),
      K.πTruncGE (-n) ≫ ε.hom = (doubleOpIso K).hom ≫ unopCxMap ((opCx K).ιTruncLE n) := by
  have : (unopCx ((opCx K).truncLE n)).IsStrictlyGE (-n) := isStrictlyGE_unopCx _ n
  have : (opCx (K.truncGE (-n))).IsStrictlyLE n := isStrictlyLE_opCx _ n
  have : Epi (K.πTruncGE (-n)) :=
    inferInstanceAs (Epi (HomologicalComplex.πTruncGE K (embeddingUpIntGE (-n))))
  obtain ⟨v, hv⟩ : ∃ v : K ⟶ unopCx ((opCx K).truncLE n),
      v = (doubleOpIso K).hom ≫ unopCxMap ((opCx K).ιTruncLE n) := ⟨_, rfl⟩
  have : Epi v := by
    have h : ∀ i : ℤ, Epi ((unopCxMap ((opCx K).ιTruncLE n)).f i) := fun i ↦
      epi_unopCxMap_f _ i (inferInstanceAs
        (Mono ((HomologicalComplex.ιTruncLE (opCx K) (embeddingUpIntLE n)).f (-i))))
    have := epi_of_epi_f _ h
    rw [hv]
    infer_instance
  obtain ⟨w, hw⟩ : ∃ w : K.truncGE (-n) ⟶ unopCx ((opCx K).truncLE n),
      w = descTruncGE v (-n) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : unopCx ((opCx K).truncLE n) ⟶ K.truncGE (-n),
      w' = unopCxMap (liftTruncLE (opCxMap (K.πTruncGE (-n))) n)
        ≫ (doubleOpIso (K.truncGE (-n))).inv := ⟨_, rfl⟩
  have hπw : K.πTruncGE (-n) ≫ w = v := by
    rw [hw]
    exact πTruncGE_comp_descTruncGE v (-n)
  have hvw' : v ≫ w' = K.πTruncGE (-n) := by
    rw [hv, hw', Category.assoc, ← Category.assoc (unopCxMap ((opCx K).ιTruncLE n)),
      ← unopCxMap_comp, liftTruncLE_ιTruncLE, ← Category.assoc,
      doubleOpIso_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨⟨w, w', ?_, ?_⟩, by rw [hπw, hv]⟩
  · rw [← cancel_epi (K.πTruncGE (-n)), ← Category.assoc, hπw, hvw', Category.comp_id]
  · rw [← cancel_epi v, ← Category.assoc, hvw', hπw, Category.comp_id]

end Duality

/-! ### The resolutions -/

/-- A compatible sequence of right resolutions `f n : τ_{≥ -n} K ⟶ I n` with terms in `P`, with
transition morphisms that are split epimorphisms in each degree with kernel in `P`. -/
private structure IsResolution (P : ObjectProperty A) (K : CochainComplex A ℤ)
    (I : ℕ → CochainComplex A ℤ) (f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ I n)
    (g : ∀ n : ℕ, I (n + 1) ⟶ I n) : Prop where
  quasiIso (n : ℕ) : QuasiIso (f n)
  mono (n : ℕ) (i : ℤ) : Mono ((f n).f i)
  isStrictlyGE (n : ℕ) : (I n).IsStrictlyGE (-(n : ℤ))
  prop (n : ℕ) (i : ℤ) : P ((I n).X i)
  split (n : ℕ) (i : ℤ) : ∃ (C : A) (_ : P C) (e : (I (n + 1)).X i ≅ (I n).X i ⊞ C),
    e.inv ≫ (g n).f i = biprod.fst
  comm (n : ℕ) : K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫ g n = K.πTruncGE (-(n : ℤ)) ≫ f n

private lemma exists_isResolution_isoClosure (P : ObjectProperty A) [P.ContainsZero]
    (hprod : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (K : CochainComplex A ℤ) :
    ∃ I f g, IsResolution P.isoClosure K I f g := by
  have := containsZero_op_isoClosure P
  obtain ⟨Q, F, G, hF, hepi, hQ, hQP, hsplit, hcomm⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE P.op.isoClosure
      (biprod_op_isoClosure P hprod) (exists_epi_op_isoClosure P hP) (opCx K)
  choose ε hε using fun n : ℕ ↦ exists_truncGE_iso K (n : ℤ)
  have key (m : ℕ) : K.πTruncGE (-(m : ℤ)) ≫ (ε m).hom ≫ unopCxMap (F m) =
      (doubleOpIso K).hom ≫ unopCxMap (F m ≫ (opCx K).ιTruncLE (m : ℤ)) := by
    rw [← Category.assoc, hε m, unopCxMap_comp, Category.assoc]
  refine ⟨fun n ↦ unopCx (Q n), fun n ↦ (ε n).hom ≫ unopCxMap (F n), fun n ↦ unopCxMap (G n),
    fun n ↦ ?_, fun n i ↦ ?_, fun n ↦ ?_, fun n i ↦ ?_, fun n i ↦ ?_, fun n ↦ ?_⟩
  · have := hF n
    have : QuasiIso (unopCxMap (F n)) := quasiIso_unopCxMap _
    infer_instance
  · have := mono_unopCxMap_f (F n) i (hepi n (-i))
    rw [comp_f]
    infer_instance
  · have := hQ n
    exact isStrictlyGE_unopCx (Q n) n
  · exact isoClosure_unop_of_op_isoClosure P (hQP n (-i))
  · obtain ⟨C, hC, e, he⟩ := hsplit n (-i)
    refine ⟨C.unop, isoClosure_unop_of_op_isoClosure P hC,
      e.symm.unop ≪≫ biprodUnopIso ((Q n).X (-i)) C, ?_⟩
    exact (Category.assoc _ _ _).trans (congr(_ ≫ ($he).unop).trans
      (biprodUnopIso_inv_unop_inl _ _))
  · refine (Category.assoc _ _ _).symm.trans ?_
    rw [key, Category.assoc, ← unopCxMap_comp, hcomm n, key]

/-- Resolutions with terms isomorphic to objects of `P` can be replaced by resolutions with terms in
`P`. -/
private lemma IsResolution.of_isoClosure {P : ObjectProperty A} {K : CochainComplex A ℤ}
    {I : ℕ → CochainComplex A ℤ} {f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ I n}
    {g : ∀ n : ℕ, I (n + 1) ⟶ I n} (h : IsResolution P.isoClosure K I f g) :
    ∃ I f g, IsResolution P K I f g := by
  choose Z hZ he using h.prop
  let e (n : ℕ) (i : ℤ) : (I n).X i ≅ Z n i := (he n i).some
  let ρ (n : ℕ) := replaceTermsIso (I n) (Z n) (e n)
  refine ⟨fun n ↦ replaceTerms (I n) (Z n) (e n), fun n ↦ f n ≫ (ρ n).hom,
    fun n ↦ (ρ (n + 1)).inv ≫ g n ≫ (ρ n).hom, fun n ↦ ?_, fun n i ↦ ?_, fun n ↦ ?_, hZ,
    fun n i ↦ ?_, fun n ↦ ?_⟩
  · have := h.quasiIso n
    infer_instance
  · have := h.mono n i
    rw [comp_f]
    infer_instance
  · have := h.isStrictlyGE n
    exact CochainComplex.isStrictlyGE_of_iso (ρ n) _
  · obtain ⟨C, ⟨C', hC', ⟨δ⟩⟩, ε, hε⟩ := h.split n i
    refine ⟨C', hC', (e (n + 1) i).symm ≪≫ ε ≪≫ biprod.mapIso (e n i) δ, ?_⟩
    change ((biprod.map (e n i).inv δ.inv ≫ ε.inv) ≫ (e (n + 1) i).hom) ≫
      (e (n + 1) i).inv ≫ (g n).f i ≫ (e n i).hom = biprod.fst
    simp [reassoc_of% hε]
  · simpa using congr($(h.comm n) ≫ (ρ n).hom)

/-- Let `P` be a class of objects that contains a zero object, is closed under binary direct sums,
and is such that every object of `A` embeds in one of its members. For every complex `K` there are
quasi-isomorphisms `f n : τ_{≥ -n} K ⟶ I n` and compatible morphisms `g n : I (n + 1) ⟶ I n`. The
morphisms `f n` are monomorphisms in each degree, `I n` has terms in `P` and is zero in degrees
`< -n`, and `g n` is in each degree a split epimorphism with kernel in `P`. -/
@[stacks 070F]
theorem exists_sequence_quasiIso_truncGE (P : ObjectProperty A) [P.ContainsZero]
    (hprod : ∀ X Y : A, P X → P Y → P (X ⊞ Y))
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (K : CochainComplex A ℤ) :
    ∃ (I : ℕ → CochainComplex A ℤ) (f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ I n)
      (g : ∀ n : ℕ, I (n + 1) ⟶ I n),
      (∀ n, QuasiIso (f n)) ∧ (∀ (n : ℕ) (i : ℤ), Mono ((f n).f i)) ∧
        (∀ n : ℕ, (I n).IsStrictlyGE (-(n : ℤ))) ∧ (∀ (n : ℕ) (i : ℤ), P ((I n).X i)) ∧
        (∀ (n : ℕ) (i : ℤ), ∃ (C : A) (_ : P C) (e : (I (n + 1)).X i ≅ (I n).X i ⊞ C),
          e.inv ≫ (g n).f i = biprod.fst) ∧
        (∀ n : ℕ, K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫ g n
          = K.πTruncGE (-(n : ℤ)) ≫ f n) := by
  obtain ⟨_, _, _, h⟩ := exists_isResolution_isoClosure P hprod hP K
  obtain ⟨I, f, g, h⟩ := h.of_isoClosure
  exact ⟨I, f, g, h.quasiIso, h.mono, h.isStrictlyGE, h.prop, h.split, h.comm⟩

end TruncGE

end CochainComplex
