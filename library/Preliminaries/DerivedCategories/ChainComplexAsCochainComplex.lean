/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ChainComplexAsCochainComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Data.Set.Finite.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Chain complexes as cochain complexes

The equivalence `ChainComplex.cochainComplexEquivalence` of Mathlib maps a chain complex `K` indexed
by `ℤ` to the cochain complex with the term `K_{-n}` in degree `n`.

## Main definitions

* `DCAG.ChainComplex.asCochain`, `DCAG.ChainComplex.asCochainMap`: the cochain complex of a chain
  complex, and of a morphism.
* `DCAG.ChainComplex.asCochainSingleZeroIso`: the chain complex `A` in degree `0` gives the cochain
  complex `A` in degree `0`.

## Main results

* `DCAG.ChainComplex.quasiIsoAt_asCochainMap_iff`: a morphism of chain complexes is a
  quasi-isomorphism in degree `-n` if and only if the morphism of cochain complexes is one in degree
  `n`.
* `DCAG.ChainComplex.quasiIso_asCochainMap`: the functor preserves quasi-isomorphisms.
* `DCAG.ChainComplex.isZero_asCochain_X_iff`: the cochain complex is zero in degree `n` if and only
  if the chain complex is zero in degree `-n`.
-/

@[expose] public section

open CategoryTheory Category Limits HomologicalComplex

universe v u

namespace DCAG.ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The cochain complex with the term `K_{-n}` in degree `n`, for a chain complex `K` indexed by
`ℤ`. -/
@[ega "0 11.2.1"]
noncomputable abbrev asCochain (K : _root_.ChainComplex C ℤ) : CochainComplex C ℤ :=
  K.restriction ComplexShape.embeddingUpIntDownInt

/-- The morphism of cochain complexes given by a morphism of chain complexes. -/
noncomputable abbrev asCochainMap {K L : _root_.ChainComplex C ℤ} (f : K ⟶ L) :
    asCochain K ⟶ asCochain L :=
  restrictionMap f ComplexShape.embeddingUpIntDownInt

/-- The term of `asCochain K` in degree `n` is zero if and only if the term of `K` in degree `-n`
is. -/
theorem isZero_asCochain_X_iff (K : _root_.ChainComplex C ℤ) (n : ℤ) :
    IsZero ((asCochain K).X n) ↔ IsZero (K.X (-n)) :=
  Iff.rfl

/-- If `K` has finitely many nonzero terms, then so has `asCochain K`. -/
theorem finite_not_isZero_asCochain_X (K : _root_.ChainComplex C ℤ)
    (h : {i : ℤ | ¬ IsZero (K.X i)}.Finite) :
    {i : ℤ | ¬ IsZero ((asCochain K).X i)}.Finite := by
  refine (Set.Finite.image (fun i ↦ -i) h).subset fun i hi ↦ ?_
  exact ⟨-i, (isZero_asCochain_X_iff K i).not.1 hi, neg_neg i⟩

/-- The isomorphism of the terms of a restricted complex with those of the complex is natural. -/
theorem restrictionXIso_hom_naturality {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {K L : HomologicalComplex C c'} (φ : K ⟶ L)
    (e : c.Embedding c') [e.IsRelIff] {i : ι} {i' : ι'} (h : e.f i = i') :
    (K.restrictionXIso e h).hom ≫ φ.f i' =
      (restrictionMap φ e).f i ≫ (L.restrictionXIso e h).hom := by
  subst h
  exact (id_comp _).trans (comp_id _).symm

section Homology

variable [CategoryWithHomology C]

/-- Let `e` be an embedding of complex shapes that maps the degree `j` and its two neighbours to
`j'` and its two neighbours. A morphism of complexes is a quasi-isomorphism in degree `j'` if and
only if its restriction along `e` is one in degree `j`. -/
theorem quasiIsoAt_restrictionMap_iff {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {K L : HomologicalComplex C c'} (φ : K ⟶ L)
    (e : c.Embedding c') [e.IsRelIff]
    (i j k : ι) {i' j' k' : ι'} (hi : c.prev j = i) (hk : c.next j = k)
    (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f k = k')
    (hi'' : c'.prev j' = i') (hk'' : c'.next j' = k') :
    QuasiIsoAt (restrictionMap φ e) j ↔ QuasiIsoAt φ j' := by
  rw [quasiIsoAt_iff' _ i j k hi hk, quasiIsoAt_iff' φ i' j' k' hi'' hk'']
  exact ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (restriction.sc'Iso K e i j k hi' hj' hk' hi'' hk'')
      (restriction.sc'Iso L e i j k hi' hj' hk' hi'' hk'')
      (by ext <;> exact restrictionXIso_hom_naturality φ e ‹_›))

/-- A morphism of chain complexes is a quasi-isomorphism in degree `-n` if and only if the morphism
of cochain complexes is one in degree `n`. -/
theorem quasiIsoAt_asCochainMap_iff {K L : _root_.ChainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    QuasiIsoAt (asCochainMap f) n ↔ QuasiIsoAt f (-n) :=
  quasiIsoAt_restrictionMap_iff f ComplexShape.embeddingUpIntDownInt (n - 1) n (n + 1)
    (i' := -n + 1) (j' := -n) (k' := -n - 1)
    (by simp) (by simp) (by simp; lia) (by simp) (by simp; lia)
    ((ComplexShape.down ℤ).prev_eq' (show -n + 1 = -n + 1 from rfl))
    ((ComplexShape.down ℤ).next_eq' (show -n - 1 + 1 = -n by lia))

/-- A quasi-isomorphism of chain complexes gives a quasi-isomorphism of cochain complexes. -/
instance quasiIso_asCochainMap {K L : _root_.ChainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (asCochainMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_asCochainMap_iff]
  infer_instance

end Homology

section Single

variable [HasZeroObject C]

/-- The chain complex `A` in degree `0`, regarded as a cochain complex, is the cochain complex `A`
in degree `0`. -/
noncomputable def asCochainSingleZeroIso (A : C) :
    asCochain ((single C (ComplexShape.down ℤ) 0).obj A) ≅
      (single C (ComplexShape.up ℤ) 0).obj A :=
  Hom.isoOfComponents (fun _ ↦ eqToIso (if_congr neg_eq_zero rfl rfl))
    (fun _ _ _ ↦ comp_zero.trans zero_comp.symm)

end Single

end DCAG.ChainComplex

end
