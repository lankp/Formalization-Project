/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/SpectralSequence/EdgeStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Edge maps between two pages of a spectral sequence

## Main definitions

* `CategoryTheory.SpectralSequence.HasEdgeMonoAt`, `CategoryTheory.SpectralSequence.HasEdgeEpiAt`:
  the differentials into, or from, the position `pq` on the page `r` are zero.
* `CategoryTheory.SpectralSequence.edgeMonoStep`: the monomorphism `E_{r+1}^{pq} ⟶ E_r^{pq}` in
  the first case.
* `CategoryTheory.SpectralSequence.edgeEpiStep`: the epimorphism `E_r^{pq} ⟶ E_{r+1}^{pq}` in the
  second case.

## Main results

* `CategoryTheory.SpectralSequence.edgeEpiStep_edgeMonoStep`: if both hold, the two maps are
  inverse isomorphisms.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

namespace SpectralSequence

variable (E E' : SpectralSequence C c r₀)

/-- The differentials into the position `pq` on the page `r` of `E` are zero. -/
class HasEdgeMonoAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential into `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq' pq = 0

/-- If `E.HasEdgeMonoAt pq r`, then `r` is a page of `E`. -/
lemma le₀_of_hasEdgeMonoAt (pq : ι) (r : ℤ) [E.HasEdgeMonoAt pq r] :
    r₀ ≤ r :=
  HasEdgeMonoAt.le (E := E) (pq := pq)

/-- If `E.HasEdgeMonoAt pq r`, then the differentials into `pq` on the page `r` are zero. -/
@[simp]
lemma d_eq_zero_of_hasEdgeMonoAt (pq' pq : ι) (r : ℤ) [E.HasEdgeMonoAt pq r] :
    (E.page r (E.le₀_of_hasEdgeMonoAt pq r)).d pq' pq = 0 :=
  HasEdgeMonoAt.zero _

/-- The monomorphism `E_{r+1}^{pq} ⟶ E_r^{pq}` if the differentials into `pq` on the page `r` are
zero. -/
noncomputable def edgeMonoStep (pq : ι) (r r' : ℤ) [E.HasEdgeMonoAt pq r]
    (hrr' : r + 1 = r' := by lia) :
  (E.page r' (by have := E.le₀_of_hasEdgeMonoAt pq r; lia)).X pq ⟶
    (E.page r (E.le₀_of_hasEdgeMonoAt pq r)).X pq :=
  (E.iso r r' pq hrr' (E.le₀_of_hasEdgeMonoAt pq r)).inv ≫
    ((E.page r (E.le₀_of_hasEdgeMonoAt pq r)).isoHomologyπ _ pq rfl (by simp)).inv ≫
    (E.page r (E.le₀_of_hasEdgeMonoAt pq r)).iCycles pq

/-- `E.edgeMonoStep pq r r'` is a monomorphism. -/
instance (pq : ι) (r r' : ℤ) (hrr' : r + 1 = r') [E.HasEdgeMonoAt pq r] :
    Mono (E.edgeMonoStep pq r r' hrr') := by
  dsimp [edgeMonoStep]
  infer_instance

/-- The differentials from the position `pq` on the page `r` of `E` are zero. -/
class HasEdgeEpiAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential out of `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq pq' = 0

/-- If `E.HasEdgeEpiAt pq r`, then `r` is a page of `E`. -/
lemma le₀_of_hasEdgeEpiAt (pq : ι) (r : ℤ) [E.HasEdgeEpiAt pq r] :
    r₀ ≤ r :=
  HasEdgeEpiAt.le (E := E) (pq := pq)

/-- If `E.HasEdgeEpiAt pq r`, then the differentials from `pq` on the page `r` are zero. -/
@[simp]
lemma d_eq_zero_of_hasEdgeEpiAt (pq pq' : ι) (r : ℤ) [E.HasEdgeEpiAt pq r] :
    (E.page r (E.le₀_of_hasEdgeEpiAt pq r)).d pq pq' = 0 :=
  HasEdgeEpiAt.zero _

/-- The epimorphism `E_r^{pq} ⟶ E_{r+1}^{pq}` if the differentials from `pq` on the page `r` are
zero. -/
noncomputable def edgeEpiStep (pq : ι) (r r' : ℤ) [E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
  (E.page r (E.le₀_of_hasEdgeEpiAt pq r)).X pq ⟶ (E.page r'
    (by have := E.le₀_of_hasEdgeEpiAt pq r; lia)).X pq :=
    (E.page r (E.le₀_of_hasEdgeEpiAt pq r)).pOpcycles pq ≫
      ((E.page r (E.le₀_of_hasEdgeEpiAt pq r) ).isoHomologyι pq _ rfl (by simp)).inv ≫
      (E.iso r r' pq hrr' (E.le₀_of_hasEdgeEpiAt pq r)).hom

/-- `E.edgeEpiStep pq r r'` is an epimorphism. -/
instance (pq : ι) (r r' : ℤ) (hrr' : r + 1 = r') [E.HasEdgeEpiAt pq r] :
    Epi (E.edgeEpiStep pq r r' hrr') := by
  dsimp [edgeEpiStep]
  infer_instance

/-- `E.edgeEpiStep` followed by `E.edgeMonoStep` is the identity. -/
@[reassoc (attr := simp)]
lemma edgeEpiStep_edgeMonoStep (pq : ι) (r r' : ℤ) [E.HasEdgeMonoAt pq r] [E.HasEdgeEpiAt pq r]
    (hrr' : r + 1 = r' := by lia) :
    E.edgeEpiStep pq r r' hrr' ≫ E.edgeMonoStep pq r r' hrr' = 𝟙 _ := by
  have := E.le₀_of_hasEdgeEpiAt pq r
  simp [edgeEpiStep, edgeMonoStep,
    ← cancel_mono ((E.page r).isoHomologyπ _ pq rfl (by simp)).hom,
    ← cancel_mono ((E.page r).isoHomologyι pq _ rfl (by simp)).hom,
    ← cancel_mono ((E.page r).iCyclesIso pq _ rfl (by simp)).inv,
    HomologicalComplex.iCyclesIso_hom_inv_id, comp_id, id_comp,
    HomologicalComplex.isoHomologyπ_hom, HomologicalComplex.isoHomologyπ_inv_hom_id,
    HomologicalComplex.isoHomologyι_hom, HomologicalComplex.isoHomologyι_inv_hom_id,
    HomologicalComplex.homology_π_ι, HomologicalComplex.iCyclesIso_inv_hom_id_assoc,
    assoc, Iso.hom_inv_id_assoc]

/-- The set of the pages from which on all differentials into `pq` are zero. -/
def hasEdgeMonoSet (pq : ι) : Set ℤ :=
  fun r ↦ r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeMonoAt pq r'

/-- The set of the pages from which on all differentials from `pq` are zero. -/
def hasEdgeEpiSet (pq : ι) : Set ℤ :=
  fun r ↦ r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeEpiAt pq r'

end SpectralSequence

end CategoryTheory
