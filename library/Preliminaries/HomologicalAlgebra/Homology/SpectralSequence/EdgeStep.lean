/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/SpectralSequence/EdgeStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Edge maps of a spectral sequence

Port of `Mathlib/Algebra/Homology/SpectralSequence/EdgeStep.lean` from mathlib#25848 (Joël Riou,
head 2f4d873c95, not yet merged; Copyright (c) 2025 Joël Riou, released under the Apache 2.0
license); delete when the pin includes it. Names, statements and namespace are upstream's;
proofs may differ (the upstream `set_option` workarounds are not used).
**Everything in this file is temporary and is expected to be deleted** when the pin includes
mathlib#25848.

For a spectral sequence `E : SpectralSequence C c r₀` (Mathlib, any index type, shape family and
starting page) and a position `pq` on the page `r`, `E.HasEdgeMonoAt pq r` says that every
differential into `pq` on the page `r` vanishes; then `E_{r+1}^{pq}` is the kernel of the
differential out of `pq`, and `E.edgeMonoStep pq r r' : E_{r'}^{pq} ⟶ E_r^{pq}` (`r' = r + 1`) is
the corresponding monomorphism (`edgeMonoStepShortComplex_exact`: `E_{r+1} → E_r → E_r^{next}` is
exact). Dually `E.HasEdgeEpiAt pq r` and `E.edgeEpiStep pq r r' : E_r^{pq} ⟶ E_{r'}^{pq}`
(`edgeEpiStepShortComplex_exact`: `E_r^{prev} → E_r → E_{r+1}` is exact); when both hold the two
maps are inverse isomorphisms (`edgeMonoStep_edgeEpiStep`, `edgeEpiStep_edgeMonoStep`).
`hasEdgeMonoSet`/`hasEdgeEpiSet` collect the pages from which all differentials into/out of `pq`
vanish (the input of `HasPageInfinityAt` in `PageInfinity`), and `isIso_hom_of_GE` says that a
morphism of spectral sequences which is an isomorphism on one page is one on every later page.

Everything in upstream's file is ported, including the four `*HomologyData*_compatibility`
lemmas. Upstream's six `set_option backward.isDefEq.respectTransparency false in` are avoided:
the two `_exact` lemmas go through `HomologicalComplex.cyclesIsKernel`/`opcyclesIsCokernel`
(stated with `K.d`, so that no `subst` is needed and both forks have the same shape), and the
compatibility lemmas cross the `sc'`/`K` boundary once, through an explicit expression of
`left.i`/`right.p` in terms of `cyclesIsoSc'`/`opcyclesIsoSc'`. Upstream's `isIso_hom_succ`
carries a `change`-based `have` ("this should already be an instance"); at the pin it is an
instance (`IsIso (homologyMap φ i)`), so the `have` is dropped.

Two of the compatibility lemmas (`leftHomologyData_π_edgeMonoStep_compatibility`,
`rightHomologyData_ι_edgeEpiStep_compatibility`) are used by upstream's spectral objects
(`Mathlib/Algebra/Homology/SpectralObject/PageInfinity.lean` of the same pull request), the
route planned for Stacks §12.24–12.25; that is why the whole file is ported. One attribute
differs from upstream: `rightHomologyData_p_edgeMonoStep_compatibility` and
`leftHomologyData_i_edgeEpiStep_compatibility` carry `@[simp]` instead of
`@[reassoc (attr := simp)]`. Their left-hand sides `edgeMonoStep ≫ right.p`, `left.i ≫ edgeEpiStep`
compose across the defeq boundary `(sc' …).X₂ ≡ (E.page r _).X pq'` (unfolding `sc'`), so
without upstream's `set_option backward.isDefEq.respectTransparency false` `reassoc` cannot
re-associate them: the generated `_assoc` variants stay left-associated (never match a goal)
and the `simpNF` linter rejects them as `simp`-provable. The statements are upstream's.

In the language of the towers `B_r ⊆ Z_r ⊆ E_{r₀}` of Stacks 011N
(`Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower`), `HasEdgeMonoAt pq r` gives
`B_{r+1} = B_r`
and `edgeMonoStep` is `Z_{r+1}/B_r ⊆ Z_r/B_r`; `HasEdgeEpiAt pq r` gives `Z_{r+1} = Z_r` and
`edgeEpiStep` is `Z_r/B_r ↠ Z_r/B_{r+1}`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

namespace SpectralSequence

variable (E E' : SpectralSequence C c r₀)

/-- This means that the differential to an object E_r^{p,q} is zero (both r and (p,q) fixed) -/
class HasEdgeMonoAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential into `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq' pq = 0

/-- The page `r` exists when `E.HasEdgeMonoAt pq r`. -/
lemma le₀_of_hasEdgeMonoAt (pq : ι) (r : ℤ) [E.HasEdgeMonoAt pq r] :
    r₀ ≤ r :=
  HasEdgeMonoAt.le (E := E) (pq := pq)

/-- The differentials into `pq` on the page `r` vanish when `E.HasEdgeMonoAt pq r`. -/
@[simp]
lemma d_eq_zero_of_hasEdgeMonoAt (pq' pq : ι) (r : ℤ) [E.HasEdgeMonoAt pq r] :
    (E.page r (E.le₀_of_hasEdgeMonoAt pq r)).d pq' pq = 0 :=
  HasEdgeMonoAt.zero _

/-- The monomorphism `E_{r'}^{pq} ⟶ E_r^{pq}` (`r' = r + 1`) when the differentials into `pq`
on the page `r` vanish: `E_{r'}^{pq} ≅ H_r^{pq} ≅ Z_r^{pq} ⟶ E_r^{pq}`. -/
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

/-- This means that the differential from an object E_r^{p,q} is zero (both r and (p,q) fixed) -/
class HasEdgeEpiAt (pq : ι) (r : ℤ) : Prop where
  /-- the page `r` exists -/
  le : r₀ ≤ r := by lia
  /-- every differential out of `pq` on the page `r` vanishes -/
  zero (pq' : ι) : (E.page r).d pq pq' = 0

/-- The page `r` exists when `E.HasEdgeEpiAt pq r`. -/
lemma le₀_of_hasEdgeEpiAt (pq : ι) (r : ℤ) [E.HasEdgeEpiAt pq r] :
    r₀ ≤ r :=
  HasEdgeEpiAt.le (E := E) (pq := pq)

/-- The differentials out of `pq` on the page `r` vanish when `E.HasEdgeEpiAt pq r`. -/
@[simp]
lemma d_eq_zero_of_hasEdgeEpiAt (pq pq' : ι) (r : ℤ) [E.HasEdgeEpiAt pq r] :
    (E.page r (E.le₀_of_hasEdgeEpiAt pq r)).d pq pq' = 0 :=
  HasEdgeEpiAt.zero _

/-- The epimorphism `E_r^{pq} ⟶ E_{r'}^{pq}` (`r' = r + 1`) when the differentials out of `pq`
on the page `r` vanish: `E_r^{pq} ⟶ E_r^{pq}/B_r^{pq} ≅ H_r^{pq} ≅ E_{r'}^{pq}`. -/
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

/-- The set of pages `r` from which all differentials into `pq` vanish. -/
def hasEdgeMonoSet (pq : ι) : Set ℤ  :=
  fun r => r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeMonoAt pq r'

/-- The set of pages `r` from which all differentials out of `pq` vanish. -/
def hasEdgeEpiSet (pq : ι) : Set ℤ :=
  fun r => r₀ ≤ r ∧ ∀ (r' : ℤ) (_ : r ≤ r'), E.HasEdgeEpiAt pq r'

end SpectralSequence

end CategoryTheory
