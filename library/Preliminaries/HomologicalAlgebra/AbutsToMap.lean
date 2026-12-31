/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/AbutsToMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.AbutsTo
public import Preliminaries.HomologicalAlgebra.Transport

/-!
# The image of an abutment under an exact functor

## Main results

* `CategoryTheory.SpectralSequence.AbutsTo.map`: if `E` abuts to `H`, then the image of `E` under
  an exact functor abuts to the image of `H`.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- If a spectral sequence has an infinity page at `pq`, then so has its image under an additive
functor that preserves homology. -/
theorem hasPageInfinityAt_map {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (pq : κ) [E.HasPageInfinityAt pq] :
    (E.map F).HasPageInfinityAt pq := by
  constructor
  · obtain ⟨r, hr⟩ := E.nonempty_hasEdgeMonoSet pq
    refine ⟨r, hr.1, fun r' hrr' ↦ ?_⟩
    have := hr.2 r' hrr'
    refine ⟨E.le₀_of_hasEdgeMonoAt pq r', fun pq' ↦ ?_⟩
    change F.map ((E.page r' (E.le₀_of_hasEdgeMonoAt pq r')).d pq' pq) = 0
    rw [E.d_eq_zero_of_hasEdgeMonoAt pq' pq r', F.map_zero]
  · obtain ⟨r, hr⟩ := E.nonempty_hasEdgeEpiSet pq
    refine ⟨r, hr.1, fun r' hrr' ↦ ?_⟩
    have := hr.2 r' hrr'
    refine ⟨E.le₀_of_hasEdgeEpiAt pq r', fun pq' ↦ ?_⟩
    change F.map ((E.page r' (E.le₀_of_hasEdgeEpiAt pq r')).d pq pq') = 0
    rw [E.d_eq_zero_of_hasEdgeEpiAt pq pq' r', F.map_zero]

/-- The image of a quotient of nested subobjects under a functor that preserves homology is the
quotient of the images. -/
private theorem nonempty_iso_cokernel_ofLE_map [F.PreservesMonomorphisms] {A : C}
    {X Y : Subobject A} (h : X ≤ Y)
    (h' : Subobject.mk (F.map X.arrow) ≤ Subobject.mk (F.map Y.arrow)) :
    Nonempty (F.obj (cokernel (Subobject.ofLE X Y h)) ≅ cokernel (Subobject.ofLE _ _ h')) := by
  have := Functor.PreservesHomology.preservesCokernel F (Subobject.ofLE X Y h)
  refine ⟨PreservesCokernel.iso F _ ≪≫ cokernel.mapIso _ _
    (Subobject.underlyingIso (F.map X.arrow)).symm
    (Subobject.underlyingIso (F.map Y.arrow)).symm ?_⟩
  rw [← cancel_mono (Subobject.mk (F.map Y.arrow)).arrow, Category.assoc, Category.assoc,
    Subobject.ofLE_arrow, Iso.symm_hom, Iso.symm_hom, Subobject.underlyingIso_arrow,
    Subobject.underlyingIso_arrow, ← F.map_comp, Subobject.ofLE_arrow]

/-- If the spectral sequence `E` abuts to `H`, then its image under an additive functor `F` that
preserves homology and monomorphisms abuts to `n ↦ F(H n)`. -/
theorem AbutsTo.map [F.PreservesMonomorphisms] {r₀ : ℤ}
    {E : CohomologicalSpectralSequence C r₀} {H : ℤ → C} (hE : AbutsTo E H) :
    AbutsTo (E.map F) (fun n ↦ F.obj (H n)) := by
  obtain ⟨hinf, G, hG, hbounds, hgr⟩ := hE
  have hinf' : ∀ p q : ℤ, (E.map F).HasPageInfinityAt (p, q) := fun p q ↦
    have := hinf p q; hasPageInfinityAt_map F E (p, q)
  have hle : ∀ n p p', p ≤ p' →
      Subobject.mk (F.map (G n p').arrow) ≤ Subobject.mk (F.map (G n p).arrow) := fun n p p' hp ↦
    Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE _ _ (hG n hp)))
      (by rw [← F.map_comp, Subobject.ofLE_arrow])
  refine ⟨hinf', fun n p ↦ Subobject.mk (F.map (G n p).arrow), fun n p p' hp ↦ ?_,
    fun n ↦ ?_, fun p q ↦ ?_⟩
  · exact hle n p p' hp
  · obtain ⟨a, b, hab, ha, hb⟩ := hbounds n
    refine ⟨a, b, hab, ?_, ?_⟩
    · have : IsIso (G n a).arrow := (Subobject.isIso_arrow_iff_eq_top (G n a)).mpr ha
      exact (Subobject.isIso_iff_mk_eq_top _).mp (Functor.map_isIso F _)
    · rw [Subobject.mk_eq_bot_iff_zero, hb, Subobject.bot_arrow, F.map_zero]
  · obtain ⟨eInf⟩ := hgr p q
    have := hinf p q
    have := hinf' p q
    set r := max (E.rMin (p, q)) ((E.map F).rMin (p, q))
    have : E.HasEdgeMonoAtFrom (p, q) r := ⟨(E.rToMin_LE_rMin _).trans (le_max_left _ _)⟩
    have : E.HasEdgeEpiAtFrom (p, q) r := ⟨(E.rFromMin_LE_rMin _).trans (le_max_left _ _)⟩
    have : (E.map F).HasEdgeMonoAtFrom (p, q) r :=
      ⟨((E.map F).rToMin_LE_rMin _).trans (le_max_right _ _)⟩
    have : (E.map F).HasEdgeEpiAtFrom (p, q) r :=
      ⟨((E.map F).rFromMin_LE_rMin _).trans (le_max_right _ _)⟩
    exact ⟨(E.map F).pageInfinityIso (p, q) r ≪≫ F.mapIso (E.pageInfinityIso (p, q) r).symm ≪≫
      F.mapIso eInf ≪≫ (nonempty_iso_cokernel_ofLE_map F _ _).some⟩

end CategoryTheory.SpectralSequence
