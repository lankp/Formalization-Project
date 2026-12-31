/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedFunctorOfAnAcyclicComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedCoEdgeIso
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Left exact functors and complexes of acyclic objects with acyclic cohomology

Let `T` be an additive left exact functor of abelian categories, and let `K` be a cochain complex
such that its terms and its cohomology objects are `T`-acyclic. Then `Hⁿ(T(K)) ⟶ T(Hⁿ(K))` is an
isomorphism in all degrees.

## Main definitions

* `DCAG.Cohomology.RightDerivedCoEdge.boundariesToCycles`: the inclusion of the boundaries into the
  cycles, with the boundaries as the quotient of the preceding term by its cycles.
* `DCAG.Cohomology.RightDerivedCoEdge.homologyIsoMapHomologyOfAcyclic`: the isomorphism
  `Hⁿ(T(K)) ≅ T(Hⁿ(K))`.

## Main results

* `DCAG.Cohomology.RightDerivedCoEdge.shortExact_cycles`,
  `DCAG.Cohomology.RightDerivedCoEdge.shortExact_boundaries`: the exact sequences of the cycles and
  of the boundaries.
* `DCAG.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_of_isColimit`: the morphism
  `Hⁱ(T(K)) ⟶ T(Hⁱ(K))` is an isomorphism if `T` preserves the cokernel that defines `Hⁱ(K)`.
* `DCAG.Cohomology.RightDerivedCoEdge.acyclic_cycles`: the cycles of `K` are `T`-acyclic.
* `DCAG.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_of_acyclic`: the morphism
  `Hⁿ(T(K)) ⟶ T(Hⁿ(K))` is an isomorphism.

## References

* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits DCAG.RightDerivedComp

universe w v₁ v₂ u₁ u₂

namespace DCAG.Cohomology.RightDerivedCoEdge

variable {ι : Type w} {c : ComplexShape ι}
  {D : Type u₁} [Category.{v₁} D] [Abelian D]
  {E : Type u₂} [Category.{v₂} E] [Abelian E]

/-! ### The boundaries of a homological complex -/

section Boundaries

variable (K : HomologicalComplex D c)

/-- The composite `Zⁱ ⟶ Kⁱ ⟶ Zʲ` is zero. -/
@[reassoc]
lemma iCycles_comp_toCycles (i j : ι) : K.iCycles i ≫ K.toCycles i j = 0 := by
  rw [← cancel_mono (K.iCycles j), Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.iCycles_d, zero_comp]

/-- The cycles `Zⁱ` are the kernel of `Kⁱ ⟶ Zʲ`. -/
def cyclesIsKernelToCycles (i j : ι) (hij : c.Rel i j) :
    IsLimit (KernelFork.ofι (K.iCycles i) (iCycles_comp_toCycles K i j)) :=
  isKernelOfComp (K.iCycles j) (K.d i j) (K.cyclesIsKernel i j (c.next_eq' hij))
    (iCycles_comp_toCycles K i j) (K.toCycles_i i j)

/-- The sequence `0 ⟶ Zⁱ ⟶ Kⁱ ⟶ Kⁱ/Zⁱ ⟶ 0` is exact. -/
lemma shortExact_cycles (i : ι) :
    (ShortComplex.mk (K.iCycles i) (cokernel.π (K.iCycles i))
      (cokernel.condition (K.iCycles i))).ShortExact :=
  ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)⟩

/-- The morphism `Kⁱ/Zⁱ ⟶ Zʲ` given by the differential. -/
def boundariesToCycles (i j : ι) : cokernel (K.iCycles i) ⟶ K.cycles j :=
  cokernel.desc _ (K.toCycles i j) (iCycles_comp_toCycles K i j)

/-- The composite `Kⁱ ⟶ Kⁱ/Zⁱ ⟶ Zʲ` is given by the differential. -/
@[reassoc (attr := simp)]
lemma π_comp_boundariesToCycles (i j : ι) :
    cokernel.π (K.iCycles i) ≫ boundariesToCycles K i j = K.toCycles i j :=
  cokernel.π_desc _ _ _

/-- The morphism `Kⁱ/Zⁱ ⟶ Zʲ` is a monomorphism. -/
lemma mono_boundariesToCycles (i j : ι) (hij : c.Rel i j) : Mono (boundariesToCycles K i j) :=
  (ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles i) (K.toCycles i j) (iCycles_comp_toCycles K i j))
    (cyclesIsKernelToCycles K i j hij)).mono_cokernelDesc

/-- The composite `Kⁱ/Zⁱ ⟶ Zʲ ⟶ Hʲ` is zero. -/
@[reassoc]
lemma boundariesToCycles_comp_homologyπ (i j : ι) :
    boundariesToCycles K i j ≫ K.homologyπ j = 0 := by
  rw [← cancel_epi (cokernel.π (K.iCycles i)), comp_zero, π_comp_boundariesToCycles_assoc,
    HomologicalComplex.toCycles_comp_homologyπ]

/-- The cohomology `Hʲ` is the cokernel of `Kⁱ/Zⁱ ⟶ Zʲ`. -/
def homologyIsCokernelBoundaries (i j : ι) (hij : c.Rel i j) :
    IsColimit (CokernelCofork.ofπ (K.homologyπ j) (boundariesToCycles_comp_homologyπ K i j)) :=
  isCokernelOfComp (cokernel.π (K.iCycles i)) (K.toCycles i j)
    (K.homologyIsCokernel i j (c.prev_eq' hij)) _ (π_comp_boundariesToCycles K i j)

/-- The sequence `0 ⟶ Kⁱ/Zⁱ ⟶ Zʲ ⟶ Hʲ ⟶ 0` is exact. -/
@[sga "4½ Etat_0 1.3.2" "partial"]
lemma shortExact_boundaries (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk (boundariesToCycles K i j) (K.homologyπ j)
      (boundariesToCycles_comp_homologyπ K i j)).ShortExact :=
  have := mono_boundariesToCycles K i j hij
  ⟨ShortComplex.exact_of_g_is_cokernel _ (homologyIsCokernelBoundaries K i j hij)⟩

end Boundaries

/-! ### Invertibility of the comparison on cohomology -/

/-- If `T(Hⁱ(K))` is the cokernel of `T(Kʲ) ⟶ T(Zⁱ)`, then the morphism `Hⁱ(T(K)) ⟶ T(Hⁱ(K))` is an
isomorphism. -/
theorem isIso_homologyToMapHomology_of_isColimit (T : D ⥤ E) [T.Additive]
    [PreservesFiniteLimits T] (K : HomologicalComplex D c) (i j : ι)
    (hc : IsColimit (CokernelCofork.ofπ (T.map (K.homologyπ i))
      (show T.map (K.toCycles j i) ≫ T.map (K.homologyπ i) = 0 by
        rw [← T.map_comp, HomologicalComplex.toCycles_comp_homologyπ, T.map_zero]))) :
    IsIso (homologyToMapHomology T K i) := by
  have w : T.map (K.toCycles j i) ≫ (mapCyclesIso T K i).hom ≫
      ((T.mapHomologicalComplex c).obj K).homologyπ i = 0 := by
    rw [← toCycles_comp_mapCyclesIso_inv T K j i, Category.assoc, Iso.inv_hom_id_assoc,
      HomologicalComplex.toCycles_comp_homologyπ]
  have hπ : T.map (K.homologyπ i) ≫ hc.desc (CokernelCofork.ofπ _ w) =
      (mapCyclesIso T K i).hom ≫ ((T.mapHomologicalComplex c).obj K).homologyπ i :=
    Cofork.IsColimit.π_desc hc
  have hepi : Epi (T.map (K.homologyπ i)) := epi_of_isColimit_cofork hc
  refine ⟨hc.desc (CokernelCofork.ofπ _ w), ?_, ?_⟩
  · rw [← cancel_epi (((T.mapHomologicalComplex c).obj K).homologyπ i),
      homologyπ_comp_homologyToMapHomology_assoc, Category.comp_id, hπ, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (T.map (K.homologyπ i)), Category.comp_id, ← Category.assoc, hπ,
      Category.assoc, homologyπ_comp_homologyToMapHomology, Iso.hom_inv_id_assoc]

/-! ### Acyclicity of the cycles -/

section Acyclic

variable [EnoughInjectives D] (T : D ⥤ E) [T.Additive] [PreservesFiniteLimits T]

omit [PreservesFiniteLimits T] in
/-- An object isomorphic to a `T`-acyclic one is `T`-acyclic. -/
lemma acyclic_of_iso {X Y : D} (e : X ≅ Y) (h : acyclic T X) : acyclic T Y :=
  fun n hn ↦ (h n hn).of_iso ((T.rightDerived n).mapIso e).symm

/-- Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be an exact sequence. If `X₁` and `X₃` are `T`-acyclic, then so is
`X₂`, and the image of the sequence under `T` is exact. -/
lemma acyclic_shortExact_X₂ (S : ShortComplex D) (hS : S.ShortExact)
    (h₁ : acyclic T S.X₁) (h₃ : acyclic T S.X₃) :
    acyclic T S.X₂ ∧ (S.map T).ShortExact := by
  let _ := HasDerivedCategory.standard D
  let _ := HasDerivedCategory.standard E
  obtain ⟨h₂, hse⟩ := (Functor.rightAcyclic_and_shortExact_map_of_shortExact T S hS).1
    ((rightAcyclic_iff_acyclic T S.X₁).2 h₁) ((rightAcyclic_iff_acyclic T S.X₃).2 h₃)
  exact ⟨(rightAcyclic_iff_acyclic T S.X₂).1 h₂, hse⟩

variable (K : CochainComplex D ℕ) (hX : ∀ q, acyclic T (K.X q))
  (hH : ∀ q, acyclic T (K.homology q))

include hX hH in
/-- If the terms and the cohomology objects of `K` are `T`-acyclic, then so are the cycles. -/
lemma acyclic_cycles (n : ℕ) : acyclic T (K.cycles n) := by
  induction n with
  | zero => exact acyclic_of_iso T (CochainComplex.isoHomologyπ₀ K).symm (hH 0)
  | succ n ih =>
    exact (acyclic_shortExact_X₂ T _ (shortExact_boundaries K n (n + 1) rfl)
      (acyclic_shortExact T _ (shortExact_cycles K n) ih (hX n)).1 (hH (n + 1))).1

include hX hH in
/-- If the terms and the cohomology objects of `K` are `T`-acyclic, then so is `Kⁿ/Zⁿ`, and
`T(Kⁿ) ⟶ T(Kⁿ/Zⁿ)` is an epimorphism. -/
lemma acyclic_boundaries (n : ℕ) :
    acyclic T (cokernel (K.iCycles n)) ∧ Epi (T.map (cokernel.π (K.iCycles n))) :=
  have h := acyclic_shortExact T _ (shortExact_cycles K n) (acyclic_cycles T K hX hH n) (hX n)
  ⟨h.1, h.2.epi_g⟩

include hX hH in
/-- If the terms and the cohomology objects of `K` are `T`-acyclic, then the morphism
`Hⁿ(T(K)) ⟶ T(Hⁿ(K))` is an isomorphism. -/
theorem isIso_homologyToMapHomology_of_acyclic (n : ℕ) :
    IsIso (homologyToMapHomology T K n) := by
  obtain _ | n := n
  · exact isIso_homologyToMapHomology_zero T K
  · obtain ⟨hB, hepi⟩ := acyclic_boundaries T K hX hH n
    have hTH : IsColimit (CokernelCofork.ofπ (T.map (K.homologyπ (n + 1)))
        (show T.map (boundariesToCycles K n (n + 1)) ≫ T.map (K.homologyπ (n + 1)) = 0 by
          rw [← T.map_comp, boundariesToCycles_comp_homologyπ, T.map_zero])) :=
      (acyclic_shortExact_X₂ T _ (shortExact_boundaries K n (n + 1) rfl) hB
        (hH (n + 1))).2.gIsCokernel
    exact isIso_homologyToMapHomology_of_isColimit T K (n + 1) n
      (isCokernelEpiComp hTH (T.map (cokernel.π (K.iCycles n)))
        (by rw [← T.map_comp, π_comp_boundariesToCycles]))

include hX hH in
/-- The isomorphism `Hⁿ(T(K)) ≅ T(Hⁿ(K))` for a complex `K` such that its terms and its cohomology
objects are `T`-acyclic. -/
def homologyIsoMapHomologyOfAcyclic (n : ℕ) :
    ((T.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n ≅
      T.obj (K.homology n) :=
  have := isIso_homologyToMapHomology_of_acyclic T K hX hH n
  asIso (homologyToMapHomology T K n)

end Acyclic

end DCAG.Cohomology.RightDerivedCoEdge

end
