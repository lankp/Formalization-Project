/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/DistinguishedTriangles.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/LocalNature.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/Representatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on complexes in an
abelian category of three files, with a definition for the condition on the cohomology.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology

/-!
# Approximations of a complex in the degrees `≥ m`

Let `α : P ⟶ L` be a morphism of complexes in an abelian category and `m` an integer. This file is
about the condition that `H^j(α)` is an isomorphism for `j > m` and an epimorphism for `j = m`. It
is the condition in the definition of an `m`-pseudo-coherent complex.

## Main definitions

* `CochainComplex.IsApproximation`: the condition.

## Main results

* `CochainComplex.IsApproximation.comp`, `CochainComplex.IsApproximation.of_comp`: composites.
* `CochainComplex.IsApproximation.map`: the image under an exact functor.
* `CochainComplex.IsApproximation.shift`: the shift.
* `CochainComplex.isApproximation_ιStupidTrunc`: the stupid truncation in the degrees `≥ m`.
* `CochainComplex.IsApproximation.exists_mappingCone`: the cones of a square that commutes up to
  homotopy.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

namespace CochainComplex

variable {A : Type*} [Category* A] [Abelian A] {P Q K L M : CochainComplex A ℤ}

/-- The morphism `α : P ⟶ L` is an approximation of `L` in the degrees `≥ m`: it is an isomorphism
on the cohomology in the degrees `> m` and an epimorphism in the degree `m`. -/
def IsApproximation (α : P ⟶ L) (m : ℤ) : Prop :=
  (∀ j : ℤ, m < j → IsIso (homologyMap α j)) ∧ Epi (homologyMap α m)

/-- A quasi-isomorphism is an approximation in all degrees. -/
theorem isApproximation_of_quasiIso (α : P ⟶ L) [QuasiIso α] (m : ℤ) : IsApproximation α m :=
  have h (j : ℤ) : IsIso (homologyMap α j) :=
    (quasiIsoAt_iff_isIso_homologyMap α j).1 inferInstance
  ⟨fun j _ ↦ h j, have := h m; inferInstance⟩

namespace IsApproximation

variable {α : P ⟶ L} {m : ℤ}

/-- An approximation in the degrees `≥ m` is one in the degrees `≥ n` for `n ≥ m`. -/
theorem mono (h : IsApproximation α m) {n : ℤ} (hn : m ≤ n) : IsApproximation α n :=
  ⟨fun j hj ↦ h.1 j (hn.trans_lt hj), by
    obtain rfl | hn := hn.eq_or_lt
    · exact h.2
    · have := h.1 n hn
      infer_instance⟩

/-- The composite of two approximations is one. -/
theorem comp (h : IsApproximation α m) {β : L ⟶ M} (h' : IsApproximation β m) :
    IsApproximation (α ≫ β) m := by
  refine ⟨fun j hj ↦ ?_, ?_⟩ <;> rw [homologyMap_comp]
  · have := h.1 j hj
    have := h'.1 j hj
    infer_instance
  · have := h.2
    have := h'.2
    exact epi_comp _ _

/-- The composite of an approximation with a quasi-isomorphism is one. -/
theorem comp_quasiIso (h : IsApproximation α m) (β : L ⟶ M) [QuasiIso β] :
    IsApproximation (α ≫ β) m :=
  h.comp (isApproximation_of_quasiIso β m)

/-- The composite of an approximation and an isomorphism is an approximation. -/
theorem comp_iso (h : IsApproximation α m) (e : L ≅ M) : IsApproximation (α ≫ e.hom) m :=
  h.comp_quasiIso e.hom

/-- If `α ≫ β` is an approximation in the degrees `≥ m` and `H^j(β)` is an isomorphism for `j ≥ m`,
then `α` is an approximation in the degrees `≥ m`. -/
theorem of_comp_of_isIso {β : L ⟶ M} (h : IsApproximation (α ≫ β) m)
    (hβ : ∀ j, m ≤ j → IsIso (homologyMap β j)) : IsApproximation α m := by
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have := hβ j hj.le
    have := h.1 j hj
    rw [homologyMap_comp] at this
    exact IsIso.of_isIso_comp_right _ (homologyMap β j)
  · have := hβ m le_rfl
    have := h.2
    rw [homologyMap_comp] at this
    exact (epi_comp_iff_of_isIso _ (homologyMap β m)).1 this

/-- If `β` is a quasi-isomorphism and `α ≫ β` is an approximation, then so is `α`. -/
theorem of_comp {β : L ⟶ M} [QuasiIso β] (h : IsApproximation (α ≫ β) m) : IsApproximation α m :=
  h.of_comp_of_isIso fun j _ ↦ (quasiIsoAt_iff_isIso_homologyMap β j).1 inferInstance

/-- A morphism that is homotopic to an approximation is one. -/
theorem of_homotopy (h : IsApproximation α m) {β : P ⟶ L} (H : Homotopy α β) :
    IsApproximation β m :=
  ⟨fun j hj ↦ H.homologyMap_eq j ▸ h.1 j hj, H.homologyMap_eq m ▸ h.2⟩

/-- An exact functor preserves approximations. -/
theorem map {B : Type*} [Category* B] [Abelian B] (h : IsApproximation α m) (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsApproximation ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α) m := by
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have := h.1 j hj
    exact (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso F)
      ((shortComplexFunctor A (ComplexShape.up ℤ) j).map α)).2
      (inferInstanceAs (IsIso (F.map (homologyMap α j))))
  · have := h.2
    exact (NatIso.epi_map_iff (ShortComplex.homologyFunctorIso F)
      ((shortComplexFunctor A (ComplexShape.up ℤ) m).map α)).2
      (inferInstanceAs (Epi (F.map (homologyMap α m))))

/-- The shift by `n` of an approximation in the degrees `≥ m` is one in the degrees `≥ m - n`. -/
theorem shift (h : IsApproximation α m) (n : ℤ) : IsApproximation (α⟦n⟧') (m - n) :=
  ⟨fun j hj ↦ (NatIso.isIso_map_iff (ShiftSequence.shiftIso A n j (n + j) rfl) α).2
      (h.1 (n + j) (by lia)),
    (NatIso.epi_map_iff (ShiftSequence.shiftIso A n (m - n) m (by lia)) α).2 h.2⟩

end IsApproximation

/-- The inclusion of the stupid truncation in the degrees `≥ m` is an approximation in these
degrees. -/
theorem isApproximation_ιStupidTrunc (K : CochainComplex A ℤ) (m : ℤ) :
    IsApproximation (K.ιStupidTrunc (ComplexShape.embeddingUpIntGE m)) m :=
  ⟨fun j hj ↦ isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE K m j hj,
    epi_homologyMap_ιStupidTrunc_embeddingUpIntGE K m⟩

/-! ### Mapping cones -/

section Cone

/-- The morphism of the long exact sequences of a homological functor that a morphism of
distinguished triangles induces. -/
private noncomputable abbrev mapHomologySequence {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
    [Pretriangulated D]
    (H : D ⥤ A) [H.ShiftSequence ℤ] {S T : Triangle D} (φ : S ⟶ T) (n : ℤ) :
    H.homologySequenceComposableArrows₅ S n (n + 1) rfl ⟶
      H.homologySequenceComposableArrows₅ T n (n + 1) rfl :=
  ComposableArrows.homMk₅ ((H.shift n).map φ.hom₁) ((H.shift n).map φ.hom₂)
    ((H.shift n).map φ.hom₃) ((H.shift (n + 1)).map φ.hom₁) ((H.shift (n + 1)).map φ.hom₂)
    ((H.shift (n + 1)).map φ.hom₃) ((CommSq.mk φ.comm₁).map (H.shift n)).w
    ((CommSq.mk φ.comm₂).map (H.shift n)).w (H.homologySequenceδ_naturality φ n (n + 1) rfl).symm
    ((CommSq.mk φ.comm₁).map (H.shift (n + 1))).w ((CommSq.mk φ.comm₂).map (H.shift (n + 1))).w

/-- The approximations in the homotopy category. -/
theorem isApproximation_iff_shift_map (α : P ⟶ K) (m : ℤ) : IsApproximation α m ↔
    (∀ j, m < j → IsIso (((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0).shift j).map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α))) ∧
    Epi (((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0).shift m).map
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α)) :=
  and_congr (forall₂_congr fun j _ ↦
      (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors A _ j) α).symm)
    (NatIso.epi_map_iff (HomotopyCategory.homologyFunctorFactors A _ m) α).symm

/-- Let `γ ≫ β` and `α ≫ f` be homotopic. If `α` is an approximation in the degrees `≥ m + 1` and
`β` is one in the degrees `≥ m`, then the cone of `γ` approximates the cone of `f` in the degrees
`≥ m`. -/
theorem IsApproximation.exists_mappingCone {γ : P ⟶ Q} {f : K ⟶ L} {α : P ⟶ K} {β : Q ⟶ L}
    (h : Homotopy (γ ≫ β) (α ≫ f)) {m : ℤ} (hα : IsApproximation α (m + 1))
    (hβ : IsApproximation β m) :
    ∃ c : mappingCone γ ⟶ mappingCone f, IsApproximation c m := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0
  have hS := HomotopyCategory.mappingCone_triangleh_distinguished γ
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished f
  let φ := completeDistinguishedTriangleMorphism _ _ hS hT (q.map α) (q.map β)
    ((q.map_comp _ _).symm.trans ((HomotopyCategory.eq_of_homotopy _ _ h).trans (q.map_comp _ _)))
  obtain ⟨c, hc⟩ := q.map_surjective φ.hom₃
  have exS (n : ℤ) := H.homologySequenceComposableArrows₅_exact _ hS n (n + 1) rfl
  have exT (n : ℤ) := H.homologySequenceComposableArrows₅_exact _ hT n (n + 1) rfl
  have hα' (j : ℤ) (hj : m < j) := ((isApproximation_iff_shift_map α j).1 (hα.mono hj)).2
  have hα := (isApproximation_iff_shift_map α _).1 hα
  have hβ := (isApproximation_iff_shift_map β m).1 hβ
  refine ⟨c, (isApproximation_iff_shift_map c m).2 ⟨fun j hj ↦ ?_, ?_⟩⟩ <;> rw [hc]
  · have := hβ.1 (j + 1) (by lia)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 0) (by lia) (exS j) (exT j)
      (mapHomologySequence H φ j) 0 1 2 3 4 rfl rfl rfl rfl rfl (hα' j hj) (hβ.1 j hj)
      (hα.1 (j + 1) (by lia))
      (inferInstance : Mono ((H.shift (j + 1)).map (q.map β)))
  · have := hβ.1 (m + 1) (by lia)
    exact Abelian.epi_of_epi_of_epi_of_mono ((ComposableArrows.natAddLEFunctor
        (show 1 + 3 ≤ 5 by lia)).map (mapHomologySequence H φ m))
      (ComposableArrows.natAddLEFunctor_obj_exact _ (exS m))
      (ComposableArrows.natAddLEFunctor_obj_exact _ (exT m)) hβ.2
      (hα' (m + 1) (by lia)) (inferInstance : Mono ((H.shift (m + 1)).map (q.map β)))

end Cone

end CochainComplex

end
