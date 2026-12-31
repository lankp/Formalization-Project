/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformProblem/LocalGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AdmissibleExtension
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.StrictTransformComparison
public import SchemeTheory.Divisors.StrictTransformOpenBase
public import SchemeTheory.MoreOnFlatness.Blowup.StrictTransformProblem.Situation
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# The strict-transform problem is local on the base

## Main definitions

* `AlgebraicGeometry.StrictTransformProblem.restrict`: the problem over a quasi-compact open of the
  base.
* `AlgebraicGeometry.StrictTransformProblem.transform`: the problem for the strict transforms over a
  blowup of the base.

## Main results

* `AlgebraicGeometry.StrictTransformProblem.isSolvable_of_local`: let the property `P` be local on
  the base. If the strict-transform problem is solvable over a quasi-compact neighbourhood of every
  point of the base, then it is solvable.

## References

* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
* [Stacks Project, Tag 080Y](https://stacks.math.columbia.edu/tag/080Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace StrictTransformProblem

/-! ### The two constructions of the blowup -/

/-- The property of the strict transform does not depend on the construction of the blowup. -/
theorem p_strictTransform_iff (D : StrictTransformProblem.{u}) {Y T : Scheme.{u}}
    (g : Y ⟶ T) (G : Y.Modules) (ℐ : T.IdealSheafData) :
    D.P (DCAG.Blowup.strictTransformMap g ℐ) (DCAG.Blowup.strictTransformModule g ℐ G) ↔
      D.P (strictTransformToBlowUp g ℐ) (strictTransformBlowUpModule g ℐ G) :=
  (D.invariant_under_iso (strictTransformToBlowUp g ℐ) (DCAG.Blowup.strictTransformMap g ℐ)
    (strictTransformBlowUpModule g ℐ G) (DCAG.Blowup.strictTransformModule g ℐ G)
    (DCAG.Blowup.strictTransformIso g ℐ) (blowUpIso ℐ)
    (by
      rw [DCAG.Blowup.strictTransformIso_hom_strictTransformMap]
      simp only [strictTransformToBlowUp, Category.assoc])
    (DCAG.Blowup.pullbackStrictTransformModuleIso g ℐ G).symm).symm

/-! ### Restriction to an open of the base -/

/-- The strict-transform problem over a quasi-compact open of the base. -/
def restrict (D : StrictTransformProblem.{u}) (W : D.S.Opens)
    (hW : IsCompact (W : Set D.S)) : StrictTransformProblem.{u} where
  S := W.toScheme
  compactSpace := isCompact_iff_compactSpace.mp hW
  quasiSeparatedSpace := W.ι.isOpenEmbedding.quasiSeparatedSpace
  X := Limits.pullback D.f W.ι
  f := pullback.snd D.f W.ι
  F := (Scheme.Modules.pullback (pullback.fst D.f W.ι)).obj D.F
  quasicoherent := inferInstance
  U := W.ι ⁻¹ᵁ D.U
  compact_U := by
    rw [W.ι.isEmbedding.isCompact_iff]
    change IsCompact (W.ι.base '' (W.ι.base ⁻¹' (D.U : Set D.S)))
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
    exact hW.inter_of_isOpen D.compact_U W.2 D.U.2
  P := D.P
  invariant_under_iso := D.invariant_under_iso
  stable g G _ p hV I hI hdisj hP := D.stable g G (p ≫ W.ι) hV I hI hdisj hP

/-! ### Transformation by an admissible blowup -/

/-- The blowup in an ideal of finite presentation is proper. -/
private theorem isProper_blowUpToBase_of_finitePresentation {X : Scheme.{u}}
    (C : X.IdealSheafData) (hC : FinitePresentation C.subschemeι) : IsProper (blowUpToBase C) :=
  isProper_blowUpToBase_of_fg C ((finitePresentation_subschemeι_iff_isFiniteType C).mp hC)

/-- The strict-transform problem for the strict transforms over a blowup of the base. -/
def transform (D : StrictTransformProblem.{u}) (C : D.S.IdealSheafData)
    (hC : FinitePresentation C.subschemeι) : StrictTransformProblem.{u} where
  S := blowUp C
  compactSpace := by
    have := isProper_blowUpToBase_of_finitePresentation C hC
    exact QuasiCompact.compactSpace_of_compactSpace (blowUpToBase C)
  quasiSeparatedSpace := by
    have := isProper_blowUpToBase_of_finitePresentation C hC
    exact quasiSeparatedSpace_of_quasiSeparated (blowUpToBase C)
  X := DCAG.StrictTransform.scheme D.f (blowUpToBase C) (exceptionalIdeal C)
  f := strictTransformToBlowUp D.f C
  F := strictTransformBlowUpModule D.f C D.F
  quasicoherent := inferInstance
  U := blowUpToBase C ⁻¹ᵁ D.U
  compact_U := by
    have := isProper_blowUpToBase_of_finitePresentation C hC
    exact (blowUpToBase C).isCompact_preimage D.compact_U
  P := D.P
  invariant_under_iso := D.invariant_under_iso
  stable g G _ p hV I hI hdisj hP := D.stable g G (p ≫ blowUpToBase C) hV I hI hdisj hP

/-! ### The local step -/

/-- A finite product of ideals of finite presentation is of finite presentation. -/
private theorem finitePresentation_prod_subschemeι {X : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (A : ι → X.IdealSheafData)
    (hA : ∀ i, FinitePresentation (A i).subschemeι) : FinitePresentation (s.prod A).subschemeι :=
  (finitePresentation_subschemeι_iff_isFiniteType _).mpr
    (DCAG.Blowup.isFiniteType_prod s A fun i ↦
      (finitePresentation_subschemeι_iff_isFiniteType (A i)).mp (hA i))

/-- The inverse image of a set disjoint from the support of an ideal is disjoint from the support of
the inverse image of the ideal. -/
private theorem disjoint_preimage_support_comap {X Y : Scheme.{u}} (f : Y ⟶ X)
    (J : X.IdealSheafData) {s : Set X} (h : Disjoint s (J.support : Set X)) :
    Disjoint (f.base ⁻¹' s) ((J.comap f).support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]
  exact h.preimage f.base

/-- If a strict-transform problem is solved by the centre `I`, then also by the product of `I` with
a centre `J` with support outside `U`. -/
private theorem p_strictTransform_mul (D : StrictTransformProblem.{u})
    (I J : D.S.IdealSheafData) (hI : FinitePresentation I.subschemeι)
    (hJ : FinitePresentation J.subschemeι) (hJU : Disjoint (D.U : Set D.S) (J.support : Set D.S))
    (h : D.P (strictTransformToBlowUp D.f I) (strictTransformBlowUpModule D.f I D.F)) :
    D.P (strictTransformToBlowUp D.f (I * J)) (strictTransformBlowUpModule D.f (I * J) D.F) := by
  have : CompactSpace (blowUp I) := (D.transform I hI).compactSpace
  have : QuasiSeparatedSpace (blowUp I) := (D.transform I hI).quasiSeparatedSpace
  have h₂ := (D.p_strictTransform_iff _ _ _).mp (D.stable (strictTransformToBlowUp D.f I)
    (strictTransformBlowUpModule D.f I D.F) (blowUpToBase I) (D.transform I hI).compact_U
    (J.comap (blowUpToBase I)) (finitePresentation_comap_subschemeι J _ hJ)
    (disjoint_preimage_support_comap _ J hJU) h)
  obtain ⟨k, hk, ⟨hkF⟩⟩ := exists_strictTransformBlowUpModule_iso_comp D.f I (I * J)
    (J.comap (blowUpToBase I)) (supportSet_mul_eq_union_image_comap I J) (blowUpMulIso I J) D.F
  exact (D.invariant_under_iso _ _ _ _ k
    ((Over.forget D.S).mapIso (blowUpMulIso I J)) hk.symm hkF).mp h₂

/-- Let the restriction of the centre `K` to `V` be the product of a centre that solves the problem
over `V` and one with support outside `U`.  Then the strict transform with respect to `K` has the
property over the inverse image of `V`. -/
private theorem p_restrict_transform (D : StrictTransformProblem.{u}) (V : D.S.Opens)
    (hV : IsCompact (V : Set D.S)) (I J : V.toScheme.IdealSheafData)
    (hI : FinitePresentation I.subschemeι) (hJ : FinitePresentation J.subschemeι)
    (hJU : Disjoint ((V.ι ⁻¹ᵁ D.U : V.toScheme.Opens) : Set V.toScheme)
      (J.support : Set V.toScheme))
    (K : D.S.IdealSheafData) (hK : K.comap V.ι = I * J)
    (h : D.P (strictTransformToBlowUp (pullback.snd D.f V.ι) I)
      (strictTransformBlowUpModule (pullback.snd D.f V.ι) I
        ((Scheme.Modules.pullback (pullback.fst D.f V.ι)).obj D.F))) :
    D.P (pullback.snd (strictTransformToBlowUp D.f K)
        (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι)
      ((Scheme.Modules.pullback (pullback.fst (strictTransformToBlowUp D.f K)
        (blowUpToBase K ⁻¹ᵁ V : (blowUp K).Opens).ι)).obj
        (strictTransformBlowUpModule D.f K D.F)) := by
  have h : D.P (strictTransformToBlowUp (pullback.snd D.f V.ι) (K.comap V.ι))
      (strictTransformBlowUpModule (pullback.snd D.f V.ι) (K.comap V.ι)
        ((Scheme.Modules.pullback (pullback.fst D.f V.ι)).obj D.F)) := by
    rw [hK]
    exact (D.restrict V hV).p_strictTransform_mul I J hI hJ hJU h
  obtain ⟨eT, eY, hmap, ⟨hmod⟩⟩ := exists_strictTransformBlowUp_iso_restrict D.f K V D.F
  exact (D.invariant_under_iso _ _ _ _ eY eT hmap hmod).mp h

/-! ### The local-global reduction -/

/-- If the problem is solvable over a neighbourhood of every point, then over the members of a
finite covering by quasi-compact opens. -/
private theorem exists_finite_cover_isSolvable (D : StrictTransformProblem.{u})
    (h : ∀ s : D.S, ∃ (W : D.S.Opens) (hW : IsCompact (W : Set D.S)),
      s ∈ (W : Set D.S) ∧ (D.restrict W hW).IsSolvable) :
    ∃ (n : ℕ) (V : Fin n → D.S.Opens) (hV : ∀ i, IsCompact (V i : Set D.S)),
      (⋃ i, (V i : Set D.S)) = Set.univ ∧ ∀ i, (D.restrict (V i) (hV i)).IsSolvable := by
  choose W hW hsW hWs using h
  obtain ⟨t, ht⟩ := (isCompact_univ (X := D.S)).elim_finite_subcover
    (fun s ↦ (W s : Set D.S)) (fun s ↦ (W s).isOpen) fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hsW s⟩
  refine ⟨t.card, fun i ↦ W (t.equivFin.symm i), fun i ↦ hW _,
    Set.eq_univ_iff_forall.mpr fun s ↦ ?_, fun i ↦ hWs _⟩
  obtain ⟨s', hs', hs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
  exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨s', hs'⟩, by simpa using hs⟩

/-- Let the property `P` be local on the base for finite coverings by quasi-compact opens.  If every
point of `S` has a quasi-compact open neighbourhood over which the strict-transform problem is
solvable, then the problem is solvable. -/
@[stacks 080Y "the reduction to small opens of the base, for a property that is local on the base"]
theorem isSolvable_of_local (D : StrictTransformProblem.{u})
    (hP : ∀ E : StrictTransformProblem.{u}, @E.P = @D.P →
      ∀ {ι : Type} [Finite ι] (W : ι → E.S.Opens) (hW : ∀ i, IsCompact (W i : Set E.S)),
        (⋃ i, (W i : Set E.S)) = Set.univ →
        (∀ i, (E.restrict (W i) (hW i)).P (E.restrict (W i) (hW i)).f
          (E.restrict (W i) (hW i)).F) →
        E.P E.f E.F)
    (hlocal : ∀ s : D.S, ∃ (W : D.S.Opens) (hW : IsCompact (W : Set D.S)),
      s ∈ (W : Set D.S) ∧ (D.restrict W hW).IsSolvable) :
    D.IsSolvable := by
  classical
  obtain ⟨n, V, hV, hVS, hs⟩ := D.exists_finite_cover_isSolvable hlocal
  choose I hI hIU hIP using hs
  choose A hA hAU hAI using fun i ↦
    DCAG.Blowup.exists_idealSheafData_comap_eq D.U (V i) D.compact_U (hV i) (I i) (hI i) (hIU i)
  have hK := finitePresentation_prod_subschemeι Finset.univ A hA
  refine ⟨Finset.univ.prod A, hK, by
    simpa using DCAG.Blowup.disjoint_support_prod D.U Finset.univ A fun i _ ↦ hAU i,
    (D.p_strictTransform_iff D.f D.F _).mpr ?_⟩
  have := isProper_blowUpToBase_of_finitePresentation _ hK
  refine hP (D.transform _ hK) rfl (fun i ↦ blowUpToBase (Finset.univ.prod A) ⁻¹ᵁ V i)
    (fun i ↦ (blowUpToBase _).isCompact_preimage (hV i))
    (Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨i, hi⟩ := Set.mem_iUnion.mp (hVS.ge (Set.mem_univ (blowUpToBase _ x)))
      Set.mem_iUnion.mpr ⟨i, hi⟩) fun i ↦ ?_
  refine D.p_restrict_transform (V i) (hV i) (I i) (((Finset.univ.erase i).prod A).comap (V i).ι)
    (hI i) (finitePresentation_comap_subschemeι _ _ (finitePresentation_prod_subschemeι _ A hA))
    (disjoint_preimage_support_comap _ _
      (DCAG.Blowup.disjoint_support_prod D.U (Finset.univ.erase i) A fun j _ ↦ hAU j))
    _ ?_ ((D.p_strictTransform_iff _ _ (I i)).mp (hIP i))
  rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i), DCAG.IdealSheaf.comap_mul, hAI i]

end StrictTransformProblem

end AlgebraicGeometry
