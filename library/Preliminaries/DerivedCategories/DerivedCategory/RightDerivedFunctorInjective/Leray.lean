/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Leray.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import all Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Right acyclicity in short exact sequences and Leray's acyclicity lemma

Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has enough injectives.
If two objects of a short exact sequence are right acyclic for `F`, then so is the third, under a
surjectivity assumption in one case. A bounded below complex of right acyclic objects computes `RF`.
The file also constructs the distinguished triangle of a stupid truncation of a bounded below
complex.

## Main definitions

* `CategoryTheory.Functor.stupidTruncTriangleh`, `CategoryTheory.Functor.stupidTruncTrianglehPlus`:
  the triangle `(σ_{≥ n + 1}K, K, σ_{≤ n}K)`.
* `CategoryTheory.Functor.isoRightDerivedPlusSingle`: the isomorphism `F ≅ H ⁱ(RF((-)[i]))` for a
  left exact `F`.

## Main results

* `CategoryTheory.Functor.rightAcyclic_and_shortExact_map_of_shortExact`: right acyclicity in a
  short exact sequence.
* `CategoryTheory.Functor.isIso_totalRightDerivedUnit_app_of_rightAcyclic`: Leray's acyclicity
  lemma.

## References

* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 0118](https://stacks.math.columbia.edu/tag/0118)
-/

@[expose] public section

universe v₁ v₂ v₃ w₁ w₂ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.Functor

open _root_.DerivedCategory

-- Instance search would try `hasPointwiseRightDerivedFunctorAt_of_injective` first, whose
-- hypothesis it cannot decide for an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section EpiMap

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}

/-- A natural isomorphism of functors does not change which morphisms are sent to epimorphisms. -/
private lemma epi_map_iff_of_natIso (e : F ≅ G) {X Y : C} (f : X ⟶ Y) :
    Epi (F.map f) ↔ Epi (G.map f) := by
  constructor <;> intro _
  · rw [← NatIso.naturality_1 e f]
    infer_instance
  · rw [← NatIso.naturality_2 e f]
    infer_instance

/-- Let `α` be a natural transformation that commutes with the shift. A functor that maps
`(α.app X)⟦n⟧` to an isomorphism maps `α.app (X⟦n⟧)` to an isomorphism. -/
private lemma isIso_map_app_shift {E : Type*} [Category* E] [HasShift C ℤ] [HasShift D ℤ]
    [F.CommShift ℤ] [G.CommShift ℤ] (α : F ⟶ G) [NatTrans.CommShift α ℤ] (K : D ⥤ E) (n : ℤ)
    (X : C) (h : IsIso (K.map ((α.app X)⟦n⟧'))) : IsIso (K.map (α.app (X⟦n⟧))) := by
  rw [NatTrans.app_shift α n X, Functor.map_comp, Functor.map_comp]
  infer_instance

end EpiMap

section SingleTriangle

open Pretriangulated

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {S : ShortComplex C}

/-- The distinguished triangle `A[0] ⟶ B[0] ⟶ C[0] ⟶ A[0]⟦1⟧` of `D⁺(𝒜)` attached to a short exact
sequence `S` of `𝒜`. -/
private noncomputable def singleTrianglePlus (hS : S.ShortExact) :
    Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((Plus.singleFunctor C 0).map S.f) ((Plus.singleFunctor C 0).map S.g)
    (Plus.ι.preimage (hS.singleδ ≫
      (Plus.ι.commShiftIso (1 : ℤ)).inv.app ((Plus.singleFunctor C 0).obj S.X₁)))

private lemma ι_mapTriangle_obj_singleTrianglePlus (hS : S.ShortExact) :
    Plus.ι.mapTriangle.obj (singleTrianglePlus hS) = hS.singleTriangle := by
  have h {X Y : DerivedCategory.Plus C} (f : Plus.ι.obj X ⟶ (Plus.ι.obj Y)⟦(1 : ℤ)⟧) :
      Plus.ι.map (Plus.ι.preimage (f ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app Y)) ≫
        (Plus.ι.commShiftIso (1 : ℤ)).hom.app Y = f := by
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  exact congrArg (Triangle.mk ((singleFunctor C 0).map S.f) ((singleFunctor C 0).map S.g))
    (h (X := (Plus.singleFunctor C 0).obj S.X₃) (Y := (Plus.singleFunctor C 0).obj S.X₁)
      hS.singleδ)

private lemma singleTrianglePlus_distinguished (hS : S.ShortExact) :
    singleTrianglePlus hS ∈ distTriang (DerivedCategory.Plus C) := by
  change Plus.ι.mapTriangle.obj (singleTrianglePlus hS) ∈ distTriang (DerivedCategory C)
  rw [ι_mapTriangle_obj_singleTrianglePlus hS]
  exact hS.singleTriangle_distinguished

end SingleTriangle

section Main

open Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The canonical map `F(A[i]) ⟶ RF(A[i])` on `H ⁱ`, as a morphism of functors in `A`. -/
noncomputable def homologyUnitAppSingleAt (i : ℤ) :
    HomotopyCategory.Plus.singleFunctor C i ⋙ F.mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙
        Plus.homologyFunctor D i ⟶
      HomotopyCategory.Plus.singleFunctor C i ⋙ Plus.Qh ⋙ F.rightDerivedFunctorPlus ⋙
        Plus.homologyFunctor D i :=
  Functor.whiskerLeft (HomotopyCategory.Plus.singleFunctor C i)
    (Functor.whiskerRight F.rightDerivedFunctorPlusUnith (Plus.homologyFunctor D i))

/-- The unit of `RF` at `A[i]` is an isomorphism on `H ⁱ` if `F` is left exact. For `i = 0` this
says that `F(A) ⟶ R⁰F(A)` is an isomorphism ([Stacks, Tag 05TD]). -/
lemma isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app_single
    [PreservesFiniteLimits F] (i : ℤ) (X : C) :
    IsIso ((Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C i).obj X))) := by
  have h₀ : IsIso ((Plus.homologyFunctor D 0).map (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) :=
    (isZero_and_preservesFiniteLimits_and_isIso_iff_preservesFiniteLimits
      F F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith).2.2.2 ‹_› X
  have hs : shiftFunctor (DerivedCategory.Plus D) (-i) ⋙ Plus.homologyFunctor D i ≅
      Plus.homologyFunctor D 0 :=
    (Plus.homologyFunctor D 0).shiftIso (-i) i 0 (by lia)
  have h₁ := isIso_map_app_shift F.rightDerivedFunctorPlusUnith (Plus.homologyFunctor D i) (-i) _
    ((NatIso.isIso_map_iff hs (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X))).mpr h₀)
  have e : HomotopyCategory.Plus.singleFunctor C 0 ⋙
      shiftFunctor (HomotopyCategory.Plus C) (-i) ≅ HomotopyCategory.Plus.singleFunctor C i :=
    (HomotopyCategory.Plus.singleFunctors C).shiftIso (-i) i 0 (by lia)
  exact (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight F.rightDerivedFunctorPlusUnith
    (Plus.homologyFunctor D i)) (e.app X)).1 h₁

/-- For a left exact `F` the canonical map `homologyUnitAppSingleAt F i` is an isomorphism. -/
lemma isIso_homologyUnitAppSingleAt [PreservesFiniteLimits F] (i : ℤ) :
    IsIso (homologyUnitAppSingleAt F i) :=
  have : ∀ X : C, IsIso ((homologyUnitAppSingleAt F i).app X) := fun X ↦
    isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app_single F i X
  NatIso.isIso_of_isIso_app _

/-- For a left exact `F`, the canonical isomorphism `F ≅ H ⁱ(RF((-)[i]))` ([Stacks, Tag 05TD] for
`i = 0`). -/
noncomputable def isoRightDerivedPlusSingle [PreservesFiniteLimits F] (i : ℤ) :
    F ≅ Plus.singleFunctor C i ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D i :=
  haveI := isIso_homologyUnitAppSingleAt F i
  (Functor.isoWhiskerRight (mapSingleFunctorCompQhIsoOfDegree F i) (Plus.homologyFunctor D i) ≪≫
      Functor.isoWhiskerLeft F (Plus.singleFunctorCompHomologyFunctorIso i) ≪≫
      F.rightUnitor).symm ≪≫
    asIso (homologyUnitAppSingleAt F i) ≪≫
    (Functor.isoWhiskerRight (singleFunctorPlusIsoCompQh i)
      (F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D i)).symm

/-- For a left exact `F`, the canonical isomorphism `F ≅ R ⁰ F` ([Stacks, Tag 05TD]). -/
private noncomputable def isoRightDerivedPlusZero [PreservesFiniteLimits F] :
    F ≅ F.rightDerivedPlus 0 :=
  F.isoRightDerivedPlusSingle 0

variable {S : ShortComplex C} (hS : S.ShortExact)

include hS

/-- The distinguished triangle `RF(A[0]) ⟶ RF(B[0]) ⟶ RF(C[0]) ⟶ RF(A[0])⟦1⟧` of `D⁺(ℬ)`. -/
private noncomputable def derivedTriangle : Triangle (DerivedCategory.Plus D) :=
  F.rightDerivedFunctorPlus.mapTriangle.obj (singleTrianglePlus hS)

private lemma derivedTriangle_distinguished :
    derivedTriangle F hS ∈ distTriang (DerivedCategory.Plus D) :=
  F.rightDerivedFunctorPlus.map_distinguished _ (singleTrianglePlus_distinguished hS)

/-- The morphism `R ⁿ F(B) ⟶ R ⁿ F(C)` is an epimorphism if and only if the connecting morphism
`R ⁿ F(C) ⟶ R ⁿ⁺¹ F(A)` vanishes. -/
private lemma epi_rightDerivedPlus_map_g_iff (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    Epi ((F.rightDerivedPlus n₀).map S.g) ↔
      (Plus.homologyFunctor D 0).homologySequenceδ (derivedTriangle F hS) n₀ n₁ h = 0 :=
  (Plus.homologyFunctor D 0).homologySequence_epi_shift_map_mor₂_iff _
    (derivedTriangle_distinguished F hS) n₀ n₁ h

/-- Exactness at `R ⁱ F(B)`: if `R ⁱ F(A) = 0` and `R ⁱ F(C) = 0` then `R ⁱ F(B) = 0`. -/
lemma isZero_rightDerivedPlus_X₂ (i : ℤ)
    (h₁ : IsZero ((F.rightDerivedPlus i).obj S.X₁))
    (h₃ : IsZero ((F.rightDerivedPlus i).obj S.X₃)) :
    IsZero ((F.rightDerivedPlus i).obj S.X₂) :=
  ((Plus.homologyFunctor D 0).homologySequence_exact₂ _
      (derivedTriangle_distinguished F hS) i).isZero_X₂_iff.2
    ⟨h₁.eq_of_src _ _, h₃.eq_of_tgt _ _⟩

/-- Exactness at `R ⁱ F(C)`: if `R ⁱ F(B) = 0` and `R ⁱ⁺¹ F(A) = 0` then `R ⁱ F(C) = 0`. -/
private lemma isZero_rightDerivedPlus_X₃ (i : ℤ)
    (h₂ : IsZero ((F.rightDerivedPlus i).obj S.X₂))
    (h₁ : IsZero ((F.rightDerivedPlus (i + 1)).obj S.X₁)) :
    IsZero ((F.rightDerivedPlus i).obj S.X₃) :=
  ((Plus.homologyFunctor D 0).homologySequence_exact₃ _
      (derivedTriangle_distinguished F hS) i (i + 1) rfl).isZero_X₂_iff.2
    ⟨h₂.eq_of_src _ _, h₁.eq_of_tgt _ _⟩

/-- Exactness at `R ⁿ⁺¹ F(A)`: if `R ⁿ F(B) ⟶ R ⁿ F(C)` is epi and `R ⁿ⁺¹ F(B) = 0` then
`R ⁿ⁺¹ F(A) = 0`. -/
private lemma isZero_rightDerivedPlus_X₁ (n : ℤ)
    (hg : Epi ((F.rightDerivedPlus n).map S.g))
    (h₂ : IsZero ((F.rightDerivedPlus (n + 1)).obj S.X₂)) :
    IsZero ((F.rightDerivedPlus (n + 1)).obj S.X₁) :=
  ((Plus.homologyFunctor D 0).homologySequence_exact₁ _
      (derivedTriangle_distinguished F hS) n (n + 1) rfl).isZero_X₂_iff.2
    ⟨(epi_rightDerivedPlus_map_g_iff F hS n (n + 1) rfl).1 hg, h₂.eq_of_tgt _ _⟩

/-- If `R ¹ F(A) = 0` then `F(B) ⟶ F(C)` is epi. -/
lemma epi_map_g [PreservesFiniteLimits F]
    (h₁ : IsZero ((F.rightDerivedPlus 1).obj S.X₁)) : Epi (F.map S.g) :=
  (epi_map_iff_of_natIso (isoRightDerivedPlusZero F) S.g).2
    ((epi_rightDerivedPlus_map_g_iff F hS 0 1 rfl).2 (h₁.eq_of_tgt _ _))

/-- If `F(B) ⟶ F(C)` is epi and `R ⁱ F(C) = 0` for `i > 0`, then `R ⁿ F(B) ⟶ R ⁿ F(C)` is epi in
every degree `n ≥ 0`. -/
private lemma epi_rightDerivedPlus_map_g [PreservesFiniteLimits F] (hg : Epi (F.map S.g))
    (h₃ : ∀ i > 0, IsZero ((F.rightDerivedPlus i).obj S.X₃)) (n : ℤ) (hn : 0 ≤ n) :
    Epi ((F.rightDerivedPlus n).map S.g) := by
  rcases hn.eq_or_lt with rfl | h
  · exact (epi_map_iff_of_natIso (isoRightDerivedPlusZero F) S.g).1 hg
  · exact (epi_rightDerivedPlus_map_g_iff F hS n (n + 1) rfl).2 ((h₃ n h).eq_of_src _ _)

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
/-- A left exact functor `F` takes `S` to a short exact sequence if `F(B) ⟶ F(C)` is an
epimorphism. -/
private lemma shortExact_map [PreservesFiniteLimits F] (hg : Epi (F.map S.g)) :
    (S.map F).ShortExact :=
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).1 ‹_› S hS
  { exact := h.1, mono_f := h.2, epi_g := hg }

end Main

/-- Let `F : 𝒜 ⥤ ℬ` be a left exact functor between abelian categories, where `𝒜` has enough
injectives, and let `0 ⟶ A ⟶ B ⟶ C ⟶ 0` be a short exact sequence of `𝒜`. 1. If `A` and `C` are
right acyclic for `F`, then so is `B`. 2. If `A` and `B` are right acyclic for `F`, then so is `C`.
3. If `B` and `C` are right acyclic for `F` and `F(B) ⟶ F(C)` is an epimorphism, then `A` is right
acyclic for `F`. In each case `0 ⟶ F(A) ⟶ F(B) ⟶ F(C) ⟶ 0` is a short exact sequence. This is the
case of enough injectives of [Stacks, Tag 015D]. -/
theorem rightAcyclic_and_shortExact_map_of_shortExact
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [EnoughInjectives C]
    (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightAcyclic S.X₁ → F.rightAcyclic S.X₃ →
        F.rightAcyclic S.X₂ ∧ (S.map F).ShortExact) ∧
      (F.rightAcyclic S.X₁ → F.rightAcyclic S.X₂ →
        F.rightAcyclic S.X₃ ∧ (S.map F).ShortExact) ∧
      (F.rightAcyclic S.X₂ → F.rightAcyclic S.X₃ → Epi (F.map S.g) →
        F.rightAcyclic S.X₁ ∧ (S.map F).ShortExact) := by
  have hac := fun A : C ↦ (rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus F A).2 ‹_›
  refine ⟨fun h₁ h₃ ↦ ⟨(hac _).2 fun i hi ↦
      isZero_rightDerivedPlus_X₂ F hS i ((hac _).1 h₁ i hi) ((hac _).1 h₃ i hi),
      shortExact_map F hS (epi_map_g F hS ((hac _).1 h₁ 1 one_pos))⟩,
    fun h₁ h₂ ↦ ⟨(hac _).2 fun i hi ↦
      isZero_rightDerivedPlus_X₃ F hS i ((hac _).1 h₂ i hi)
        ((hac _).1 h₁ (i + 1) (hi.trans (lt_add_one i))),
      shortExact_map F hS (epi_map_g F hS ((hac _).1 h₁ 1 one_pos))⟩,
    fun h₂ h₃ hg ↦ ⟨(hac _).2 fun i hi ↦ ?_, shortExact_map F hS hg⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, (Int.sub_add_cancel i 1).symm⟩
  exact isZero_rightDerivedPlus_X₁ F hS n
    (epi_rightDerivedPlus_map_g F hS hg ((hac _).1 h₃) n (Int.lt_add_one_iff.mp hi))
    ((hac _).1 h₂ _ hi)

section StupidTrunc

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex A c') (e : c.Embedding c')

/-- If a term of a complex is zero, then so is the term of its stupid truncations in the same
degree. -/
lemma isZero_stupidTrunc_X_of_isZero [e.IsRelIff] (i' : ι') (h : IsZero (K.X i')) :
    IsZero ((K.stupidTrunc e).X i') := by
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    exact h.of_iso (K.stupidTruncXIso e hi)
  · exact K.isZero_stupidTrunc_X e i' (by simpa using hi')

end StupidTrunc

section StupidTruncCochain

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]
  (K : CochainComplex A ℤ) (n : ℤ)

/-- The short exact sequence `0 ⟶ σ_{≥ n + 1}K ⟶ K ⟶ σ_{≤ n}K ⟶ 0` of stupid truncations of a
cochain complex. -/
@[stacks 0118 "the stupid truncations, for cochain complexes"]
noncomputable def stupidTruncShortComplex : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk (ιStupidTrunc K (embeddingUpIntGE (n + 1)))
    (πStupidTrunc K (embeddingUpIntLE n)) (by
      ext i'
      simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
      by_cases hi' : ∃ i : ℕ, (embeddingUpIntGE (n + 1)).f i = i'
      · obtain ⟨i, hi⟩ := hi'
        refine (K.isZero_stupidTrunc_X (embeddingUpIntLE n) i' ?_).eq_of_tgt _ _
        rw [notMem_range_embeddingUpIntLE_iff, ← hi, embeddingUpIntGE_f]
        lia
      · exact (K.isZero_stupidTrunc_X (embeddingUpIntGE (n + 1)) i'
          (by simpa using hi')).eq_of_src _ _)

/-- The short exact sequence of stupid truncations is split in each degree. -/
noncomputable def stupidTruncSplitting (i' : ℤ) :
    (((stupidTruncShortComplex K n).map (HomologicalComplex.eval A _ i')).Splitting) := by
  by_cases h : n < i'
  · exact ShortComplex.Splitting.ofIsIsoOfIsZero _
      (isIso_ιStupidTrunc_f K (embeddingUpIntGE (n + 1)) (i := (i' - (n + 1)).toNat)
        (by rw [embeddingUpIntGE_f]; lia))
      (K.isZero_stupidTrunc_X (embeddingUpIntLE n) i'
        (by rw [notMem_range_embeddingUpIntLE_iff]; lia))
  · exact ShortComplex.Splitting.ofIsZeroOfIsIso _
      (K.isZero_stupidTrunc_X (embeddingUpIntGE (n + 1)) i'
        (by rw [notMem_range_embeddingUpIntGE_iff]; lia))
      (isIso_πStupidTrunc_f K (embeddingUpIntLE n) (i := (n - i').toNat)
        (by rw [embeddingUpIntLE_f]; lia))

/-- The stupid truncation `σ_{≥ n}K` is zero in degrees `< n`. -/
lemma isStrictlyGE_stupidTruncGE :
    CochainComplex.IsStrictlyGE (K.stupidTrunc (embeddingUpIntGE n)) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  refine K.isZero_stupidTrunc_X (embeddingUpIntGE n) i ?_
  rw [notMem_range_embeddingUpIntGE_iff]
  lia

private lemma isStrictlyLE_stupidTruncLE :
    CochainComplex.IsStrictlyLE (K.stupidTrunc (embeddingUpIntLE n)) n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  refine K.isZero_stupidTrunc_X (embeddingUpIntLE n) i ?_
  rw [notMem_range_embeddingUpIntLE_iff]
  lia

end StupidTruncCochain

section StupidTruncTriangle

open HomologicalComplex ComplexShape Pretriangulated

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (K : CochainComplex A ℤ) (n : ℤ)

/-- The triangle `(σ_{≥ n + 1}K, K, σ_{≤ n}K)` of `K(A)` attached to `stupidTruncShortComplex`. -/
noncomputable def stupidTruncTriangleh :
    Triangle (HomotopyCategory A (ComplexShape.up ℤ)) :=
  CochainComplex.trianglehOfDegreewiseSplit
    (stupidTruncShortComplex K n) (stupidTruncSplitting K n)

/-- The triangle of stupid truncations is distinguished in `K(A)`. -/
lemma stupidTruncTriangleh_distinguished :
    stupidTruncTriangleh K n ∈ distTriang (HomotopyCategory A (ComplexShape.up ℤ)) :=
  (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2
    ⟨_, _, ⟨Iso.refl _⟩⟩

end StupidTruncTriangle

section StupidTruncPlus

open HomologicalComplex ComplexShape Pretriangulated

variable {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ) (n : ℤ)

/-- The stupid truncation `σ_{≥ m}K` is bounded below. -/
lemma plus_stupidTruncGE (m : ℤ) :
    CochainComplex.plus A (K.stupidTrunc (embeddingUpIntGE m)) :=
  ⟨m, isStrictlyGE_stupidTruncGE K m⟩

/-- The stupid truncation `σ_{≤ m}K` of a bounded below complex is bounded below. -/
lemma plus_stupidTruncLE (hK : CochainComplex.plus A K) (m : ℤ) :
    CochainComplex.plus A (K.stupidTrunc (embeddingUpIntLE m)) := by
  obtain ⟨b, hb⟩ := hK
  refine ⟨b, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦ ?_⟩
  exact isZero_stupidTrunc_X_of_isZero K _ i ((CochainComplex.isStrictlyGE_iff K b).1 hb i hi)

/-- The object `σ_{≥ n + 1}K` of `K⁺(A)`. It is an abbreviation so that lemmas on `plusObj`
apply. -/
noncomputable abbrev plusTruncGE : HomotopyCategory.Plus A :=
  plusObj (K.stupidTrunc (embeddingUpIntGE (n + 1))) (plus_stupidTruncGE K (n + 1))

/-- The object `σ_{≤ n}K` of `K⁺(A)`, for `K` bounded below. It is an abbreviation so that lemmas on
`plusObj` apply. -/
noncomputable abbrev plusTruncLE (hK : CochainComplex.plus A K) : HomotopyCategory.Plus A :=
  plusObj (K.stupidTrunc (embeddingUpIntLE n)) (plus_stupidTruncLE K hK n)

/-- The triangle `(σ_{≥ n + 1}K, K, σ_{≤ n}K)` of `K⁺(A)` attached to the stupid truncations of a
bounded below complex. -/
noncomputable def stupidTruncTrianglehPlus (hK : CochainComplex.plus A K) :
    Triangle (HomotopyCategory.Plus A) :=
  Triangle.mk
    (ObjectProperty.homMk (X := plusTruncGE K n) (Y := plusObj K hK)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        (ιStupidTrunc K (embeddingUpIntGE (n + 1)))))
    (ObjectProperty.homMk (X := plusObj K hK) (Y := plusTruncLE K n hK)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        (πStupidTrunc K (embeddingUpIntLE n))))
    (ObjectProperty.homMk (X := plusTruncLE K n hK) (Y := (plusTruncGE K n)⟦(1 : ℤ)⟧)
      ((stupidTruncTriangleh K n).mor₃ ≫
        ((HomotopyCategory.Plus.ι A).commShiftIso (1 : ℤ)).inv.app (plusTruncGE K n)))

/-- The triangle of stupid truncations of a bounded below complex is distinguished in `K⁺(A)`. -/
lemma stupidTruncTrianglehPlus_distinguished (hK : CochainComplex.plus A K) :
    stupidTruncTrianglehPlus K n hK ∈ distTriang (HomotopyCategory.Plus A) := by
  rw [← Functor.map_distinguished_iff (HomotopyCategory.Plus.ι A)]
  refine isomorphic_distinguished _ (stupidTruncTriangleh_distinguished K n) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : (shiftFunctor (HomotopyCategory A (up ℤ)) (1 : ℤ)).map
        (Iso.refl (((HomotopyCategory.Plus.ι A).mapTriangle.obj
          (stupidTruncTrianglehPlus K n hK)).obj₁)).hom = 𝟙 _ := by simp
    have h₂ : ((stupidTruncTriangleh K n).mor₃ ≫
        ((HomotopyCategory.Plus.ι A).commShiftIso (1 : ℤ)).inv.app (plusTruncGE K n)) ≫
        ((HomotopyCategory.Plus.ι A).commShiftIso (1 : ℤ)).hom.app (plusTruncGE K n) =
        (stupidTruncTriangleh K n).mor₃ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun g ↦ (stupidTruncTriangleh K n).mor₃ ≫ g)
          (Iso.inv_hom_id_app ((HomotopyCategory.Plus.ι A).commShiftIso (1 : ℤ))
            (plusTruncGE K n))).trans (Category.comp_id _))
    exact (congrArg (fun g ↦ ((HomotopyCategory.Plus.ι A).mapTriangle.obj
        (stupidTruncTrianglehPlus K n hK)).mor₃ ≫ g) h).trans
      ((Category.comp_id _).trans (h₂.trans (Category.id_comp _).symm))

/-- The term of `σ_{≥ m}K` in a degree `i < m` is zero. -/
lemma isZero_stupidTruncGE_X_of_lt (m i : ℤ) (hi : i < m) :
    IsZero ((K.stupidTrunc (embeddingUpIntGE m)).X i) := by
  have := isStrictlyGE_stupidTruncGE K m
  exact CochainComplex.isZero_of_isStrictlyGE _ m i hi

/-- The term of `σ_{≤ m}K` in a degree `i > m` is zero. -/
lemma isZero_stupidTruncLE_X_of_lt (m i : ℤ) (hi : m < i) :
    IsZero ((K.stupidTrunc (embeddingUpIntLE m)).X i) := by
  have := isStrictlyLE_stupidTruncLE K m
  exact CochainComplex.isZero_of_isStrictlyLE _ m i hi

end StupidTruncPlus

section SingleComplex

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [Abelian A]

/-- A cochain complex whose terms vanish outside degree `a` is isomorphic to the complex with the
single term `L.X a` in degree `a`. -/
noncomputable def isoSingleFunctorObj (L : CochainComplex A ℤ) (a : ℤ)
    (hL : ∀ i, i ≠ a → IsZero (L.X i)) :
    L ≅ (CochainComplex.singleFunctor A a).obj (L.X a) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ if hi : i = a then
        eqToIso (by rw [hi]) ≪≫
          (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) a (L.X a) i hi).symm
      else
        (hL i hi).isoZero ≪≫
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a
            (L.X a) i hi).isoZero.symm)
    (fun i j hij ↦ by
      by_cases hi : i = a
      · refine (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (L.X a) j
          ?_).eq_of_tgt _ _
        simp only [ComplexShape.up_Rel] at hij
        lia
      · exact (hL i hi).eq_of_src _ _)

/-- A bounded below cochain complex whose terms vanish outside degree `a` is isomorphic in `K⁺(A)`
to the complex with the single term `L.X a` in degree `a`. -/
noncomputable def isoSingleFunctorObjPlus (L : CochainComplex A ℤ)
    (hL' : CochainComplex.plus A L) (a : ℤ) (hL : ∀ i, i ≠ a → IsZero (L.X i)) :
    plusObj L hL' ≅ (HomotopyCategory.Plus.singleFunctor A a).obj (L.X a) :=
  (HomotopyCategory.Plus.ι A).preimageIso
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapIso (isoSingleFunctorObj L a hL) ≪≫
      eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj A a (L.X a)) ≪≫
      ((HomotopyCategory.Plus.singleFunctorCompιIso A a).app (L.X a)).symm)

end SingleComplex

section Triangulated

open Pretriangulated

variable {C H : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  [Category* H] [HasShift H ℤ] [Preadditive H] [HasZeroObject H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]
  (Φ : HomotopyCategory.Plus C ⥤ H) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (RF : DerivedCategory.Plus C ⥤ H) (α : Φ ⟶ DerivedCategory.Plus.Qh ⋙ RF)
  [RF.CommShift ℤ] [NatTrans.CommShift α ℤ]

/-- The components of the unit `α` at a triangle `T` of `K⁺(𝒜)` form a morphism of triangles from
`Φ(T)` to `RF(Qh(T))`. -/
private noncomputable def mapTriangleHom (T : Triangle (HomotopyCategory.Plus C)) :
    Φ.mapTriangle.obj T ⟶ (DerivedCategory.Plus.Qh ⋙ RF).mapTriangle.obj T where
  hom₁ := α.app T.obj₁
  hom₂ := α.app T.obj₂
  hom₃ := α.app T.obj₃
  comm₁ := by simp
  comm₂ := by simp
  comm₃ := by
    simp [NatTrans.shift_app_comm, ← dsimp% α.naturality_assoc,
      -NatTrans.naturality_assoc]

/-- If the unit `α` is invertible at the first and third object of a distinguished triangle of
`K⁺(𝒜)`, then it is invertible at the second. -/
private lemma isIso_app₂_of_distTriang [RF.IsTriangulated]
    (T : Triangle (HomotopyCategory.Plus C)) (hT : T ∈ distTriang (HomotopyCategory.Plus C))
    (h₁ : IsIso (α.app T.obj₁)) (h₃ : IsIso (α.app T.obj₃)) :
    IsIso (α.app T.obj₂) :=
  isIso₂_of_isIso₁₃ (mapTriangleHom Φ RF α T) (Φ.map_distinguished T hT)
    ((DerivedCategory.Plus.Qh ⋙ RF).map_distinguished T hT) h₁ h₃

omit [Preadditive H] [HasZeroObject H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] [Φ.IsTriangulated] in
/-- Let `G` be a functor out of `H` and `T` a triangle of `K⁺(𝒜)`. If `G` maps the second morphisms
of `Φ(T)` and of `RF(Qh(T))` and the morphism `α.app T.obj₃` to isomorphisms, then it maps
`α.app T.obj₂` to an isomorphism. -/
private lemma isIso_map_app₂ {E : Type*} [Category* E] (G : H ⥤ E)
    (T : Triangle (HomotopyCategory.Plus C))
    (h₁ : IsIso (G.map (Φ.mapTriangle.obj T).mor₂))
    (h₂ : IsIso (G.map ((DerivedCategory.Plus.Qh ⋙ RF).mapTriangle.obj T).mor₂))
    (h₃ : IsIso (G.map (α.app T.obj₃))) :
    IsIso (G.map (α.app T.obj₂)) := by
  have key : G.map (Φ.mapTriangle.obj T).mor₂ ≫ G.map ((mapTriangleHom Φ RF α T).hom₃) =
      G.map ((mapTriangleHom Φ RF α T).hom₂) ≫
        G.map ((DerivedCategory.Plus.Qh ⋙ RF).mapTriangle.obj T).mor₂ := by
    rw [← G.map_comp, ← G.map_comp, (mapTriangleHom Φ RF α T).comm₂]
  have h₃' : IsIso (G.map ((mapTriangleHom Φ RF α T).hom₃)) := h₃
  have : IsIso (G.map ((mapTriangleHom Φ RF α T).hom₂) ≫
      G.map ((DerivedCategory.Plus.Qh ⋙ RF).mapTriangle.obj T).mor₂) := by
    rw [← key]; infer_instance
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (G.map ((DerivedCategory.Plus.Qh ⋙ RF).mapTriangle.obj T).mor₂) h₂ this

omit [Preadditive H] [HasZeroObject H] [∀ n : ℤ, (shiftFunctor H n).Additive]
  [Pretriangulated H] [Φ.IsTriangulated] in
/-- If the unit `α` is invertible at `X`, then it is invertible at `X⟦n⟧`. -/
private lemma isIso_app_shift (X : HomotopyCategory.Plus C) (n : ℤ) (hX : IsIso (α.app X)) :
    IsIso (α.app (X⟦n⟧)) := by
  rw [NatTrans.app_shift α n X]
  infer_instance

end Triangulated

section ZeroObject

/-- A natural transformation between functors that preserve zero morphisms is invertible at a zero
object. -/
lemma isIso_app_of_isZero {J K : Type*} [Category* J] [Category* K]
    [HasZeroMorphisms J] [HasZeroMorphisms K] {G H : J ⥤ K} [G.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] (β : G ⟶ H) {X : J} (hX : IsZero X) : IsIso (β.app X) :=
  ⟨0, (G.map_isZero hX).eq_of_src _ _, (H.map_isZero hX).eq_of_src _ _⟩

end ZeroObject

section Leray

open Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso C)]
  [((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated]

omit [((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated] in
/-- If `A` is right acyclic for `F`, then the unit of `RF` is invertible at `A[n]`. -/
private lemma isIso_app_singleFunctor_obj (A : C) (hA : F.rightAcyclic A) (n : ℤ) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
      ((HomotopyCategory.Plus.singleFunctor C n).obj A)) := by
  rw [← NatTrans.isIso_app_iff_of_iso _
    (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0 (by simp)).app A)]
  exact isIso_app_shift _ _ _ _ (-n) hA

/-- A zero object is right acyclic. -/
private lemma rightAcyclic_of_isZero {A : C} (hA : IsZero A) : F.rightAcyclic A :=
  isIso_app_of_isZero _ ((HomotopyCategory.Plus.singleFunctor C 0).map_isZero hA)

omit [((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated] in
/-- Right acyclicity is invariant under isomorphism. -/
private lemma rightAcyclic_of_iso {A B : C} (e : A ≅ B) (hA : F.rightAcyclic A) :
    F.rightAcyclic B :=
  (NatTrans.isIso_app_iff_of_iso _ ((HomotopyCategory.Plus.singleFunctor C 0).mapIso e)).1 hA

/-- The terms of a stupid truncation of a complex of right acyclic objects are right acyclic. -/
private lemma rightAcyclic_stupidTrunc {ι : Type*} {c : ComplexShape ι}
    (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] (K : CochainComplex C ℤ)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) (n : ℤ) :
    F.rightAcyclic ((K.stupidTrunc e).X n) := by
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact rightAcyclic_of_iso F (K.stupidTruncXIso e hi).symm (hacyclic n)
  · exact rightAcyclic_of_isZero F (K.isZero_stupidTrunc_X e n (by simpa using hn))

omit [((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated] in
/-- A bounded below complex whose terms vanish outside degree `a` and whose term in degree `a` is
right acyclic computes `RF`. -/
private lemma isIso_app_of_isZero_ne (L : CochainComplex C ℤ) (hL' : CochainComplex.plus C L)
    (a : ℤ) (hL : ∀ i, i ≠ a → IsZero (L.X i)) (hacyclic : F.rightAcyclic (L.X a)) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app (plusObj L hL')) :=
  (NatTrans.isIso_app_iff_of_iso _ (isoSingleFunctorObjPlus L hL' a hL)).2
    (isIso_app_singleFunctor_obj F (L.X a) hacyclic a)

/-- A complex of right acyclic objects that vanishes outside `[a, a + m]` computes `RF`. -/
private lemma isIso_app_of_isZero_outside_aux (m : ℕ) : ∀ (a : ℤ) (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K), (∀ i, (i < a ∨ a + m < i) → IsZero (K.X i)) →
    (∀ i, F.rightAcyclic (K.X i)) →
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app (plusObj K hK)) := by
  induction m with
  | zero =>
    intro a K hK hab hacyclic
    refine isIso_app_of_isZero_ne F K hK a (fun i hi ↦ hab i ?_) (hacyclic a)
    rcases lt_or_gt_of_ne hi with h | h
    · exact Or.inl h
    · exact Or.inr (by push_cast; lia)
  | succ m ih =>
    intro a K hK hab hacyclic
    have h₁ : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app (plusTruncGE K a)) := by
      refine ih (a + 1) _ (plus_stupidTruncGE K (a + 1)) (fun i hi ↦ ?_)
        (fun i ↦ rightAcyclic_stupidTrunc F _ K hacyclic i)
      rcases hi with hi | hi
      · exact isZero_stupidTruncGE_X_of_lt K (a + 1) i hi
      · exact isZero_stupidTrunc_X_of_isZero K _ i
          (hab i (Or.inr (by push_cast at hi ⊢; lia)))
    have h₃ : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
        (plusTruncLE K a hK)) := by
      refine isIso_app_of_isZero_ne F _ (plus_stupidTruncLE K hK a) a (fun i hi ↦ ?_)
        (rightAcyclic_stupidTrunc F _ K hacyclic a)
      rcases lt_or_gt_of_ne hi with h | h
      · exact isZero_stupidTrunc_X_of_isZero K _ i (hab i (Or.inl h))
      · exact isZero_stupidTruncLE_X_of_lt K a i h
    exact isIso_app₂_of_distTriang _ _ _ (stupidTruncTrianglehPlus K a hK)
      (stupidTruncTrianglehPlus_distinguished K a hK) h₁ h₃

/-- A complex of right acyclic objects that vanishes outside `[a, b]` computes `RF`. -/
private lemma isIso_app_of_isZero_outside (K : CochainComplex C ℤ)
    (hK : CochainComplex.plus C K) (a b : ℤ) (hab : ∀ n, (n < a ∨ b < n) → IsZero (K.X n))
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
      ((HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩)) := by
  refine isIso_app_of_isZero_outside_aux F (b - a).toNat a K hK (fun i hi ↦ hab i ?_) hacyclic
  rcases hi with hi | hi
  · exact Or.inl hi
  · exact Or.inr (by lia)

omit [HasDerivedCategory C]
  [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso C)]
  [((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated] in
/-- The functor `Qh ∘ F` maps a complex in degrees `≥ m` to an object that is `≥ m`. -/
lemma isGE_Phi_obj (L : CochainComplex C ℤ) (hL : CochainComplex.plus C L) (m : ℤ)
    (hm : CochainComplex.IsStrictlyGE L m) :
    (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)).obj (plusObj L hL)).IsGE m := by
  have := hm
  have hFm : CochainComplex.IsStrictlyGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) m := inferInstance
  exact isGE_Qh_obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) ⟨m, hFm⟩ m hFm

/-- If the first object of a distinguished triangle of `D⁺(ℬ)` is `≥ i + 2`, then the second
morphism of the triangle is an isomorphism on `H ⁱ`. -/
lemma isIso_homologyFunctor_map_mor₂_of_isGE (T : Triangle (DerivedCategory.Plus D))
    (hT : T ∈ distTriang (DerivedCategory.Plus D)) (i : ℤ) (h : T.obj₁.IsGE (i + 1 + 1)) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) := by
  have := h
  have hz₀ : IsZero ((DerivedCategory.Plus.homologyFunctor D i).obj T.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (i + 1 + 1) i (by lia)
  have hz₁ : IsZero ((DerivedCategory.Plus.homologyFunctor D (i + 1)).obj T.obj₁) :=
    DerivedCategory.Plus.isZero_homology_of_isGE T.obj₁ (i + 1 + 1) (i + 1) (by lia)
  have hmono : Mono ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_mono_shift_map_mor₂_iff
      T hT i).2 (hz₀.eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.Plus.homologyFunctor D i).map T.mor₂) :=
    ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_epi_shift_map_mor₂_iff
      T hT i (i + 1) rfl).2 (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- For a bounded below complex `K` of right acyclic objects, the stupid truncation `σ_{≤ n}K`
computes `RF`. -/
private lemma isIso_app_plusTruncLE (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) (n : ℤ) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app (plusTruncLE K n hK)) := by
  obtain ⟨b, hb⟩ := id hK
  refine isIso_app_of_isZero_outside F _ (plus_stupidTruncLE K hK n) b n (fun i hi ↦ ?_)
    (fun i ↦ rightAcyclic_stupidTrunc F _ K hacyclic i)
  rcases hi with hi | hi
  · exact isZero_stupidTrunc_X_of_isZero K _ i ((CochainComplex.isStrictlyGE_iff K b).1 hb i hi)
  · exact isZero_stupidTruncLE_X_of_lt K n i hi

/-- Suppose that `RF` maps the image of a complex in degrees `≥ a` to an object that is `≥ a`, for
every `a`. Then a bounded below complex of right acyclic objects computes `RF`. -/
lemma isIso_app_of_plus
    (hGE : ∀ (L : CochainComplex C ℤ) (hL : CochainComplex.plus C L) (a : ℤ),
      CochainComplex.IsStrictlyGE L a →
        (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
          DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).obj
          (DerivedCategory.Plus.Qh.obj (plusObj L hL))).IsGE a)
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
      ((HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩)) := by
  refine (DerivedCategory.Plus.isIso_iff _).2 fun i ↦ ?_
  have hT := stupidTruncTrianglehPlus_distinguished K (i + 1) hK
  have hgeGE := isStrictlyGE_stupidTruncGE K (i + 1 + 1)
  have h₁ := isIso_homologyFunctor_map_mor₂_of_isGE _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).map_distinguished _ hT) i
    (isGE_Phi_obj F _ (plus_stupidTruncGE K (i + 1 + 1)) (i + 1 + 1) hgeGE)
  have h₂ := isIso_homologyFunctor_map_mor₂_of_isGE _
    ((DerivedCategory.Plus.Qh ⋙ (F.mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh).totalRightDerived DerivedCategory.Plus.Qh
      (HomotopyCategory.Plus.quasiIso C)).map_distinguished _ hT) i
    (hGE _ (plus_stupidTruncGE K (i + 1 + 1)) (i + 1 + 1) hgeGE)
  have := isIso_app_plusTruncLE F K hK hacyclic (i + 1)
  have h₃ : IsIso ((DerivedCategory.Plus.homologyFunctor D i).map
      (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
          (plusTruncLE K (i + 1) hK))) := inferInstance
  exact isIso_map_app₂ _ _ _ (DerivedCategory.Plus.homologyFunctor D i) _ h₁ h₂ h₃

end Leray

section LerayEnoughInjectives

open Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [EnoughInjectives C]

/-- The right derived functor `RF : D⁺(𝒜) ⥤ D⁺(ℬ)` is triangulated. -/
private lemma isTriangulated_totalRightDerived :
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated :=
  isTriangulated_of_isRightDerivedFunctor_mapHomotopyCategoryPlus F _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C))

/-- If `Y` is `≥ a`, then so is `RF(Y)` ([Stacks, Tag 05TC]). -/
lemma isGE_rightDerivedFunctorPlus_obj (Y : DerivedCategory.Plus C) (a : ℤ) [Y.IsGE a] :
    (F.rightDerivedFunctorPlus.obj Y).IsGE a := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y a
  have hN : (F.mapCochainComplexPlus.obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex _).obj
      (((InjectiveObject.ι C).mapHomologicalComplex _).obj L.obj)) a
    infer_instance
  have hiso : IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))) := by
    have : ∀ (i : ℤ), Injective (((HomotopyCategory.Plus.quotient C).obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj.as.X i) := fun _ ↦ inferInstance
    infer_instance
  have h₁ := isGE_Q_obj (F.mapCochainComplexPlus.obj
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)) a
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    ((qhQuotientIso (F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))).symm ≪≫
      @asIso _ _ _ _ _ hiso ≪≫
      F.rightDerivedFunctorPlus.mapIso
        (qhQuotientIso ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) ≪≫ e)) a

/-- If `X` is `≥ a`, then so is its image under `Functor.totalRightDerived`. -/
private lemma isGE_totalRightDerived_obj (X : DerivedCategory.Plus C) (a : ℤ) [X.IsGE a] :
    (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).obj X).IsGE a :=
  isGE_rightDerivedFunctorPlus_obj F X a

end LerayEnoughInjectives

/-- Leray's acyclicity lemma. Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories,
where `𝒜` has enough injectives, and let `K` be a bounded below complex of `𝒜` with right acyclic
terms. Then the canonical map `F(K) ⟶ RF(K)` is an isomorphism in `D⁺(ℬ)`. This is the case of
enough injectives of [Stacks, Tag 015E]. -/
theorem isIso_totalRightDerivedUnit_app_of_rightAcyclic
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K)
    (hacyclic : ∀ n, F.rightAcyclic (K.X n)) :
    IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
      ((HomotopyCategory.Plus.quotient C).obj ⟨K, hK⟩)) :=
  have := isTriangulated_totalRightDerived F
  isIso_app_of_plus F (fun L hL a ha ↦
    have := isGE_Qh_obj L hL a ha
    isGE_totalRightDerived_obj F _ a) K hK hacyclic

end CategoryTheory.Functor

end
