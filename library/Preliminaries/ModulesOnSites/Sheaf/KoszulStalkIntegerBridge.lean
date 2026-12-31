/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulStalkIntegerBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.PrecedingIdealSections
public import Preliminaries.Tags.StacksAttribute

/-!
# Chain complexes indexed by the natural numbers and by the integers
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.ChainComplexIntBridge

section General

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type*} [Category C] [HasZeroMorphisms C]

/-- Isomorphic complexes are exact in the same degrees. -/
lemma exactAt_iff_of_iso {K L : HomologicalComplex C c} (e : K ≅ L) (i : ι) :
    K.ExactAt i ↔ L.ExactAt i :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The restriction of `K` along an embedding `e` is exact in degree `j` if and only if `K` is in
degree `e(j)`, when `e` respects the degrees before and after `j`. -/
lemma restriction_exactAt_iff (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    {i' j' k' : ι'} (hi' : e.f i = i') (hj' : e.f j = j') (hk' : e.f k = k')
    (hi'' : c'.prev j' = i') (hk'' : c'.next j' = k')
    [K.HasHomology j'] [(K.restriction e).HasHomology j] :
    (K.restriction e).ExactAt j ↔ K.ExactAt j' := by
  simp only [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (K.restrictionHomologyIso e i j k hi hk hi' hj' hk' hi'' hk'').isZero_iff

end General

section Map

variable {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasZeroObject C] [CategoryWithHomology C]

/-- An exact functor that reflects isomorphisms preserves and reflects exactness in a degree. -/
lemma exactAt_mapHomologicalComplex_iff (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [F.ReflectsIsomorphisms] [F.PreservesHomology]
    {α : Type*} {c : ComplexShape α} (K : HomologicalComplex C c) (a : α) :
    ((F.mapHomologicalComplex c).obj K).ExactAt a ↔ K.ExactAt a := by
  have h : JointlyReflectIsomorphisms (fun _ : Unit ↦ F) :=
    { isIso := fun {_ _} g hg ↦ by
        have := hg ()
        exact isIso_of_reflects_iso g F }
  rw [h.exactAt_iff K a]
  exact ⟨fun hK _ ↦ hK, fun hK ↦ hK ()⟩

end Map

section NatToInt

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The extension by zero of a chain complex indexed by `ℕ` to one indexed by `ℤ`. -/
@[sga "7 VII 3.1"]
noncomputable def natToInt (K : ChainComplex C ℕ) : ChainComplex C ℤ :=
  (K.extend ComplexShape.embeddingDownNat).restriction ComplexShape.embeddingDownIntUpInt

/-- The functor `natToInt`. -/
noncomputable def natToIntFunctor (C : Type*) [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] : ChainComplex C ℕ ⥤ ChainComplex C ℤ :=
  ComplexShape.embeddingDownNat.extendFunctor C ⋙
    ComplexShape.embeddingDownIntUpInt.restrictionFunctor C

/-- The term of `natToInt K` in degree `n` is `K_n`. -/
noncomputable def natToIntXIso (K : ChainComplex C ℕ) (n : ℕ) :
    (natToInt K).X (n : ℤ) ≅ K.X n :=
  (K.extend ComplexShape.embeddingDownNat).restrictionXIso
      ComplexShape.embeddingDownIntUpInt (i := (n : ℤ)) rfl ≪≫
    K.extendXIso ComplexShape.embeddingDownNat rfl

/-- `embeddingDownNat` takes no value `-n` with `n < 0`. -/
private lemma embeddingDownNat_f_ne_neg (n : ℤ) (hn : n < 0) :
    ∀ m : ℕ, ComplexShape.embeddingDownNat.f m ≠ -n := fun m hm ↦ by
  simp only [ComplexShape.embeddingDownNat_f] at hm
  lia

/-- The terms of `natToInt K` in negative degrees are zero. -/
lemma isZero_natToInt_X (K : ChainComplex C ℕ) (n : ℤ) (hn : n < 0) :
    IsZero ((natToInt K).X n) :=
  ((K.extend ComplexShape.embeddingDownNat).restrictionXIso
      ComplexShape.embeddingDownIntUpInt (i := n) rfl).isZero_iff.2
    (K.isZero_extend_X ComplexShape.embeddingDownNat (-n) (embeddingDownNat_f_ne_neg n hn))

variable [CategoryWithHomology C]

/-- `natToInt K` is exact in degree `n` if and only if the extension of `K` is in degree `-n`. -/
lemma natToInt_exactAt_iff' (K : ChainComplex C ℕ) (n : ℤ) :
    (natToInt K).ExactAt n ↔ (K.extend ComplexShape.embeddingDownNat).ExactAt (-n) :=
  restriction_exactAt_iff _ _ (n + 1) n (n - 1) (by simp) (by simp)
    (i' := -n - 1) (j' := -n) (k' := -n + 1) (by simp; ring) (by simp) (by simp; ring)
    (by simp) (by simp)

/-- `natToInt K` is exact in degree `n` if and only if `K` is. -/
lemma natToInt_exactAt_iff (K : ChainComplex C ℕ) (n : ℕ) :
    (natToInt K).ExactAt (n : ℤ) ↔ K.ExactAt n := by
  rw [natToInt_exactAt_iff',
    K.extend_exactAt_iff ComplexShape.embeddingDownNat (j := n) (j' := -(n : ℤ)) rfl]

end NatToInt

section ModuleToAb

variable (R : Type u) [Ring R]

/-- The functor from chain complexes of `R`-modules indexed by `ℕ` to those of abelian groups
indexed by `ℤ`. -/
noncomputable def natToIntAbFunctor :
    ChainComplex (ModuleCat.{u} R) ℕ ⥤ ChainComplex AddCommGrpCat.{u} ℤ :=
  natToIntFunctor (ModuleCat.{u} R) ⋙
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.down ℤ)

variable {R}

/-- The term of the complex in degree `n` is the group `K_n`. -/
noncomputable def natToIntAbXIso (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ((natToIntAbFunctor R).obj K).X (n : ℤ) ≅
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj (K.X n) :=
  (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapIso (natToIntXIso K n)

/-- The terms of the complex in negative degrees are zero. -/
lemma isZero_natToIntAb_X (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℤ) (hn : n < 0) :
    IsZero (((natToIntAbFunctor R).obj K).X n) :=
  Functor.map_isZero (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) (isZero_natToInt_X K n hn)

/-- The complex of groups is exact in degree `n` if and only if `K` is. -/
lemma natToIntAb_exactAt_iff (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ((natToIntAbFunctor R).obj K).ExactAt (n : ℤ) ↔ K.ExactAt n :=
  (exactAt_mapHomologicalComplex_iff _ (natToInt K) (n : ℤ)).trans
    (natToInt_exactAt_iff K n)

end ModuleToAb

end DCAG.ChainComplexIntBridge
