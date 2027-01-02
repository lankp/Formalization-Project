/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MapBifunctorReg.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift

/-!
# The total complex of a bifunctor, unfolded later by the kernel

Mathlib's `HomologicalComplex.HasMapBifunctor` and `HomologicalComplex.mapBifunctor` are
abbreviations. The kernel unfolds two applications of an abbreviation before it compares the
arguments, which is slow for tensor products of sheaves. The copies of this file are reducible
definitions: the elaborator treats them like abbreviations, and the kernel compares their arguments
first.

## Main definitions

* `HomologicalComplex.HasMapBifunctorReg`, `HomologicalComplex.mapBifunctorReg`,
  `HomologicalComplex.mapBifunctorMapReg`: the copies of `HasMapBifunctor`, `mapBifunctor` and
  `mapBifunctorMap`.
* `CategoryTheory.Functor.map₂HomologicalComplexReg`: the copy of `Functor.map₂HomologicalComplex`,
  with the shift structures of `Functor.map₂CochainComplex`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (K₁ L₁ : HomologicalComplex C₁ c₁) (K₂ L₂ : HomologicalComplex C₂ c₂)
  (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂)
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c]

/-- `HasMapBifunctor`, as a reducible definition. -/
@[reducible] def HasMapBifunctorReg : Prop := HasMapBifunctor K₁ K₂ F c

variable [HasMapBifunctorReg K₁ K₂ F c] [HasMapBifunctorReg L₁ L₂ F c] [DecidableEq J]

/-- `mapBifunctor`, as a reducible definition. -/
@[reducible] def mapBifunctorReg : HomologicalComplex D c := mapBifunctor K₁ K₂ F c

variable {K₁ K₂ L₁ L₂}

/-- `mapBifunctorMap`, as a reducible definition. -/
@[reducible] def mapBifunctorMapReg : mapBifunctorReg K₁ K₂ F c ⟶ mapBifunctorReg L₁ L₂ F c :=
  mapBifunctorMap f₁ f₂ F c

end HomologicalComplex

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
  {I₁ I₂ J : Type*} (c₁ : ComplexShape I₁) (c₂ : ComplexShape I₂) (c : ComplexShape J)
  [DecidableEq J] [TotalComplexShape c₁ c₂ c]

open HomologicalComplex

/-- `Functor.map₂HomologicalComplex`, with the objects `mapBifunctorReg` and the morphisms
`mapBifunctorMapReg`. -/
@[simps]
def map₂HomologicalComplexReg
    [∀ (K₁ : HomologicalComplex C₁ c₁) (K₂ : HomologicalComplex C₂ c₂),
      HasMapBifunctorReg K₁ K₂ F c] :
    HomologicalComplex C₁ c₁ ⥤ HomologicalComplex C₂ c₂ ⥤ HomologicalComplex D c where
  obj K₁ :=
    { obj K₂ := mapBifunctorReg K₁ K₂ F c
      map g := mapBifunctorMapReg (𝟙 K₁) g F c
      map_id K₂ := ((F.map₂HomologicalComplex c₁ c₂ c).obj K₁).map_id K₂
      map_comp g g' := ((F.map₂HomologicalComplex c₁ c₂ c).obj K₁).map_comp g g' }
  map f :=
    { app K₂ := mapBifunctorMapReg f (𝟙 K₂) F c
      naturality _ _ g := ((F.map₂HomologicalComplex c₁ c₂ c).map f).naturality g }
  map_id K₁ := (F.map₂HomologicalComplex c₁ c₂ c).map_id K₁
  map_comp f f' := (F.map₂HomologicalComplex c₁ c₂ c).map_comp f f'

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁, (F.obj X₁).Additive]
  [∀ (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ F (.up ℤ)]

/-- Mathlib's shift on `F.map₂CochainComplex.obj K₁`, for the copy. -/
instance instCommShiftMap₂HomologicalComplexRegObj (K₁ : CochainComplex C₁ ℤ) :
    ((F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ)).obj K₁).CommShift ℤ :=
  inferInstanceAs ((F.map₂CochainComplex.obj K₁).CommShift ℤ)

/-- Mathlib's shift compatibility of `F.map₂CochainComplex.map f`, for the copy. -/
instance map₂HomologicalComplexReg_map_commShift {K₁ L₁ : CochainComplex C₁ ℤ} (f : K₁ ⟶ L₁) :
    NatTrans.CommShift ((F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ)).map f) ℤ :=
  inferInstanceAs (NatTrans.CommShift (F.map₂CochainComplex.map f) ℤ)

/-- Mathlib's shift on `F.map₂CochainComplex.flip.obj K₂`, for the copy. -/
instance instCommShiftMap₂HomologicalComplexRegFlipObj (K₂ : CochainComplex C₂ ℤ) :
    ((F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ)).flip.obj K₂).CommShift ℤ :=
  inferInstanceAs ((F.map₂CochainComplex.flip.obj K₂).CommShift ℤ)

/-- Mathlib's shift compatibility of `F.map₂CochainComplex.flip.map g`, for the copy. -/
instance map₂HomologicalComplexReg_flip_map_commShift {K₂ L₂ : CochainComplex C₂ ℤ}
    (g : K₂ ⟶ L₂) :
    NatTrans.CommShift ((F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ)).flip.map g) ℤ :=
  inferInstanceAs (NatTrans.CommShift (F.map₂CochainComplex.flip.map g) ℤ)

/-- Mathlib's `CommShift₂Int` structure on `F.map₂CochainComplex`, for the copy. -/
instance instCommShift₂IntMap₂HomologicalComplexReg :
    (F.map₂HomologicalComplexReg (.up ℤ) (.up ℤ) (.up ℤ)).CommShift₂Int :=
  inferInstanceAs F.map₂CochainComplex.CommShift₂Int

end CategoryTheory.Functor
