/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import TriangulatedCategories.WeakApproximability.Characterizations
public import TriangulatedCategories.WeakApproximability.Defs
public import TriangulatedCategories.WeakApproximability.ZeroSubcategory

/-!
# The trivial recollement

* `trivialRecollement D : Recollement (ZeroSubcategory D) D D`: the recollement `0 → D → D` with
  `i_*` the inclusion of the zero objects, `i^* = i^! = 0` and `j_! = j^* = j_* = 𝟭`, for any
  triangulated `D`.

The standing setup `GluingSetup` for gluing weak approximability (a recollement with compact
generators, `t`-structures and one bound for the weak approximation data on the outer categories)
has an example on the trivial recollement `0 → ZeroSubcategory C → ZeroSubcategory C`:
`DCAG.Examples.nonempty_gluingSetup_zeroSub`.

The theorem that `D` is weakly approximable if and only if `Hom(G', G'[n]) = 0` for `n ≫ 0`
(`DCAG.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement`) is applied to
trivial recollements, among them `0 → D(A) → D(A)` for a commutative ring `A`, in
`FourierMukaiTheory/Examples/WeakApproximability/Recollement.lean`.

## References

* [LP26, Setups 4.1 and 4.4]
-/

@[expose] public section

namespace DCAG.WeakApproximability.NonVacuity

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe v u

noncomputable section

/-! ### The trivial recollement `0 → D → D` -/

section Trivial

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [CategoryTheory.IsTriangulated D]

/-- The functor `D ⥤ 0`. -/
def toZero : D ⥤ ZeroSubcategory D where
  obj _ := ⟨0, isZero_zero D⟩
  map _ := 0
  map_id _ := (ZeroSubcategory.isZero _).eq_of_src _ _
  map_comp _ _ := (ZeroSubcategory.isZero _).eq_of_src _ _

instance : (toZero D).CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents
    (fun _ ↦ (ZeroSubcategory.isZero _).iso (ZeroSubcategory.isZero _))
    (fun _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _)
  commShiftIso_zero :=
    Iso.ext (NatTrans.ext (funext fun _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _))
  commShiftIso_add _ _ :=
    Iso.ext (NatTrans.ext (funext fun _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _))

instance : (toZero D).IsTriangulated where
  map_distinguished _ _ := ZeroSubcategory.mem_distTriang _

/-- `i^* ⊣ i_*`. -/
def iStarAdj : toZero D ⊣ (zeroObjects D).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _
          right_inv := fun _ ↦ Y.property.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _
      homEquiv_naturality_right := fun {_ _ Y'} _ _ ↦ Y'.property.eq_of_tgt _ _ }

/-- `i_* ⊣ i^!`. -/
def iLowerAdj : (zeroObjects D).ι ⊣ toZero D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y _ ↦
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Y.property.eq_of_src _ _
          right_inv := fun _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _ }
      homEquiv_naturality_left_symm := fun {X' _ _} _ _ ↦ X'.property.eq_of_src _ _
      homEquiv_naturality_right := fun _ _ ↦ (ZeroSubcategory.isZero _).eq_of_src _ _ }

/-- **The trivial recollement** `0 → D → D`: `D_Z = 0`, `i_*` the inclusion of
the zero objects, `i^* = i^! = 0`, and `j_! = j^* = j_* = 𝟭`. -/
def trivialRecollement : Recollement (ZeroSubcategory D) D D where
  iStar := toZero D
  iLower := (zeroObjects D).ι
  iShriek := toZero D
  jShriek := 𝟭 D
  jStar := 𝟭 D
  jUpper := 𝟭 D
  iStarAdj := iStarAdj D
  iLowerAdj := iLowerAdj D
  jShriekAdj := Adjunction.id
  jStarAdj := Adjunction.id
  kernel X := ⟨fun ⟨e⟩ ↦ ⟨⟨X, IsZero.of_iso (isZero_zero D) e⟩, ⟨Iso.refl _⟩⟩,
    fun ⟨Y, ⟨e⟩⟩ ↦ ⟨e ≪≫ Y.property.isoZero⟩⟩
  iLowerCompJStarIso := (Functor.isZero _ fun Y ↦ Y.property).isoZero
  jUpperCompIShriekIso := (Functor.isZero _ fun _ ↦ ZeroSubcategory.isZero _).isoZero
  jShriekCompIStarIso := (Functor.isZero _ fun _ ↦ ZeroSubcategory.isZero _).isoZero
  firstConnecting := 0
  secondConnecting := 0
  first_distinguished X := by
    refine isomorphic_distinguished _ (contractible_distinguished X) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Adjunction.id]; rfl) ((isZero_zero D).eq_of_tgt _ _)
      ((isZero_zero D).eq_of_src _ _)
  second_distinguished X := by
    refine isomorphic_distinguished _ (contractible_distinguished₁ X) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero D).eq_of_src _ _) (by simp [Adjunction.id]) (by simp)

end Trivial

/-! ### Compact generation of the trivial `t`-structure -/

/-- The trivial `t`-structure of `ZeroSubcategory C` is compactly generated by every object. -/
lemma le_zero_eq_coprod (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (G : ZeroSubcategory C) :
    (ZeroSubcategory.tStructure C).le 0 = Coprod.{v} (shiftTail G 0) :=
  (ZeroSubcategory.tStructure_le C 0).trans (eq_top_iff.2 fun X _ ↦ .of_mem _ <| shiftTail_iff.mpr
    ⟨0, le_rfl, ⟨(ZeroSubcategory.isZero X).iso (ZeroSubcategory.isZero _)⟩⟩).symm

end

end DCAG.WeakApproximability.NonVacuity
