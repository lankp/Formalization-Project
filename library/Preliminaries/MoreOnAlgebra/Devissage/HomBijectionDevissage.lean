/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Devissage/HomBijectionDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# Natural maps between groups of morphisms on a triangulated category

Let `E` and `F` be exact functors from a triangulated category `D`, and let
`ψ_L : Hom(E(L), Z₁) → Hom(F(L), Z₂)` be additive maps that are natural in `L`. The objects `L` for
which `ψ` is bijective on all shifts of `L` are closed under shifts, cones and the direct sums that
`E` and `F` preserve. The maps need not commute with the shift.

## Main definitions

* `DCAG.CompactDevissage.shiftBijective`: the property of the objects `L`.

## Main results

* `DCAG.CompactDevissage.bijective_obj₂_of_distTriang`: the five lemma for `ψ`.
* `DCAG.CompactDevissage.shiftBijective_shift`, `DCAG.CompactDevissage.shiftBijective_obj₃` and
  `DCAG.CompactDevissage.shiftBijective_of_colimitsOfShape`: the closure under shifts, cones and
  direct sums.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor CategoryTheory.ObjectProperty

namespace DCAG.CompactDevissage

universe v v₁ v₂ v₃ u u₁ u₂ u₃

section HomBijection

variable {D : Type u} [Category.{v} D] {D₁ : Type u₁} [Category.{v₁} D₁]
  {D₂ : Type u₂} [Category.{v₂} D₂] (E : D ⥤ D₁) (F : D ⥤ D₂) {Z₁ : D₁} {Z₂ : D₂}
  (ψ : ∀ L : D, (E.obj L ⟶ Z₁) → (F.obj L ⟶ Z₂))
  (hnat : ∀ {L L' : D} (ℓ : L ⟶ L') (x : E.obj L' ⟶ Z₁), ψ L (E.map ℓ ≫ x) = F.map ℓ ≫ ψ L' x)

section Additive

variable [Preadditive D₁] [Preadditive D₂]
  (hadd : ∀ (L : D) (x x' : E.obj L ⟶ Z₁), ψ L (x + x') = ψ L x + ψ L x')

include hadd in
/-- The map `ψ_L` sends zero to zero. -/
theorem map_zero_of_add (L : D) : ψ L 0 = 0 := by
  have h := hadd L 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

include hadd in
/-- The map `ψ_L` commutes with differences. -/
theorem map_sub_of_add (L : D) (x x' : E.obj L ⟶ Z₁) : ψ L (x - x') = ψ L x - ψ L x' :=
  eq_sub_of_add_eq (by rw [← hadd, sub_add_cancel])

include hadd in
/-- The map `ψ_L` is injective if its kernel is zero. -/
theorem injective_of_eq_zero {L : D} (h : ∀ x, ψ L x = 0 → x = 0) : Function.Injective (ψ L) :=
  fun x x' hx ↦ sub_eq_zero.mp (h _ (by rw [map_sub_of_add E F ψ hadd, hx, sub_self]))

end Additive

include hnat in
/-- If `ψ` is bijective on `L`, it is bijective on every object isomorphic to `L`. -/
theorem bijective_of_iso {L L' : D} (e : L ≅ L') (h : Function.Bijective (ψ L)) :
    Function.Bijective (ψ L') := by
  refine ⟨fun x x' hxx' ↦ ?_, fun b ↦ ?_⟩
  · have hx : E.map e.hom ≫ x = E.map e.hom ≫ x' := h.1 (by rw [hnat, hnat, hxx'])
    exact (cancel_epi _).1 hx
  · obtain ⟨a, ha⟩ := h.2 (F.map e.hom ≫ b)
    refine ⟨E.map e.inv ≫ a, ?_⟩
    rw [hnat, ha, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id, Category.id_comp]

include hnat in
/-- If `ψ` is bijective on the summands of a direct sum that `E` and `F` preserve, it is bijective
on the direct sum. -/
theorem bijective_of_isColimit {J : Type*} {G : Discrete J ⥤ D} {c : Cocone G} (hc : IsColimit c)
    [PreservesColimit G E] [PreservesColimit G F] (h : ∀ j, Function.Bijective (ψ (G.obj j))) :
    Function.Bijective (ψ c.pt) := by
  have hcE : IsColimit (E.mapCocone c) := isColimitOfPreserves E hc
  have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  refine ⟨fun x x' hxx' ↦ hcE.hom_ext fun j ↦ (h j).1 ?_, fun b ↦ ?_⟩
  · exact (hnat (c.ι.app j) x).trans
      ((congrArg (fun t ↦ F.map (c.ι.app j) ≫ t) hxx').trans (hnat (c.ι.app j) x').symm)
  · choose a ha using fun j ↦ (h j).2 (F.map (c.ι.app j) ≫ b)
    let s : Cocone (G ⋙ E) := ⟨Z₁, Discrete.natTrans a⟩
    refine ⟨hcE.desc s, hcF.hom_ext fun j ↦ ?_⟩
    exact (hnat (c.ι.app j) _).symm.trans ((congrArg (ψ (G.obj j)) (hcE.fac s j)).trans (ha j))

section Shift

variable [HasShift D ℤ]

/-- The objects on all shifts of which `ψ` is bijective. -/
def shiftBijective : ObjectProperty D :=
  fun L ↦ ∀ n : ℤ, Function.Bijective (ψ (L⟦n⟧))

include hnat in
/-- The shifts of an object in `shiftBijective` are in `shiftBijective`. -/
theorem shiftBijective_shift (L : D) (m : ℤ) (h : shiftBijective E F ψ L) :
    shiftBijective E F ψ (L⟦m⟧) :=
  fun n ↦ bijective_of_iso E F ψ hnat ((shiftFunctorAdd' D m n (m + n) rfl).app L) (h (m + n))

include hnat in
/-- A direct sum that `E` and `F` preserve of objects in `shiftBijective` is in `shiftBijective`. -/
theorem shiftBijective_of_colimitsOfShape {J : Type*} [PreservesColimitsOfShape (Discrete J) E]
    [PreservesColimitsOfShape (Discrete J) F] (X : D)
    (hX : (shiftBijective E F ψ).colimitsOfShape (Discrete J) X) : shiftBijective E F ψ X := by
  obtain ⟨p⟩ := hX
  intro n
  exact bijective_of_isColimit E F ψ hnat (G := p.diag ⋙ shiftFunctor D n)
    (isColimitOfPreserves (shiftFunctor D n) p.isColimit) fun j ↦ p.prop_diag_obj j n

end Shift

section Triangulated

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [Preadditive D₁] [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁] [Preadditive D₂] [HasZeroObject D₂]
  [HasShift D₂ ℤ] [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]
  [E.CommShift ℤ] [F.CommShift ℤ] [E.IsTriangulated] [F.IsTriangulated]
  (hadd : ∀ (L : D) (x x' : E.obj L ⟶ Z₁), ψ L (x + x') = ψ L x + ψ L x')

/-- Let `T` be a distinguished triangle and `G` an exact functor. A morphism from `G(T₂)` that
vanishes on `G(T₁)` factors through `G(T₃)`. -/
theorem exists_eq_map_comp_of_distTriang {D' : Type u₃} [Category.{v₃} D'] [Preadditive D']
    [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
    (G : D ⥤ D') [G.CommShift ℤ] [G.IsTriangulated] (T : Triangle D) (hT : T ∈ distTriang D)
    {Z : D'} (x : G.obj T.obj₂ ⟶ Z) (hx : G.map T.mor₁ ≫ x = 0) :
    ∃ y : G.obj T.obj₃ ⟶ Z, x = G.map T.mor₂ ≫ y :=
  Triangle.yoneda_exact₂ _ (G.map_distinguished T hT) x hx

include hnat hadd in
/-- Let `A ⟶ B ⟶ C ⟶ A⟦1⟧` be a distinguished triangle. If `ψ` is bijective on `A` and `C`,
surjective on `A⟦1⟧` and injective on `C⟦-1⟧`, it is bijective on `B`. -/
theorem bijective_obj₂_of_distTriang (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : Function.Bijective (ψ T.obj₁)) (h₃ : Function.Bijective (ψ T.obj₃))
    (h₁s : Function.Surjective (ψ (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃i : Function.Injective (ψ (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (ψ T.obj₂) := by
  have hrot := rot_of_distTriang T hT
  have hinv := inv_rot_of_distTriang T hT
  refine ⟨injective_of_eq_zero E F ψ hadd fun x hx ↦ ?_, fun b ↦ ?_⟩
  · have hux : E.map T.mor₁ ≫ x = 0 := h₁.1 (by
      rw [hnat, hx, Limits.comp_zero, map_zero_of_add E F ψ hadd])
    obtain ⟨y, rfl⟩ := exists_eq_map_comp_of_distTriang E T hT x hux
    have hy : F.map T.mor₂ ≫ ψ T.obj₃ y = 0 := by rw [← hnat]; exact hx
    obtain ⟨z₂, hz₂⟩ := exists_eq_map_comp_of_distTriang F T.rotate hrot (ψ T.obj₃ y) hy
    obtain ⟨z₁, rfl⟩ := h₁s z₂
    have hy' : y = E.map T.mor₃ ≫ z₁ := h₃.1 (by rw [hnat]; exact hz₂)
    rw [hy', ← Category.assoc, ← E.map_comp, comp_distTriang_mor_zero₂₃ T hT, E.map_zero,
      Limits.zero_comp]
  · obtain ⟨a, ha⟩ := h₁.2 (F.map T.mor₁ ≫ b)
    let w' : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have h0 : w' ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hinv
    have hwa : E.map w' ≫ a = 0 := by
      refine h₃i ((hnat w' a).trans ?_)
      rw [map_zero_of_add E F ψ hadd, ha, ← Category.assoc, ← F.map_comp, h0, F.map_zero,
        Limits.zero_comp]
    obtain ⟨s, hs⟩ : ∃ s : E.obj T.obj₂ ⟶ Z₁, a = E.map T.mor₁ ≫ s :=
      exists_eq_map_comp_of_distTriang E T.invRotate hinv a hwa
    have hbs : F.map T.mor₁ ≫ (b - ψ T.obj₂ s) = 0 := by
      rw [Preadditive.comp_sub, ← ha, ← hnat, ← hs, sub_self]
    obtain ⟨c, hc⟩ := exists_eq_map_comp_of_distTriang F T hT _ hbs
    obtain ⟨y, rfl⟩ := h₃.2 c
    refine ⟨s + E.map T.mor₂ ≫ y, ?_⟩
    rw [hadd, hnat, ← hc, add_sub_cancel]

include hnat hadd in
/-- If the first two objects of a distinguished triangle are in `shiftBijective`, so is the third.
-/
theorem shiftBijective_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : shiftBijective E F ψ T.obj₁) (h₂ : shiftBijective E F ψ T.obj₂) :
    shiftBijective E F ψ T.obj₃ := by
  intro n
  have hTn := Triangle.shift_distinguished _ (rot_of_distTriang T hT) n
  refine bijective_obj₂_of_distTriang E F ψ hnat hadd _ hTn (h₂ n) ?_ ?_ ?_
  · exact bijective_of_iso E F ψ hnat ((shiftFunctorAdd' D 1 n (1 + n) rfl).app T.obj₁)
      (h₁ (1 + n))
  · exact (bijective_of_iso E F ψ hnat ((shiftFunctorAdd' D n 1 (n + 1) rfl).app T.obj₂)
      (h₂ (n + 1))).2
  · exact (bijective_of_iso E F ψ hnat
      ((shiftFunctorAdd' D (1 + n) (-1) n (by lia)).app T.obj₁ ≪≫
        (shiftFunctor D (-1)).mapIso ((shiftFunctorAdd' D 1 n (1 + n) rfl).app T.obj₁))
      (h₁ n)).1

end Triangulated

end HomBijection

end DCAG.CompactDevissage
