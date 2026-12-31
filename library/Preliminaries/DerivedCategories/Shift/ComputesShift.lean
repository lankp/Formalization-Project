/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Shift/ComputesShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Closure
public import Preliminaries.Categories.Localization.Saturated.Defs
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Objects that compute a right derived functor: isomorphisms and shifts

Whether an object computes the right derived functor of `F` along `S` depends only on its
isomorphism class, and is invariant under the shifts if `F` and `S` are compatible with them.

## Main results

* `CategoryTheory.Functor.ComputesRightDerived.of_isEquivalence`: invariance under equivalences.
* `CategoryTheory.Functor.ComputesRightDerived.of_iso`: invariance under isomorphisms.
* `CategoryTheory.Functor.computesRightDerived_shift_iff`: invariance under shifts.

## References

* [Stacks Project, Tag 05SY](https://stacks.math.columbia.edu/tag/05SY)
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']

namespace MorphismProperty

/-- A functor `E` with `T (E.map f) ↔ S f` and an isomorphism `E.obj X ≅ Y` induce a functor from
the morphisms in `S` with source `X` to the morphisms in `T` with source `Y`. -/
private def underMap {S : MorphismProperty C} {T : MorphismProperty D} [T.RespectsIso]
    (E : C ⥤ D) (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T (E.map f) ↔ S f) {X : C} {Y : D}
    (e : E.obj X ≅ Y) : S.Under ⊤ X ⥤ T.Under ⊤ Y where
  obj s := .mk ⊤ (e.inv ≫ E.map s.hom) ((T.cancel_left_of_respectsIso _ _).2 ((h _).2 s.prop))
  map f := Under.homMk (E.map f.right) ((Category.assoc _ _ _).trans
    congr(e.inv ≫ $((E.map_comp _ _).symm.trans congr(E.map $(Under.w f)))))

private lemma isEquivalence_underMap {S : MorphismProperty C} {T : MorphismProperty D}
    [T.RespectsIso] (E : C ⥤ D) [E.IsEquivalence] (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T (E.map f) ↔ S f)
    {X : C} {Y : D} (e : E.obj X ≅ Y) : (underMap E h e).IsEquivalence where
  faithful := ⟨fun h ↦ Under.Hom.ext (E.map_injective congr(($h).right))⟩
  full := ⟨fun {s t} g ↦ by
    let g' : E.obj s.right ⟶ E.obj t.right := g.right
    have hg : (e.inv ≫ E.map s.hom) ≫ g' = e.inv ≫ E.map t.hom := Under.w g
    have hg' : E.map (s.hom ≫ E.preimage g') = E.map t.hom := by
      rw [E.map_comp, E.map_preimage]
      simpa using hg
    exact ⟨Under.homMk (E.preimage g') (E.map_injective hg'), Under.Hom.ext (E.map_preimage g')⟩⟩
  essSurj := ⟨fun t ↦ by
    let i := E.objObjPreimageIso t.right
    refine ⟨.mk ⊤ (E.preimage (e.hom ≫ t.hom ≫ i.inv)) ((h _).1 ?_), ⟨Under.isoMk i ?_⟩⟩
    · rw [E.map_preimage]
      exact (T.cancel_left_of_respectsIso _ _).2 ((T.cancel_right_of_respectsIso _ _).2 t.prop)
    · change (e.inv ≫ E.map (E.preimage _)) ≫ i.hom = t.hom
      rw [E.map_preimage]
      simp⟩

end MorphismProperty

namespace Functor

/-- Let `E` be an equivalence that respects and detects the morphisms of `S` and `T`, and let
`E ⋙ F'` be isomorphic to `F ⋙ G`. If `X` computes the right derived functor of `F` along `S`, then
each object isomorphic to `E.obj X` computes that of `F'` along `T`. -/
theorem ComputesRightDerived.of_isEquivalence {S : MorphismProperty C} {T : MorphismProperty D}
    [S.ContainsIdentities] [T.ContainsIdentities] [T.RespectsIso] {F : C ⥤ C'} {F' : D ⥤ D'}
    (E : C ⥤ D) [E.IsEquivalence] (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), T (E.map f) ↔ S f) {G : C' ⥤ D'}
    (α : E ⋙ F' ≅ F ⋙ G) {X : C} {Y : D} (e : E.obj X ≅ Y) (hX : F.ComputesRightDerived S X) :
    F'.ComputesRightDerived T Y := by
  have := MorphismProperty.isEquivalence_underMap E h e
  let u := (MorphismProperty.underMap E h e).asEquivalence
  let β : u.functor ⋙ MorphismProperty.Under.forget T ⊤ Y ⋙ Under.forget Y ⋙ F' ≅
      (MorphismProperty.Under.forget S ⊤ X ⋙ Under.forget X ⋙ F) ⋙ G :=
    NatIso.ofComponents (fun s ↦ α.app s.right) (fun f ↦ α.hom.naturality f.right)
  let i : u.functor.obj (.mk ⊤ (𝟙 X) (S.id_mem X)) ≅ .mk ⊤ (𝟙 Y) (T.id_mem Y) :=
    MorphismProperty.Under.isoMk e (by
      change (e.inv ≫ E.map (𝟙 X)) ≫ e.hom = 𝟙 Y
      simp)
  rw [computesRightDerived_iff] at hX ⊢
  exact EssentiallyConstantInd.exists_isIso_of_equivalence u.inverse G
    ((leftUnitor _).symm ≪≫ isoWhiskerRight u.counitIso.symm _ ≪≫ associator _ _ _ ≪≫
      isoWhiskerLeft u.inverse β) (u.inverse.mapIso i.symm ≪≫ (u.unitIso.app _).symm) hX

/-- If `X` computes the right derived functor of `F`, then so does each object isomorphic to `X`. -/
theorem ComputesRightDerived.of_iso {S : MorphismProperty C} [S.ContainsIdentities] [S.RespectsIso]
    {F : C ⥤ D} {X Y : C} (e : X ≅ Y) (h : F.ComputesRightDerived S X) :
    F.ComputesRightDerived S Y :=
  h.of_isEquivalence (S := S) (T := S) (𝟭 C) (fun _ _ _ ↦ Iff.rfl) (G := 𝟭 D)
    (leftUnitor F ≪≫ (rightUnitor F).symm) e

/-- **Computing objects and shifts.** Let `F` commute with the shifts and let `S` be compatible with
them. An object `X` computes the right derived functor of `F` if and only if `X⟦n⟧` does. -/
@[stacks 05SY "(1)"]
theorem computesRightDerived_shift_iff [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    (S : MorphismProperty C) [S.ContainsIdentities] [S.RespectsIso] [S.IsCompatibleWithShift ℤ]
    (X : C) (n : ℤ) : F.ComputesRightDerived S X ↔ F.ComputesRightDerived S (X⟦n⟧) :=
  have h (m : ℤ) ⦃Y Z : C⦄ (f : Y ⟶ Z) := MorphismProperty.IsCompatibleWithShift.iff S f m
  ⟨fun hX ↦ hX.of_isEquivalence (shiftFunctor C n) (h n) (F.commShiftIso n) (Iso.refl _),
    fun hX ↦ hX.of_isEquivalence (shiftFunctor C (-n)) (h (-n)) (F.commShiftIso (-n))
      ((shiftFunctorCompIsoId C n (-n) (by simp)).app X)⟩

end Functor

end CategoryTheory
