/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap

/-!
# The pushforward of a base change map as a projection-formula map

Consider a square of functors
```
     Lf
  A ---→ B
Lg |     | Lg'
   v     v
  A' --→ B'
     Lf'
```
with adjunctions `Lf ⊣ Rf`, `Lf' ⊣ Rf'`, `Lg ⊣ Rg`, `Lg' ⊣ Rg'` and isomorphisms
`eg : Lg ⋙ Lf' ≅ Lc` and `ef : Lf ⋙ Lg' ≅ Lc`. The functor `Rg` carries the base change map
`Lg (Rf K) ⟶ Rf' (Lg' K)` to the mate under `Lf ⊣ Rf` of the comparison
`Lf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Lf`, up to the isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg`.

For a cartesian square of schemes with `g` affine ([Stacks, Tag 08IB]) the functors `Rg_* Lg^*` and
`Rg'_* L(g')^*` are the tensor products with `g_*𝒪_{S'}` and `g'_*𝒪_{X'}`, and the mate is the map
`Rf_*K ⊗^𝐋 A ⟶ Rf_*(K ⊗^𝐋 Lf^*A)` of the projection formula at `A = g_*𝒪_{S'}`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### The coherence -/

section Square

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Rg : A' ⥤ A} {Lg' : B ⥤ B'} {Rg' : B' ⥤ B} {Lc : A ⥤ B'}

variable (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The comparison `Lg ⋙ Lf' ≅ Lf ⋙ Lg'` of the two composites around the square, as an
isomorphism.  Its forward map is `DCAG.CategoryTheory.BaseChange.pullbackComparison`. -/
def pullbackComparisonIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg' := eg ≪≫ ef.symm

/-- The base change morphism `Rg ⋙ Lf ⟶ Lf' ⋙ Rg'` of the transposed square. -/
def transposedTwoSquare : TwoSquare Rg Lf' Lf Rg' :=
  mateEquiv adjg adjg' (TwoSquare.mk _ _ _ _ (pullbackComparisonIso eg ef).inv)

/-- The comparison `Lf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Lf` of the two endofunctors, obtained by
pasting the comparison of the two composites around the square with the base change morphism of
the transposed square. -/
def pullbackPushforwardSquare : TwoSquare (Lg ⋙ Rg) Lf Lf (Lg' ⋙ Rg') :=
  pullbackComparison eg ef ≫ₕ transposedTwoSquare adjg adjg' eg ef

/-- The projection-formula morphism `Rf ⋙ (Lg ⋙ Rg) ⟶ (Lg' ⋙ Rg') ⋙ Rf`, the mate of
`pullbackPushforwardSquare`. -/
def projectionTwoSquare : TwoSquare Rf (Lg' ⋙ Rg') (Lg ⋙ Rg) Rf :=
  mateEquiv adjf adjf (pullbackPushforwardSquare adjg adjg' eg ef)

/-- The conjugate isomorphism `Rg' ⋙ Rf ≅ Rf' ⋙ Rg` of the right adjoints of the two composites
around the square. -/
def rightCompositeIso : Rg' ⋙ Rf ≅ Rf' ⋙ Rg :=
  conjugateIsoEquiv (adjf.comp adjg') (adjg.comp adjf') (pullbackComparisonIso eg ef)

/-- The inverse of `rightCompositeIso` is the conjugate of the inverse of
`pullbackComparisonIso`. -/
lemma rightCompositeIso_inv :
    (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv =
      conjugateEquiv (adjg.comp adjf') (adjf.comp adjg') (pullbackComparisonIso eg ef).inv :=
  rfl

/-- The mate, under `Lf' ⊣ Rf'` and `Lf ⊣ Rf`, of the transposed base change morphism is the
inverse of the conjugate isomorphism of the right adjoints of the two composites around the
square. -/
theorem mateEquiv_transposedTwoSquare :
    mateEquiv adjf' adjf (transposedTwoSquare adjg adjg' eg ef) =
      (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv := by
  rw [rightCompositeIso_inv, transposedTwoSquare]
  exact iterated_mateEquiv_conjugateEquiv adjg adjg' adjf adjf'
    (TwoSquare.mk _ _ _ _ (pullbackComparisonIso eg ef).inv)

/-- The projection-formula morphism at `K` is `Rg` of the base change map at `K` followed by the
isomorphism of the composites of right adjoints. -/
theorem projectionTwoSquare_app (K : B) :
    (projectionTwoSquare adjf adjg adjg' eg ef).app K =
      Rg.map (map adjf adjf' eg ef K) ≫
        (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv.app (Lg'.obj K) := by
  rw [projectionTwoSquare, pullbackPushforwardSquare,
    mateEquiv_vcomp adjf adjf' adjf (pullbackComparison eg ef)
      (transposedTwoSquare adjg adjg' eg ef),
    ← mateEquiv_transposedTwoSquare adjf adjf' adjg adjg' eg ef]
  simp [TwoSquare.vComp, map, twoSquare]

/-- `Rg` of the base change map at `K` is the projection-formula morphism at `K` followed by the
isomorphism of the composites of right adjoints. -/
theorem pushforward_map_eq (K : B) :
    Rg.map (map adjf adjf' eg ef K) =
      (projectionTwoSquare adjf adjg adjg' eg ef).app K ≫
        (rightCompositeIso adjf adjf' adjg adjg' eg ef).hom.app (Lg'.obj K) := by
  rw [projectionTwoSquare_app, Category.assoc,
    ← NatTrans.comp_app, (rightCompositeIso adjf adjf' adjg adjg' eg ef).inv_hom_id]
  simp

end Square

end DCAG.CategoryTheory.BaseChange

end
