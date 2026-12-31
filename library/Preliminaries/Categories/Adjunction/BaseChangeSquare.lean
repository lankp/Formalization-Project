/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates

/-!
# The base change map of a square of adjunctions

Consider a square of functors
```
     Lf
  A ---→ B
Lg |     | Lg'
   v     v
  A' --→ B'
     Lf'
```
with adjunctions `Lf ⊣ Rf` and `Lf' ⊣ Rf'` and isomorphisms `eg : Lg ⋙ Lf' ≅ Lc` and
`ef : Lf ⋙ Lg' ≅ Lc`. The *base change* map `Rf ⋙ Lg ⟶ Lg' ⋙ Rf'` is the mate of
`Lg ⋙ Lf' ⟶ Lf ⋙ Lg'`. -/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc : A ⥤ B'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The isomorphism `Lg ⋙ Lf' ≅ Lf ⋙ Lg'` through `Lc`, as a square. -/
def pullbackComparison : TwoSquare Lg Lf Lf' Lg' :=
  TwoSquare.mk _ _ _ _ (eg.hom ≫ ef.inv)

/-- The base change morphism of functors `Rf ⋙ Lg ⟶ Lg' ⋙ Rf'`, the mate of `pullbackComparison`. -/
def twoSquare : TwoSquare Rf Lg' Lg Rf' :=
  mateEquiv adjf adjf' (pullbackComparison eg ef)

/-- The base change map `Lg (Rf K) ⟶ Rf' (Lg' K)` at an object `K`. -/
def map (K : B) : Lg.obj (Rf.obj K) ⟶ Rf'.obj (Lg'.obj K) :=
  (twoSquare adjf adjf' eg ef).app K

/-- The transpose of the base change map under `Lf' ⊣ Rf'` is `Lf' (Lg (Rf K)) ≅ Lg' (Lf (Rf K))`
followed by `Lg'` of the counit of `Lf ⊣ Rf`. -/
@[simp]
theorem homEquiv_symm_map (K : B) :
    (adjf'.homEquiv (Lg.obj (Rf.obj K)) (Lg'.obj K)).symm (map adjf adjf' eg ef K) =
      eg.hom.app (Rf.obj K) ≫ ef.inv.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K) := by
  rw [map, twoSquare, Adjunction.homEquiv_counit, mateEquiv_counit]
  simp only [pullbackComparison, NatTrans.comp_app, Category.assoc]

/-- The base change map is the transpose under `Lf' ⊣ Rf'` of `Lf' (Lg (Rf K)) ≅ Lg' (Lf (Rf K))`
followed by `Lg'` of the counit of `Lf ⊣ Rf`. -/
theorem map_eq (K : B) :
    map adjf adjf' eg ef K =
      adjf'.homEquiv (Lg.obj (Rf.obj K)) (Lg'.obj K)
        (eg.hom.app (Rf.obj K) ≫ ef.inv.app (Rf.obj K) ≫ Lg'.map (adjf.counit.app K)) := by
  rw [← homEquiv_symm_map, Equiv.apply_symm_apply]

/-- The base change map is natural in the object. -/
theorem map_naturality {K L : B} (u : K ⟶ L) :
    Lg.map (Rf.map u) ≫ map adjf adjf' eg ef L =
      map adjf adjf' eg ef K ≫ Rf'.map (Lg'.map u) :=
  (twoSquare adjf adjf' eg ef).naturality u

end DCAG.CategoryTheory.BaseChange

end
