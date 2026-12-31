/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TotalComplexTransportShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport

/-!
# Total complexes under a functor and the shift

Let the additive functor `Φ` send the bifunctor `F` to `F'` along `Φ₁` and `Φ₂`. The isomorphism
`Φ(Tot F(K, L)) ≅ Tot F'(Φ₁ K, Φ₂ L)` of total complexes commutes with the shift in both variables.

## Main definitions

* `CategoryTheory.Functor.mapBifunctorTotalBifunctorIso`: the isomorphism, as one of bifunctors.

## Main results

* `CategoryTheory.Functor.mapBifunctorTotalIso_commShift₁` and
  `CategoryTheory.Functor.mapBifunctorTotalIso_commShift₂`: the statement for each variable.
* `CategoryTheory.Functor.mapBifunctorTotalBifunctorIso_commShift₂`: the statement for both
  variables, as an instance.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory Category Limits Preadditive

namespace CategoryTheory.Functor

universe vA vB vA' vB' uA uB uA' uB' v v' u u'

variable {A : Type uA} {B : Type uB} {D : Type u} {A' : Type uA'} {B' : Type uB'} {D' : Type u'}
  [Category.{vA} A] [Category.{vB} B] [Category.{v} D]
  [Category.{vA'} A'] [Category.{vB'} B'] [Category.{v'} D']
  [Preadditive A] [Preadditive B] [Preadditive D]
  [Preadditive A'] [Preadditive B'] [Preadditive D']
  (F : A ⥤ B ⥤ D) (F' : A' ⥤ B' ⥤ D')
  [F.Additive] [∀ X, (F.obj X).Additive]
  [F'.Additive] [∀ X, (F'.obj X).Additive]
  (Φ₁ : A ⥤ A') (Φ₂ : B ⥤ B') (Φ : D ⥤ D') [Φ₁.Additive] [Φ₂.Additive] [Φ.Additive]
  (ε : ∀ (a : A) (b : B), Φ.obj ((F.obj a).obj b) ≅ (F'.obj (Φ₁.obj a)).obj (Φ₂.obj b))
  (hε₁ : ∀ {a a' : A} (f : a ⟶ a') (b : B),
    Φ.map ((F.map f).app b) ≫ (ε a' b).hom =
      (ε a b).hom ≫ (F'.map (Φ₁.map f)).app (Φ₂.obj b))
  (hε₂ : ∀ (a : A) {b b' : B} (g : b ⟶ b'),
    Φ.map ((F.obj a).map g) ≫ (ε a b').hom =
      (ε a b).hom ≫ (F'.obj (Φ₁.obj a)).map (Φ₂.map g))
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ),
    HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [∀ (K : CochainComplex A' ℤ) (L : CochainComplex B' ℤ),
    HomologicalComplex.HasMapBifunctor K L F' (ComplexShape.up ℤ)]
  [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ),
    HomologicalComplex₂.HasTotal (HomologicalComplex₂.mapBicomplex Φ
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj K).obj L)) (ComplexShape.up ℤ)]
  [∀ n : ℤ, Limits.PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⁻¹' {n})) Φ]

variable (K : CochainComplex A ℤ) (L : CochainComplex B ℤ)

/-- The isomorphism of the total complexes commutes with the shift in the first variable. -/
theorem mapBifunctorTotalIso_commShift₁ (x : ℤ) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CochainComplex.mapBifunctorShift₁Iso K L F x).hom ≫
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso x).hom.app
          (CochainComplex.mapBifunctor K L F) ≫
        (CategoryTheory.shiftFunctor (CochainComplex D' ℤ) x).map
          (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) hε₁ hε₂ K L).hom =
      (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) hε₁ hε₂ (K⟦x⟧) L).hom ≫
        HomologicalComplex.mapBifunctorMap
          (((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso x).hom.app K)
          (𝟙 ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) F'
          (ComplexShape.up ℤ) ≫
        (CochainComplex.mapBifunctorShift₁Iso
          ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F' x).hom := by
  refine (Iso.inv_comp_eq _).mp ?_
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  rw [ι_mapBifunctorTotalIso_inv_assoc F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      hε₁ hε₂ (K⟦x⟧) L p q n hpq, HomologicalComplex.ι_mapBifunctorMap_assoc]
  dsimp only [Functor.mapHomologicalComplex_map_f, Functor.comp_obj]
  rw [← Functor.map_comp_assoc,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f K L F x p q n hpq (p + x) (n + x) rfl rfl,
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f
      ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F' x p q n hpq
      (p + x) (n + x) rfl rfl]
  have key := ι_mapBifunctorTotalIso_hom F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) (c := ComplexShape.up ℤ) hε₁ hε₂ K L (p + x) q (n + x)
    (by dsimp at hpq ⊢; lia)
  simp [key]

/-- The isomorphism of the total complexes commutes with the shift in the second variable. -/
theorem mapBifunctorTotalIso_commShift₂ (y : ℤ) :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CochainComplex.mapBifunctorShift₂Iso K L F y).hom ≫
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso y).hom.app
          (CochainComplex.mapBifunctor K L F) ≫
        (CategoryTheory.shiftFunctor (CochainComplex D' ℤ) y).map
          (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) hε₁ hε₂ K L).hom =
      (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) hε₁ hε₂ K (L⟦y⟧)).hom ≫
        HomologicalComplex.mapBifunctorMap
          (𝟙 ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
          (((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso y).hom.app L) F'
          (ComplexShape.up ℤ) ≫
        (CochainComplex.mapBifunctorShift₂Iso
          ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F' y).hom := by
  refine (Iso.inv_comp_eq _).mp ?_
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  rw [ι_mapBifunctorTotalIso_inv_assoc F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      hε₁ hε₂ K (L⟦y⟧) p q n hpq, HomologicalComplex.ι_mapBifunctorMap_assoc]
  dsimp only [Functor.mapHomologicalComplex_map_f, Functor.comp_obj]
  rw [← Functor.map_comp_assoc,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f K L F y p q n hpq (q + y) (n + y) rfl rfl,
    CochainComplex.ι_mapBifunctorShift₂Iso_hom_f
      ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) F' y p q n hpq
      (q + y) (n + y) rfl rfl]
  have key := ι_mapBifunctorTotalIso_hom F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) (c := ComplexShape.up ℤ) hε₁ hε₂ K L p (q + y) (n + y)
    (by dsimp at hpq ⊢; lia)
  simp [key]

/-- The isomorphism of the total complexes commutes with the shift in the first variable, stated for
the compositions of functors. -/
theorem commShiftIso_hom_app_comp_mapBifunctorTotalIso₁ (x : ℤ) :
    ((F.map₂CochainComplex.flip.obj L ⋙
            Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso x).hom.app K ≫
        (CategoryTheory.shiftFunctor (CochainComplex D' ℤ) x).map
          (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) hε₁ hε₂ K L).hom =
      (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) hε₁ hε₂ (K⟦x⟧) L).hom ≫
        ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          F'.map₂CochainComplex.flip.obj
            ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)).commShiftIso x).hom.app K := by
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc]
  exact mapBifunctorTotalIso_commShift₁ F F' Φ₁ Φ₂ Φ ε hε₁ hε₂ K L x

/-- The isomorphism of the total complexes commutes with the shift in the second variable, stated
for the compositions of functors. -/
theorem commShiftIso_hom_app_comp_mapBifunctorTotalIso₂ (y : ℤ) :
    ((F.map₂CochainComplex.obj K ⋙
            Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso y).hom.app L ≫
        (CategoryTheory.shiftFunctor (CochainComplex D' ℤ) y).map
          (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            (ComplexShape.up ℤ) hε₁ hε₂ K L).hom =
      (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) hε₁ hε₂ K (L⟦y⟧)).hom ≫
        ((Φ₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          F'.map₂CochainComplex.obj
            ((Φ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).commShiftIso y).hom.app L := by
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc]
  exact mapBifunctorTotalIso_commShift₂ F F' Φ₁ Φ₂ Φ ε hε₁ hε₂ K L y

/-- The isomorphism of the total complexes, as one of bifunctors on complexes. -/
noncomputable def mapBifunctorTotalBifunctorIso :
    F.map₂CochainComplex ⋙ (Functor.whiskeringRight _ _ _).obj
          (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      Φ₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ (F'.map₂CochainComplex ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (Φ₂.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun L ↦ mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) hε₁ hε₂ K L)
      (fun {L L'} v ↦ by
        have h := mapBifunctorTotalIso_hom_naturality F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) (c := ComplexShape.up ℤ) hε₁ hε₂ K K L L' (𝟙 K) v
        rw [Functor.map_id] at h
        exact h))
    (fun {K K'} u ↦ NatTrans.ext (funext fun L ↦ by
      have h := mapBifunctorTotalIso_hom_naturality F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (c := ComplexShape.up ℤ) hε₁ hε₂ K K' L L u (𝟙 L)
      rw [Functor.map_id] at h
      exact h))

/-- The isomorphism of the bifunctors commutes with the shift in both variables. -/
instance mapBifunctorTotalBifunctorIso_commShift₂ :
    NatTrans.CommShift₂Int
      (mapBifunctorTotalBifunctorIso F F' Φ₁ Φ₂ Φ ε hε₁ hε₂).hom where
  commShift_app K := ⟨fun y ↦ NatTrans.ext (funext fun L ↦
    commShiftIso_hom_app_comp_mapBifunctorTotalIso₂ F F' Φ₁ Φ₂ Φ ε hε₁ hε₂ K L y)⟩
  commShift_flipApp L := ⟨fun x ↦ NatTrans.ext (funext fun K ↦
    commShiftIso_hom_app_comp_mapBifunctorTotalIso₁ F F' Φ₁ Φ₂ Φ ε hε₁ hε₂ K L x)⟩

/-- The values of the inverse are the inverses of the isomorphisms of the total complexes. -/
theorem mapBifunctorTotalBifunctorIso_inv_app_app :
    ((mapBifunctorTotalBifunctorIso F F' Φ₁ Φ₂ Φ ε hε₁ hε₂).inv.app K).app L =
      (mapBifunctorTotalIso F F' Φ₁ Φ₂ Φ ε (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) hε₁ hε₂ K L).inv :=
  rfl

end CategoryTheory.Functor
