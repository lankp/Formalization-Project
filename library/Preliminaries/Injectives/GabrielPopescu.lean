/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/GabrielPopescu.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# Derived values of functors on homotopy categories

## Main definitions

* `DCAG.Injectives.isTerminalUnderKInjective`: a quasi-isomorphism to a K-injective complex is a
  terminal object of the category of quasi-isomorphisms from its source.
* `DCAG.Injectives.coneOfInvertedMorphisms`: the cone of a functor that inverts `W` over the
  morphisms of `W` to an object.

## Main results

* `DCAG.Injectives.coneOfInvertedMorphisms_isLeftDerivedValueAt`: a functor that inverts `W` is its
  own left derived functor.
* `DCAG.Injectives.coconeOfTerminalUnder_isRightDerivedValueAt`: a terminal object of the category
  of morphisms of `W` from an object computes the right derived functor there.

## References

* [Stacks Project, Tag 0F5V](https://stacks.math.columbia.edu/tag/0F5V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Injectives

/-- A quasi-isomorphism to a K-injective complex is a terminal object of the category of
quasi-isomorphisms from its source. -/
noncomputable def isTerminalUnderKInjective
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {K : HomotopyCategory A (ComplexShape.up ℤ)} (I : CochainComplex A ℤ)
    [I.IsKInjective] (q : K ⟶ (HomotopyCategory.quotient A (.up ℤ)).obj I)
    (hq : HomotopyCategory.quasiIso A (.up ℤ) q) :
    Limits.IsTerminal (MorphismProperty.Under.mk ⊤ q hq) := by
  have hI : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).isLocal
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) :=
    ((CochainComplex.isKInjective_tfae I).out 1 2).mp (by assumption)
  exact Limits.IsTerminal.ofUniqueHom
    (fun s ↦ MorphismProperty.Under.homMk _ ((hI s.hom s.prop).2 q).choose_spec)
    (fun s a ↦ MorphismProperty.Under.Hom.ext
      ((hI s.hom s.prop).1 ((MorphismProperty.Under.w a).trans
        ((hI s.hom s.prop).2 q).choose_spec.symm)))

/-- Let `F` invert the morphisms of `W`. The cone with vertex `F(X)` over the morphisms
`s : Y ⟶ X` of `W`, with projections the inverses of the `F(s)`. -/
noncomputable def coneOfInvertedMorphisms
    {A : Type*} {B : Type*} [Category A] [Category B]
    (F : CategoryTheory.Functor A B) (W : MorphismProperty A)
    (hF : W.IsInvertedBy F) (X : A) :
    Limits.Cone (MorphismProperty.Over.forget W ⊤ X ⋙ Over.forget X ⋙ F) where
  pt := F.obj X
  π :=
    { app := fun s ↦ by
        letI : IsIso (F.map s.hom) := hF s.hom s.prop
        exact (asIso (F.map s.hom)).inv
      naturality := fun s t u ↦ by
        let : IsIso (F.map s.hom) := hF s.hom s.prop
        let : IsIso (F.map t.hom) := hF t.hom t.prop
        dsimp
        apply (cancel_mono (F.map t.hom)).1
        simp only [Category.id_comp]
        rw [Category.assoc, ← F.map_comp, MorphismProperty.Over.w u,
          IsIso.inv_hom_id, IsIso.inv_hom_id] }

/-- A functor that inverts `W` is its own left derived functor. -/
lemma coneOfInvertedMorphisms_isLeftDerivedValueAt
    {A : Type*} {B : Type*} [Category A] [Category B]
    (F : CategoryTheory.Functor A B) (W : MorphismProperty A)
    [W.ContainsIdentities] (hF : W.IsInvertedBy F) (X : A) :
    F.IsLeftDerivedValueAt W X (coneOfInvertedMorphisms F W hF X) := by
  let s₀ : W.Over ⊤ X := MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)
  let v : ∀ s : W.Over ⊤ X, s ⟶ s₀ := fun s ↦
    MorphismProperty.Over.homMk (A := s) (B := s₀) s.hom (by
      change s.hom ≫ 𝟙 X = s.hom
      simp)
  refine ⟨s₀, F.map s₀.hom, ?_, fun s ↦ ?_⟩
  · dsimp [coneOfInvertedMorphisms]
    let : IsIso (F.map s₀.hom) := hF s₀.hom s₀.prop
    simp
  · refine ⟨s, 𝟙 s, v s, ?_⟩
    let : IsIso (F.map s.hom) := hF s.hom s.prop
    dsimp [coneOfInvertedMorphisms]
    calc
      F.map (𝟙 s.left) = 𝟙 (F.obj s.left) := by simp
      _ = F.map ((v s).left ≫ s₀.hom) ≫ inv (F.map s.hom) := by
        rw [MorphismProperty.Over.w (v s)]
        simp
      _ = F.map (v s).left ≫ F.map s₀.hom ≫ inv (F.map s.hom) := by
        simp only [Functor.map_comp, Category.assoc]

/-- A terminal object of the category of morphisms of `W` from `X` computes the right derived
functor of every functor at `X`. -/
lemma coconeOfTerminalUnder_isRightDerivedValueAt
    {A : Type*} {B : Type*} [Category A] [Category B]
    (F : CategoryTheory.Functor A B) (W : MorphismProperty A)
    [W.ContainsIdentities] (X : A) (t₀ : W.Under ⊤ X)
    (ht : Limits.IsTerminal t₀) :
    F.IsRightDerivedValueAt W X
      (Limits.coconeOfDiagramTerminal ht
        (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) := by
  refine ⟨t₀, 𝟙 _, (Category.id_comp _).trans (by simp), fun s ↦ ?_⟩
  refine ⟨t₀, ht.from s, ht.from t₀, ?_⟩
  change F.map (ht.from s).right =
    F.map (ht.from s).right ≫ 𝟙 _ ≫ F.map (ht.from t₀).right
  simp

end DCAG.Injectives
