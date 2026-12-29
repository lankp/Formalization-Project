/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/GabrielPopescu.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.KInjective.FunctorialResolution
import Preliminaries.Tags.StacksAttribute

/-!
# The Gabriel--Popescu embedding on unbounded derived categories

Let `C` be a Grothendieck abelian category and `G` a separator of `C`. The Gabriel--Popescu
theorem presents `C` as a localization of the category of right modules over `End G`: the
functor `Hom(G, -) : C ⥤ Mod (End G)ᵐᵖ` is fully faithful and has an exact left adjoint
`- ⊗ G`. This file upgrades that presentation to the unbounded derived categories.

The embedding `Hom(G, -)`, viewed as a functor from the homotopy category of cochain
complexes to `D(Mod (End G)ᵐᵖ)`, has a *pointwise* right derived functor
`R : D(C) ⥤ D(Mod (End G)ᵐᵖ)`: every complex in `C` admits a quasi-isomorphism into a
K-injective complex, and such a complex computes the derived functor. The left adjoint is
exact, so it induces a functor `D(Mod (End G)ᵐᵖ) ⥤ D(C)` with no derivation needed, and this
induced functor is automatically a left derived functor: its value at a complex is computed by
the constant pro-object, because the functor already inverts quasi-isomorphisms. Feeding these
two pointwise computations into the derived-adjunction criterion produces an adjunction
`derivedTensorObj G hG ⊣ R` on derived categories.

Finally the counit of that adjunction is an isomorphism. It is an isomorphism at a K-injective
complex `I`, because there the derived unit `β.app I` is invertible and the counit of the
underlying adjunction of complexes is invertible degreewise; and every object of `D(C)` is
isomorphic to one of that form, since a complex is quasi-isomorphic to its K-injective
resolution. An adjunction with invertible counit has fully faithful right adjoint, so `R` is a
fully faithful embedding of `D(C)` into `D(Mod (End G)ᵐᵖ)`, which is the derived form of
Gabriel--Popescu.

## Implementation notes

The left-hand functor is pinned to the one induced by `- ⊗ G` rather than left over as an
arbitrary left derived functor, so that the identification of `(- ⊗ G) ∘ R` with the identity
can be recorded as invertibility of the counit of a *named* adjunction; this keeps both the
naturality of that identification and its compatibility with the adjunction, which an equality
of functors would lose.

## References

* [Stacks Project, Tag 0F5V](https://stacks.math.columbia.edu/tag/0F5V)
* Serpé, *Resolution of unbounded complexes in Grothendieck categories*, Corollary 4.1
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace DCAG.Injectives

variable {C : Type u} [Category.{v} C] [Abelian C]
  [IsGrothendieckAbelian.{v} C]

/-- A quasi-isomorphism into a K-injective complex is a terminal object of the category of
quasi-isomorphisms out of its source: any other quasi-isomorphism out of that source maps to
it, uniquely up to the relation used in the localization. -/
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

/-- For a functor inverting a morphism property `W`, the cone over the category of
`W`-morphisms into `X` whose vertex is `F X` and whose projections are the inverses of the
images of those morphisms. -/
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

/-- A functor inverting `W` is its own left derived functor: the cone of
`coneOfInvertedMorphisms` computes the left derived value at every object, the identity
morphism providing the required initial index. -/
lemma coneOfInvertedMorphisms_isLeftDerivedValueAt
    {A : Type*} {B : Type*} [Category A] [Category B]
    (F : CategoryTheory.Functor A B) (W : MorphismProperty A)
    [W.ContainsIdentities] (hF : W.IsInvertedBy F) (X : A) :
    F.IsLeftDerivedValueAt W X (coneOfInvertedMorphisms F W hF X) := by
  let s₀ : W.Over ⊤ X := MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)
  let v : ∀ s : W.Over ⊤ X, s ⟶ s₀ := fun s =>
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

/-- If the category of `W`-morphisms out of `X` has a terminal object, then the cocone it
determines computes the right derived value of any functor at `X`. -/
lemma coconeOfTerminalUnder_isRightDerivedValueAt
    {A : Type*} {B : Type*} [Category A] [Category B]
    (F : CategoryTheory.Functor A B) (W : MorphismProperty A)
    [W.ContainsIdentities] (X : A) (t₀ : W.Under ⊤ X)
    (ht : Limits.IsTerminal t₀) :
    F.IsRightDerivedValueAt W X
      (Limits.coconeOfDiagramTerminal ht
        (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) := by
  refine ⟨t₀, 𝟙 _, (Category.id_comp _).trans (by simp), fun s => ?_⟩
  refine ⟨t₀, ht.from s, ht.from t₀, ?_⟩
  change F.map (ht.from s).right =
    F.map (ht.from s).right ≫ 𝟙 _ ≫ F.map (ht.from t₀).right
  simp

end DCAG.Injectives
