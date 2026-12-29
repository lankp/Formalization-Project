/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/CompositionChase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The formal half of the independence of the comparison of Tag 0ATX

The second half of the proof of [Stacks, Tag 0ATX] compares the isomorphism
`(g ∘ f)^! → f^! ∘ g^!` built from two choices of compactifications joined by a morphism of
choices. Reading every twisted inverse image, every derived pullback, every base change map and
every comparison isomorphism as a variable, what is left is the diagram chase of the source,
which is `DCAG.Duality.compositionChase` below. Its hypotheses are, in the source's notation:

* `h₁` — `γ_E = γ_A ∘ γ_F`, [Stacks, Tag 0ATR] for the row `A`, `F`;
* `h₂` — `γ_B ∘ γ_F` is the base change map of the stack of `F` over `B`, [Stacks, Tag 0ATQ];
* `h₃` — `γ_D ∘ γ_C` is the base change map of the stack of `C` over `D`, [Stacks, Tag 0ATQ];
* `h₄` — those two stacks are one square, so their base change maps agree;
* `h₅`, `h₆` — the comparisons of [Stacks, Tag 0ATX] for the twisted inverse image `f^×` are
  coherent ([Stacks, Tag 0ATY] for `f^×`).

The two squares `A` and `B` "only intersect in one point", which is the naturality of the
transformations involved; it is used freely below.

## References

* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATQ](https://stacks.math.columbia.edu/tag/0ATQ)
* [Stacks Project, Tag 0ATR](https://stacks.math.columbia.edu/tag/0ATR)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Duality

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉

section ChainIso

/-- The composite shape of `DCAG.Duality.CompositionData.compMap`, with variable data: a
comparison `α` of the first functor, then a comparison `β` of the last, then a transformation `γ`
in the middle. -/
noncomputable def chainMap {C₀ C₁ C₂ C₃ C₄ C₅ : Type*} [Category C₀] [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] [Category C₅] {K₀ : C₀ ⥤ C₂} {B : C₀ ⥤ C₁} {P : C₁ ⥤ C₂}
    {R : C₂ ⥤ C₅} {F : C₂ ⥤ C₃} {V : C₃ ⥤ C₅} {I : C₁ ⥤ C₄} {Q : C₄ ⥤ C₃}
    (α : K₀ ⟶ B ⋙ P) (β : R ⟶ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q) : K₀ ⋙ R ⟶ B ⋙ I ⋙ Q ⋙ V :=
  Functor.whiskerRight α R ≫ (Functor.associator B P R).hom ≫
    Functor.whiskerLeft B (Functor.whiskerLeft P β ≫ (Functor.associator P F V).inv ≫
      Functor.whiskerRight γ V ≫ (Functor.associator I Q V).hom)

/-- The components of `DCAG.Duality.chainMap`. -/
theorem chainMap_app {C₀ C₁ C₂ C₃ C₄ C₅ : Type*} [Category C₀] [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] [Category C₅] {K₀ : C₀ ⥤ C₂} {B : C₀ ⥤ C₁} {P : C₁ ⥤ C₂}
    {R : C₂ ⥤ C₅} {F : C₂ ⥤ C₃} {V : C₃ ⥤ C₅} {I : C₁ ⥤ C₄} {Q : C₄ ⥤ C₃}
    (α : K₀ ⟶ B ⋙ P) (β : R ⟶ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q) (K : C₀) :
    (chainMap α β γ).app K =
      R.map (α.app K) ≫ β.app (P.obj (B.obj K)) ≫ V.map (γ.app (B.obj K)) := by
  simp [chainMap]

/-- The composite shape `DCAG.Duality.chainMap`, read along `W`, is invertible as soon as its
middle transformation is, read along `W ⋙ B`. -/
theorem isIso_whiskerLeft_chainMap {Cw C₀ C₁ C₂ C₃ C₄ C₅ : Type*} [Category Cw] [Category C₀]
    [Category C₁] [Category C₂] [Category C₃] [Category C₄] [Category C₅] (W : Cw ⥤ C₀)
    {K₀ : C₀ ⥤ C₂} {B : C₀ ⥤ C₁} {P : C₁ ⥤ C₂} {R : C₂ ⥤ C₅} {F : C₂ ⥤ C₃} {V : C₃ ⥤ C₅}
    {I : C₁ ⥤ C₄} {Q : C₄ ⥤ C₃} (α : K₀ ≅ B ⋙ P) (β : R ≅ F ⋙ V) (γ : P ⋙ F ⟶ I ⋙ Q)
    [IsIso (Functor.whiskerLeft (W ⋙ B) γ)] :
    IsIso (Functor.whiskerLeft W (chainMap α.hom β.hom γ)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  have hγ : IsIso (γ.app (B.obj (W.obj K))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerLeft (W ⋙ B) γ) K
  simp only [Functor.whiskerLeft_app, chainMap_app]
  infer_instance

end ChainIso

end DCAG.Duality
