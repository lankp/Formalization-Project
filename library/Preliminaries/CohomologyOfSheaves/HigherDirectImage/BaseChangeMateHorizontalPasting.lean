/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/BaseChangeMateHorizontalPasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMatePasting
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates

/-!
# Horizontal pasting of the base change mate

Two commutative squares sharing a vertical edge paste to a commutative rectangle:

```
        g''        g'
  X'' ———→ X' ———→ X
   | f''     | f'    | f
   v         v       v
  Y'' ———→ Y' ———→ Y
         h         g
```

The underived base change map of the rectangle is the composite of the base change maps of the two
squares.

## Main results

* `DCAG.Cohomology.BaseChange.mate_horizontal`: the pasting law.
* `DCAG.Cohomology.BaseChange.mate_horizontal_of_eq`: the pasting law for given morphisms equal to
  the three mates.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.BaseChange

section Horizontal

variable {A B C D C₂ D₂ : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* C₂] [Category* D₂]
    {Lf : B ⥤ A} {F : A ⥤ B} (adjf : Lf ⊣ F)
    {Lf' : D ⥤ C} {F' : C ⥤ D} (adjf' : Lf' ⊣ F')
    {Lf'' : D₂ ⥤ C₂} {F'' : C₂ ⥤ D₂} (adjf'' : Lf'' ⊣ F'')
    {G : B ⥤ D} {P : D ⥤ B} (adjg : G ⊣ P)
    {G' : A ⥤ C} {P' : C ⥤ A} (adjg' : G' ⊣ P')
    {H : D ⥤ D₂} {Q : D₂ ⥤ D} (adjh : H ⊣ Q)
    {H' : C ⥤ C₂} {Q' : C₂ ⥤ C} (adjh' : H' ⊣ Q')
    {G₀ : B ⥤ D₂} {P₀ : D₂ ⥤ B} (adjg₀ : G₀ ⊣ P₀)
    {G'₀ : A ⥤ C₂} {P'₀ : C₂ ⥤ A} (adjg'₀ : G'₀ ⊣ P'₀)
    (e : P' ⋙ F ≅ F' ⋙ P) (e₂ : Q' ⋙ F' ≅ F'' ⋙ Q) (e₀ : P'₀ ⋙ F ≅ F'' ⋙ P₀)
    (eH : G ⋙ H ≅ G₀) (eG : G' ⋙ H' ≅ G'₀)
    (α : TwoSquare G Lf Lf' G') (α₂ : TwoSquare H Lf' Lf'' H')
    (α₀ : TwoSquare G₀ Lf Lf'' G'₀)

/-- **Horizontal pasting of the base change mate**, the underived form of [Stacks, Tag 0E47]. The
three squares are given by the comparisons `α`, `α₂`, `α₀` of their composite inverse images,
conjugate to the comparisons of the composite direct images, and `hs` says that `α₀` is the paste of
`α` and `α₂`. Then the base change map of the rectangle is the composite of those of the two
squares. -/
@[stacks 0E47 "for adjoint functors"]
theorem mate_horizontal
    (hα : conjugateEquiv (adjf.comp adjg') (adjg.comp adjf') α = e.hom)
    (hα₂ : conjugateEquiv (adjf'.comp adjh') (adjh.comp adjf'') α₂ = e₂.hom)
    (hα₀ : conjugateEquiv (adjf.comp adjg'₀) (adjg₀.comp adjf'') α₀ = e₀.hom)
    (hs : ∀ M : B, Lf''.map (eH.inv.app M) ≫ α₂.app (G.obj M) ≫
      H'.map (α.app M) ≫ eG.hom.app (Lf.obj M) = α₀.app M)
    (K : A) :
    eH.inv.app (F.obj K) ≫ H.map ((mate adjg adjg' F F' e).app K) ≫
        (mate adjh adjh' F' F'' e₂).app (G'.obj K) ≫ F''.map (eG.hom.app K) =
      (mate adjg₀ adjg'₀ F F'' e₀).app K :=
  DCAG.Cohomology.DerivedBaseChangePasting.baseChangeMate_horizontal adjf adjf' adjf''
    eG eH (fun M ↦ α.app M) α₂ (𝟙 _) (𝟙 _) (fun M ↦ α₀.app M)
    (fun M ↦ by simpa using hs M) K _ _ _
    (homEquiv_symm_mate_app adjg adjg' e adjf adjf' α hα K)
    (by
      simpa using homEquiv_symm_mate_app adjh adjh' e₂ adjf' adjf'' α₂ hα₂ (G'.obj K))
    (homEquiv_symm_mate_app adjg₀ adjg'₀ e₀ adjf adjf'' α₀ hα₀ K)

/-- `mate_horizontal` for morphisms `τ₀`, `τ`, `τ₂` equal to the three base change maps. It states
the law for concrete functors without writing out the mates. -/
theorem mate_horizontal_of_eq
    (τ₀ : F ⋙ G₀ ⟶ G'₀ ⋙ F'') (τ : F ⋙ G ⟶ G' ⋙ F') (τ₂ : F' ⋙ H ⟶ H' ⋙ F'')
    (hτ₀ : τ₀ = mate adjg₀ adjg'₀ F F'' e₀)
    (hτ : τ = mate adjg adjg' F F' e)
    (hτ₂ : τ₂ = mate adjh adjh' F' F'' e₂)
    (hα : conjugateEquiv (adjf.comp adjg') (adjg.comp adjf') α = e.hom)
    (hα₂ : conjugateEquiv (adjf'.comp adjh') (adjh.comp adjf'') α₂ = e₂.hom)
    (hα₀ : conjugateEquiv (adjf.comp adjg'₀) (adjg₀.comp adjf'') α₀ = e₀.hom)
    (hs : ∀ M : B, Lf''.map (eH.inv.app M) ≫ α₂.app (G.obj M) ≫
      H'.map (α.app M) ≫ eG.hom.app (Lf.obj M) = α₀.app M)
    (K : A) :
    τ₀.app K =
      eH.inv.app (F.obj K) ≫ H.map (τ.app K) ≫ τ₂.app (G'.obj K) ≫ F''.map (eG.hom.app K) := by
  subst hτ₀ hτ hτ₂
  exact (mate_horizontal adjf adjf' adjf'' adjg adjg' adjh adjh' adjg₀ adjg'₀ e e₂ e₀ eH eG
    α α₂ α₀ hα hα₂ hα₀ hs K).symm

end Horizontal

end DCAG.Cohomology.BaseChange

end
