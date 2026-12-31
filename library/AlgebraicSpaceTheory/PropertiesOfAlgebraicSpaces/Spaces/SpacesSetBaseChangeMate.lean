/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesSetBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate

/-!
# The base change isomorphism for sheaves of sets on étale sites is a mate

Let `X' = X ×_Y Y'` be a fibre product of algebraic spaces with `g : Y' ⟶ Y` étale. The base change
isomorphism for the direct images of sheaves of sets on the sites of étale algebraic spaces is the
mate of the comparison of the two composites of direct images. So this mate is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.spacesSetPushforwardCompSquare`: the comparison of the two composites of
  direct images.

## Main results

* `AlgebraicGeometry.Space.mateEquiv_spacesSetPushforwardBaseChangeIso`,
  `AlgebraicGeometry.Space.isIso_mateEquiv_symm_spacesSetPushforwardCompSquare`: the two statements
  above.

## Implementation notes

Sheaves have values in `Type u`, the universe of the structure rings.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- For a commutative square of algebraic spaces, the comparison of the two composites of direct
images of sheaves of sets. -/
def spacesSetPushforwardCompSquare (w : i ≫ f = f' ≫ g) :
    spacesSetBaseChange B S hS i ⋙ spacesSetBaseChange B S hS f ⟶
      spacesSetBaseChange B S hS f' ⋙ spacesSetBaseChange B S hS g :=
  (spacesBaseChangePushforwardCompTypeU B S hS i f).hom ≫
    eqToHom (congrArg (fun k : X' ⟶ Y ↦
      (spacesBaseChange B S hS k).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X')) w) ≫
    (spacesBaseChangePushforwardCompTypeU B S hS f' g).inv

/-- The comparison of the two composites of direct images is induced by that of the two composites
of base change on the sites. -/
theorem spacesSetPushforwardCompSquare_eq (w : i ≫ f = f' ≫ g) :
    letI := Functor.isContinuous_comp (spacesBaseChange B S hS g).functor
      (spacesBaseChange B S hS f').functor
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS Y')
      (SpacesEtale.topology B S hS X')
    letI := Functor.isContinuous_comp (spacesBaseChange B S hS f).functor
      (spacesBaseChange B S hS i).functor
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
      (SpacesEtale.topology B S hS X')
    spacesSetPushforwardCompSquare B S hS i f' f g w =
      Functor.sheafPushforwardContinuousNatTrans
        (spacesBaseChangeCompSquare B S hS i f' f g w) (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X') := by
  rw [spacesSetPushforwardCompSquare, spacesBaseChangeCompSquare,
    Functor.sheafPushforwardContinuousNatTrans_comp,
    Functor.sheafPushforwardContinuousNatTrans_comp,
    Functor.sheafPushforwardContinuousNatTrans_eqToHom, Category.assoc]
  rfl

/-- The inverse of the base change isomorphism is induced by the Beck–Chevalley isomorphism of the
sites. -/
theorem spacesSetPushforwardBaseChangeIso_inv (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom)
    [((spacesBaseChange B S hS f').functor ⋙
        spacesEtalePostcomp B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).IsContinuous
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X)]
    [(spacesEtalePostcomp B S hS g hg ⋙
        (spacesBaseChange B S hS f).functor).IsContinuous
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X)] :
    (spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).inv =
      Functor.sheafPushforwardContinuousNatTrans
        (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom (Type u)
        (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X) :=
  rfl

/-- For a fibre product with `g` étale, the mate of the inverse of the base change isomorphism is
the comparison of the two composites of direct images. -/
theorem mateEquiv_spacesSetPushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    mateEquiv (spacesEtalePostcompSheafAdjunction B S hS (Type u) i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
        (spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg)
        (TwoSquare.mk _ _ _ _
          (spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).inv) =
      TwoSquare.mk _ _ _ _ (spacesSetPushforwardCompSquare B S hS i f' f g sq.w) := by
  have key := mateEquiv_sheafPushforwardContinuousNatTrans
    (adj₁ := spacesEtalePostcompBaseChangeAdjunction B S hS g hg)
    (adj₂ := spacesEtalePostcompBaseChangeAdjunction B S hS i
      (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
    (A := Type u)
    (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y)
    (SpacesEtale.topology B S hS X') (SpacesEtale.topology B S hS X)
    (TwoSquare.mk _ _ _ _ (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom)
  rw [mateEquiv_spacesEtaleBaseChangeSquare] at key
  have := Functor.isContinuous_comp (spacesBaseChange B S hS f').functor
    (spacesEtalePostcomp B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
    (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X')
    (SpacesEtale.topology B S hS X)
  have := Functor.isContinuous_comp
    (spacesEtalePostcomp B S hS g hg) (spacesBaseChange B S hS f).functor
    (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y)
    (SpacesEtale.topology B S hS X)
  rw [spacesSetPushforwardBaseChangeIso_inv, spacesSetPushforwardCompSquare_eq]
  exact key

/-- The inverse mate of the comparison of the two composites of direct images is the inverse of the
base change isomorphism. -/
private theorem mateEquiv_symm_spacesSetPushforwardCompSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    (mateEquiv (spacesEtalePostcompSheafAdjunction B S hS (Type u) i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
        (spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg)).symm
        (TwoSquare.mk _ _ _ _ (spacesSetPushforwardCompSquare B S hS i f' f g sq.w)) =
      TwoSquare.mk _ _ _ _
        (spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).inv := by
  rw [← mateEquiv_spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg,
    Equiv.symm_apply_apply]

/-- For a fibre product with `g` étale, the inverse mate of the comparison of the two composites of
direct images is an isomorphism. -/
theorem isIso_mateEquiv_symm_spacesSetPushforwardCompSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    IsIso ((mateEquiv (spacesEtalePostcompSheafAdjunction B S hS (Type u) i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
        (spacesEtalePostcompSheafAdjunction B S hS (Type u) g hg)).symm
      (TwoSquare.mk _ _ _ _
        (spacesSetPushforwardCompSquare B S hS i f' f g sq.w))) := by
  rw [mateEquiv_symm_spacesSetPushforwardCompSquare B S hS i f' f g sq hg]
  exact inferInstanceAs
    (IsIso (spacesSetPushforwardBaseChangeIso B S hS i f' f g sq hg).inv)

end AlgebraicGeometry.Space
