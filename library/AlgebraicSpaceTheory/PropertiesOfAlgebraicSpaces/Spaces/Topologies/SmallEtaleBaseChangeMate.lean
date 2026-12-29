/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SmallEtaleBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ProEtaleCohomology.ProEtale.Cohomology.MateCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange

/-!
# The étale base-change 2-cell is an isomorphism

Let

```
X' --i--> X
|f'       |f
Y' --g--> Y
```

be a cartesian square of algebraic spaces over a scheme `S` contained in a big fppf site `B`,
with `g` étale.  The adjunctions of the morphisms of small étale topoi of `i` and of `g` turn
the direct-image comparison `i_* f_* ≅ f'_* g_*` of the square into a 2-cell

`f_{small,*} ∘ g_{small}^{-1} ⟶ i_{small}^{-1} ∘ f'_{small,*}`,

its *mate*, which is `AlgebraicGeometry.Space.properBaseChangeMap`. This file proves that the
mate is an isomorphism.

## Main results

* `CategoryTheory.mateEquiv_beckChevalleyIso`,
  `AlgebraicGeometry.Space.mateEquiv_spacesEtaleBaseChangeSquare` and
  `AlgebraicGeometry.Space.mateEquiv_spacesPushforwardBaseChangeIso`: the same identification on
  slice categories, on the spaces-étale sites, and on the spaces-étale topoi.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.CategoryTheory

universe v₁ v₂ u₁ u₂ u₃ u₄ t w

/-! ### Pushforward of sheaves along a natural transformation of sites -/

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type w} [Category.{t} A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Restriction of sheaves along a composite of natural transformations of continuous functors
of sites is the composite of the restrictions, in the opposite order. -/
theorem sheafPushforwardContinuousNatTrans_comp {F F' F'' : C ⥤ D}
    [F.IsContinuous J K] [F'.IsContinuous J K] [F''.IsContinuous J K]
    (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    sheafPushforwardContinuousNatTrans (A := A) (τ ≫ τ') J K =
      sheafPushforwardContinuousNatTrans (A := A) τ' J K ≫
        sheafPushforwardContinuousNatTrans (A := A) τ J K := by
  ext M U
  exact M.obj.map_comp _ _

/-- Restriction of sheaves along an equality of continuous functors of sites is the
corresponding equality of restriction functors. -/
theorem sheafPushforwardContinuousNatTrans_eqToHom {F F' : C ⥤ D}
    [F.IsContinuous J K] [F'.IsContinuous J K] (h : F = F') :
    sheafPushforwardContinuousNatTrans (A := A) (eqToHom h) J K =
      eqToHom (by subst h; rfl) := by
  subst h
  ext M U
  exact M.obj.map_id _

end CategoryTheory.Functor

/-! ### Beck–Chevalley on slice categories -/

namespace CategoryTheory

variable {C : Type*} [Category C] [HasPullbacks C] {X' X Y' Y : C}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- For a commuting square, the comparison of the two composites of base change on slices,
assembled from `CategoryTheory.Over.pullbackComp` on the two diagonals. -/
def overPullbackCompSquare (w : i ≫ f = f' ≫ g) :
    Over.pullback g ⋙ Over.pullback f' ⟶ Over.pullback f ⋙ Over.pullback i :=
  (Over.pullbackComp f' g).inv ≫
    eqToHom (congrArg (fun k : X' ⟶ Y => Over.pullback (f := k)) w.symm) ≫
    (Over.pullbackComp i f).hom

/-- The two canonical comparisons of `Over.pullback f' ⋙ Over.map i` with
`Over.map g ⋙ Over.pullback f` attached to a cartesian square agree: both are determined by the
two projections of the fibre product. -/
theorem beckChevalleyIso_hom_eq (sq : IsPullback i f' f g) :
    (Over.beckChevalleyIso sq).hom = (overPullbackBaseChangeIso i f' f g sq).inv := by
  ext W
  apply pullback.hom_ext <;>
    simp [Over.beckChevalleyIso, Over.beckChevalleyObjIso, overPullbackBaseChangeIso]

/-- The conjugate of the comparison of the two composites of postcomposition on slices is the
comparison of the two composites of base change. -/
theorem conjugateEquiv_overMapCommSquare (w : i ≫ f = f' ≫ g) :
    conjugateEquiv ((Over.mapPullbackAdj f').comp (Over.mapPullbackAdj g))
        ((Over.mapPullbackAdj i).comp (Over.mapPullbackAdj f))
        (overMapCommSquare i f' f g w).hom =
      overPullbackCompSquare i f' f g w := by
  have conj_eqToHom : ∀ {U V : C} {k k' : U ⟶ V} (hk : k = k'),
      conjugateEquiv (Over.mapPullbackAdj k') (Over.mapPullbackAdj k)
          (eqToHom (congrArg (fun h : U ⟶ V => Over.map h) hk)) =
        eqToHom (congrArg (fun h : U ⟶ V => Over.pullback (f := h)) hk.symm) := by
    rintro U V k k' rfl
    simp
  rw [show (overMapCommSquare i f' f g w).hom =
      ((Over.mapComp i f).inv ≫ eqToHom (congrArg (fun h : X' ⟶ Y => Over.map h) w)) ≫
        (Over.mapComp f' g).hom from by
      simp [overMapCommSquare, Category.assoc]]
  rw [← conjugateEquiv_comp _ (Over.mapPullbackAdj (f' ≫ g)) _,
    ← conjugateEquiv_comp _ (Over.mapPullbackAdj (i ≫ f)) _, conj_eqToHom w]
  rfl

/-- An equation between two composites whose outer factors are identities is the equation
between the inner factors. The four outer factors are given with hypotheses `hu`, `hu'`, `hv`,
`hv'` saying that they are identities. -/
theorem eq_of_comp_comp_eq_comp_comp {C₀ : Type*} [Category C₀] {X₀ Y₀ : C₀}
    {u u' : X₀ ⟶ X₀} {v v' : Y₀ ⟶ Y₀} {a b : X₀ ⟶ Y₀} (hu : u = 𝟙 X₀) (hu' : u' = 𝟙 X₀)
    (hv : v = 𝟙 Y₀) (hv' : v' = 𝟙 Y₀) (h : u ≫ u' ≫ a = b ≫ v ≫ v') : a = b := by
  simpa [hu, hu', hv, hv'] using h

/-- Cancelling a fully faithful functor off a natural isomorphism, read on components. -/
theorem map_fullyFaithfulCancelRight_hom_app {A₀ B₀ C₀ : Type*} [Category A₀] [Category B₀]
    [Category C₀] {F G : A₀ ⥤ B₀} {H : B₀ ⥤ C₀} [H.Full] [H.Faithful] (comp_iso : F ⋙ H ≅ G ⋙ H)
    (X : A₀) :
    H.map ((Functor.fullyFaithfulCancelRight H comp_iso).hom.app X) = comp_iso.hom.app X := by
  simp [Functor.fullyFaithfulCancelRight_hom_app]

/-- Beck–Chevalley on slices, as a mate: for a cartesian square, the mate of the
Beck–Chevalley isomorphism with respect to the adjunctions along the two horizontal arrows is
the comparison of the two composites of base change. -/
theorem mateEquiv_beckChevalleyIso (sq : IsPullback i f' f g) :
    mateEquiv (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)
        (TwoSquare.mk _ _ _ _ (Over.beckChevalleyIso sq).hom) =
      TwoSquare.mk _ _ _ _ (overPullbackCompSquare i f' f g sq.w) := by
  have key := iterated_mateEquiv_conjugateEquiv (Over.mapPullbackAdj f')
    (Over.mapPullbackAdj f) (Over.mapPullbackAdj i) (Over.mapPullbackAdj g)
    (TwoSquare.mk _ _ _ _ (overMapCommSquare i f' f g sq.w).hom)
  rwa [mateEquiv_overMapCommSquare i f' f g sq, ← beckChevalleyIso_hom_eq i f' f g sq,
    conjugateEquiv_overMapCommSquare] at key

end CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-! ### Beck–Chevalley on the spaces-étale sites -/

/-- For a commuting square of algebraic spaces, the comparison of the two composites of
spaces-étale base change, assembled from the composition isomorphism of base change on the two
diagonals. -/
def spacesBaseChangeCompSquare (w : i ≫ f = f' ≫ g) :
    (spacesBaseChange B S hS g).functor ⋙ (spacesBaseChange B S hS f').functor ⟶
      (spacesBaseChange B S hS f).functor ⋙ (spacesBaseChange B S hS i).functor :=
  (spacesBaseChange_comp B S hS f' g).hom ≫
    eqToHom (congrArg (fun k : X' ⟶ Y => (spacesBaseChange B S hS k).functor) w.symm) ≫
    (spacesBaseChange_comp B S hS i f).inv

/-- The inclusion of a spaces-étale site into the slice carries the comparison of the
base-change functors along two equal morphisms to the comparison of the two slice base-change
functors. -/
theorem inclusion_map_spacesBaseChange_eqToHom_app {U V : AlgebraicSpaces B S hS} {k k' : U ⟶ V}
    (hk : k = k') (W : SpacesEtale B S hS V) :
    (SpacesEtale.inclusion B S hS U).map
        ((eqToHom (congrArg (fun m : U ⟶ V => (spacesBaseChange B S hS m).functor) hk)).app W) =
      (eqToHom (congrArg (fun m : U ⟶ V => Over.pullback (f := m)) hk)).app
        ((SpacesEtale.inclusion B S hS V).obj W) := by
  subst hk
  rfl

/-- `AlgebraicGeometry.Space.spacesEtaleBaseChangeSquare` is the Beck–Chevalley isomorphism of
slices with the fully faithful inclusion of the spaces-étale site cancelled off, so the two have
the same components. -/
theorem spacesEtaleBaseChangeSquare_hom_app_map (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (V : SpacesEtale B S hS Y') :
    (SpacesEtale.inclusion B S hS X).map
        ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app V) =
      (Over.beckChevalleyIso sq).hom.app ((SpacesEtale.inclusion B S hS Y').obj V) :=
  CategoryTheory.map_fullyFaithfulCancelRight_hom_app _ V

/-- The spaces-étale and the slice comparisons of the two composites of base change have the
same components: each factor of the former is the restriction to the étale objects of the
corresponding factor of the latter. -/
theorem spacesBaseChangeCompSquare_app_map (w : i ≫ f = f' ≫ g) (V : SpacesEtale B S hS Y) :
    (SpacesEtale.inclusion B S hS X').map
        ((spacesBaseChangeCompSquare B S hS i f' f g w).app V) =
      (overPullbackCompSquare i f' f g w).app ((SpacesEtale.inclusion B S hS Y).obj V) := by
  simp only [spacesBaseChangeCompSquare, overPullbackCompSquare, NatTrans.comp_app,
    Functor.map_comp]
  rw [inclusion_map_spacesBaseChange_eqToHom_app B S hS w.symm]
  rfl

/-- Beck–Chevalley on the spaces-étale sites, as a mate: for a cartesian square with étale
bottom arrow, the mate of the spaces-étale Beck–Chevalley isomorphism with respect to the two
adjunctions between postcomposition and base change is the comparison of the two composites of
base change. -/
theorem mateEquiv_spacesEtaleBaseChangeSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    mateEquiv (spacesEtalePostcompBaseChangeAdjunction B S hS g hg)
        (spacesEtalePostcompBaseChangeAdjunction B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg))
        (TwoSquare.mk _ _ _ _ (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom) =
      TwoSquare.mk _ _ _ _ (spacesBaseChangeCompSquare B S hS i f' f g sq.w) := by
  have hi := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  have key := mateEquiv_restrictFullyFaithful_app
    (iC := SpacesEtale.inclusion B S hS Y') (iD := SpacesEtale.inclusion B S hS Y)
    (iE := SpacesEtale.inclusion B S hS X') (iF := SpacesEtale.inclusion B S hS X)
    (L₁ := spacesEtalePostcomp B S hS g hg) (R₁ := (spacesBaseChange B S hS g).functor)
    (L₂ := spacesEtalePostcomp B S hS i hi) (R₂ := (spacesBaseChange B S hS i).functor)
    (G := (spacesBaseChange B S hS f').functor) (H := (spacesBaseChange B S hS f).functor)
    (G' := Over.pullback f') (H' := Over.pullback f)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (Over.mapPullbackAdj g) (Over.mapPullbackAdj i)
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm
    (TwoSquare.mk _ _ _ _ (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom)
    (TwoSquare.mk _ _ _ _ (Over.beckChevalleyIso sq).hom)
    (fun W => comp_comp_eq_comp_comp_of_eq_id
      (spacesEtaleBaseChangeSquare_hom_app_map B S hS i f' f g sq hg W)
      ((Over.map i).map_id _) rfl ((Over.pullback f).map_id _) rfl)
  refine NatTrans.ext (funext fun V => ?_)
  have hV := eq_of_comp_comp_eq_comp_comp ((Over.pullback f').map_id _) rfl
    ((Over.pullback i).map_id _) rfl (key V)
  have hbig := congrArg
    (fun t : TwoSquare (Over.pullback g) (Over.pullback f) (Over.pullback f') (Over.pullback i) =>
      t.app ((SpacesEtale.inclusion B S hS Y).obj V))
    (mateEquiv_beckChevalleyIso i f' f g sq)
  exact (ObjectProperty.fullyFaithfulι (IsEtaleOver B S hS X')).map_injective
    (hV.trans (hbig.trans (spacesBaseChangeCompSquare_app_map B S hS i f' f g sq.w V).symm))

end AlgebraicGeometry.Space

end
