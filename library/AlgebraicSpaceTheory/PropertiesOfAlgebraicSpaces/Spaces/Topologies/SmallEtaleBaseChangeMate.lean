/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SmallEtaleBaseChangeMate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ProEtaleCohomology.ProEtale.Cohomology.MateCoherence

/-!
# The mate of the Beck–Chevalley isomorphism on étale sites

Let `X' = X ×_Y Y'` be a fibre product of algebraic spaces with `Y' ⟶ Y` étale. Base change and
composition with the étale morphisms are adjoint functors on the sites of étale spaces. The mate of
the Beck–Chevalley isomorphism of the square is the comparison of the two composites of base change.

## Main results

* `CategoryTheory.mateEquiv_beckChevalleyIso`: the statement for slice categories.
* `AlgebraicGeometry.Space.mateEquiv_spacesEtaleBaseChangeSquare`: the statement for the sites of
  algebraic spaces étale over the spaces of the square.

## References

* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u₃ u₄ t w

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type w} [Category.{t} A]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- The transformation of the restriction functors of sheaves along a composite of natural
transformations is the composite in the opposite order. -/
theorem sheafPushforwardContinuousNatTrans_comp {F F' F'' : C ⥤ D}
    [F.IsContinuous J K] [F'.IsContinuous J K] [F''.IsContinuous J K]
    (τ : F ⟶ F') (τ' : F' ⟶ F'') :
    sheafPushforwardContinuousNatTrans (A := A) (τ ≫ τ') J K =
      sheafPushforwardContinuousNatTrans (A := A) τ' J K ≫
        sheafPushforwardContinuousNatTrans (A := A) τ J K := by
  ext M U
  exact M.obj.map_comp _ _

/-- The transformation of the restriction functors of sheaves along an equality of functors is the
equality of the restriction functors. -/
theorem sheafPushforwardContinuousNatTrans_eqToHom {F F' : C ⥤ D}
    [F.IsContinuous J K] [F'.IsContinuous J K] (h : F = F') :
    sheafPushforwardContinuousNatTrans (A := A) (eqToHom h) J K =
      eqToHom (by subst h; rfl) := by
  subst h
  ext M U
  exact M.obj.map_id _

end CategoryTheory.Functor

namespace CategoryTheory

variable {C : Type*} [Category C] [HasPullbacks C] {X' X Y' Y : C}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- For a commutative square, the comparison of the two composites of base change on slices. -/
def overPullbackCompSquare (w : i ≫ f = f' ≫ g) :
    Over.pullback g ⋙ Over.pullback f' ⟶ Over.pullback f ⋙ Over.pullback i :=
  (Over.pullbackComp f' g).inv ≫
    eqToHom (congrArg (fun k : X' ⟶ Y ↦ Over.pullback (f := k)) w.symm) ≫
    (Over.pullbackComp i f).hom

/-- The two canonical comparisons of `Over.pullback f' ⋙ Over.map i` with
`Over.map g ⋙ Over.pullback f` for a cartesian square agree. -/
theorem beckChevalleyIso_hom_eq (sq : IsPullback i f' f g) :
    (Over.beckChevalleyIso sq).hom = (overPullbackBaseChangeIso i f' f g sq).inv := by
  ext W
  apply pullback.hom_ext <;>
    simp [Over.beckChevalleyIso, Over.beckChevalleyObjIso, overPullbackBaseChangeIso]

/-- The conjugate of the inverse of `Over.mapComp` is `Over.pullbackComp`. -/
private theorem conjugateEquiv_mapComp_inv {U V W : C} (a : U ⟶ V) (b : V ⟶ W) :
    conjugateEquiv (Over.mapPullbackAdj (a ≫ b))
        ((Over.mapPullbackAdj a).comp (Over.mapPullbackAdj b)) (Over.mapComp a b).inv =
      (Over.pullbackComp a b).hom :=
  rfl

/-- The conjugate of `Over.mapComp` is the inverse of `Over.pullbackComp`. -/
private theorem conjugateEquiv_mapComp_hom {U V W : C} (a : U ⟶ V) (b : V ⟶ W) :
    conjugateEquiv ((Over.mapPullbackAdj a).comp (Over.mapPullbackAdj b))
        (Over.mapPullbackAdj (a ≫ b)) (Over.mapComp a b).hom = (Over.pullbackComp a b).inv :=
  rfl

/-- The conjugate of the comparison of the two composites of `Over.map` is the comparison of the two
composites of base change. -/
private theorem conjugateEquiv_overMapCommSquare (w : i ≫ f = f' ≫ g) :
    conjugateEquiv ((Over.mapPullbackAdj f').comp (Over.mapPullbackAdj g))
        ((Over.mapPullbackAdj i).comp (Over.mapPullbackAdj f))
        (overMapCommSquare i f' f g w).hom =
      overPullbackCompSquare i f' f g w := by
  have conj_eqToHom : ∀ {U V : C} {k k' : U ⟶ V} (hk : k = k'),
      conjugateEquiv (Over.mapPullbackAdj k') (Over.mapPullbackAdj k)
          (eqToHom (congrArg (fun h : U ⟶ V ↦ Over.map h) hk)) =
        eqToHom (congrArg (fun h : U ⟶ V ↦ Over.pullback (f := h)) hk.symm) := by
    rintro U V k k' rfl
    simp
  rw [show (overMapCommSquare i f' f g w).hom =
      ((Over.mapComp i f).inv ≫ eqToHom (congrArg (fun h : X' ⟶ Y ↦ Over.map h) w)) ≫
        (Over.mapComp f' g).hom from by
      simp [overMapCommSquare, Category.assoc]]
  rw [← conjugateEquiv_comp _ (Over.mapPullbackAdj (f' ≫ g)) _,
    ← conjugateEquiv_comp _ (Over.mapPullbackAdj (i ≫ f)) _, conj_eqToHom w,
    conjugateEquiv_mapComp_inv, conjugateEquiv_mapComp_hom, overPullbackCompSquare]

/-- An equation between two composites whose outer factors are identities is the equation between
the inner factors. -/
private theorem eq_of_comp_comp_eq_comp_comp {C₀ : Type*} [Category C₀] {X₀ Y₀ : C₀}
    {u u' : X₀ ⟶ X₀} {v v' : Y₀ ⟶ Y₀} {a b : X₀ ⟶ Y₀} (hu : u = 𝟙 X₀) (hu' : u' = 𝟙 X₀)
    (hv : v = 𝟙 Y₀) (hv' : v' = 𝟙 Y₀) (h : u ≫ u' ≫ a = b ≫ v ≫ v') : a = b := by
  simpa [hu, hu', hv, hv'] using h

/-- The components of the isomorphism `F ≅ G` that comes from an isomorphism `F ⋙ H ≅ G ⋙ H` for `H`
fully faithful. -/
theorem map_fullyFaithfulCancelRight_hom_app {A₀ B₀ C₀ : Type*} [Category A₀] [Category B₀]
    [Category C₀] {F G : A₀ ⥤ B₀} {H : B₀ ⥤ C₀} [H.Full] [H.Faithful] (comp_iso : F ⋙ H ≅ G ⋙ H)
    (X : A₀) :
    H.map ((Functor.fullyFaithfulCancelRight H comp_iso).hom.app X) = comp_iso.hom.app X := by
  simp [Functor.fullyFaithfulCancelRight_hom_app]

/-- For a cartesian square, the mate of the Beck–Chevalley isomorphism on slices is the comparison
of the two composites of base change. -/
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

/-- For a commutative square of algebraic spaces, the comparison of the two composites of base
change of étale spaces. -/
def spacesBaseChangeCompSquare (w : i ≫ f = f' ≫ g) :
    (spacesBaseChange B S hS g).functor ⋙ (spacesBaseChange B S hS f').functor ⟶
      (spacesBaseChange B S hS f).functor ⋙ (spacesBaseChange B S hS i).functor :=
  (spacesBaseChangeComp B S hS f' g).hom ≫
    eqToHom (congrArg (fun k : X' ⟶ Y ↦ (spacesBaseChange B S hS k).functor) w.symm) ≫
    (spacesBaseChangeComp B S hS i f).inv

/-- The inclusion of the site of étale spaces into the slice maps the comparison of the base changes
along two equal morphisms to that on slices. -/
private theorem inclusion_map_spacesBaseChange_eqToHom_app {U V : AlgebraicSpaces B S hS}
    {k k' : U ⟶ V}
    (hk : k = k') (W : SpacesEtale B S hS V) :
    (SpacesEtale.inclusion B S hS U).map
        ((eqToHom (congrArg (fun m : U ⟶ V ↦ (spacesBaseChange B S hS m).functor) hk)).app W) =
      (eqToHom (congrArg (fun m : U ⟶ V ↦ Over.pullback (f := m)) hk)).app
        ((SpacesEtale.inclusion B S hS V).obj W) := by
  subst hk
  rfl

/-- The inclusion into the slice maps the Beck–Chevalley isomorphism of the sites of étale spaces to
that of the slices. -/
theorem spacesEtaleBaseChangeSquare_hom_app_map (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (V : SpacesEtale B S hS Y') :
    (SpacesEtale.inclusion B S hS X).map
        ((spacesEtaleBaseChangeSquare B S hS i f' f g sq hg).hom.app V) =
      (Over.beckChevalleyIso sq).hom.app ((SpacesEtale.inclusion B S hS Y').obj V) :=
  CategoryTheory.map_fullyFaithfulCancelRight_hom_app _ V

/-- The inclusion into the slice maps the comparison of the two composites of base change of étale
spaces to that on slices. -/
theorem spacesBaseChangeCompSquare_app_map (w : i ≫ f = f' ≫ g) (V : SpacesEtale B S hS Y) :
    (SpacesEtale.inclusion B S hS X').map
        ((spacesBaseChangeCompSquare B S hS i f' f g w).app V) =
      (overPullbackCompSquare i f' f g w).app ((SpacesEtale.inclusion B S hS Y).obj V) := by
  simp only [spacesBaseChangeCompSquare, overPullbackCompSquare, NatTrans.comp_app,
    Functor.map_comp]
  have h₁ : (SpacesEtale.inclusion B S hS X').map ((spacesBaseChangeComp B S hS f' g).hom.app V) =
      (Over.pullbackComp f' g).inv.app ((SpacesEtale.inclusion B S hS Y).obj V) := rfl
  have h₂ : (SpacesEtale.inclusion B S hS X').map ((spacesBaseChangeComp B S hS i f).inv.app V) =
      (Over.pullbackComp i f).hom.app ((SpacesEtale.inclusion B S hS Y).obj V) := rfl
  exact congr (congrArg CategoryStruct.comp h₁) (congr (congrArg CategoryStruct.comp
    (inclusion_map_spacesBaseChange_eqToHom_app B S hS w.symm V)) h₂)

/-- For a cartesian square of algebraic spaces with `g` étale, the mate of the Beck–Chevalley
isomorphism of the sites of étale spaces is the comparison of the two composites of base change. -/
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
    (fun W ↦ comp_comp_eq_comp_comp_of_eq_id
      (spacesEtaleBaseChangeSquare_hom_app_map B S hS i f' f g sq hg W)
      ((Over.map i).map_id _) rfl ((Over.pullback f).map_id _) rfl)
  refine NatTrans.ext (funext fun V ↦ ?_)
  have hV := eq_of_comp_comp_eq_comp_comp ((Over.pullback f').map_id _) rfl
    ((Over.pullback i).map_id _) rfl (key V)
  have hbig := congrArg
    (fun t : TwoSquare (Over.pullback g) (Over.pullback f) (Over.pullback f') (Over.pullback i) ↦
      t.app ((SpacesEtale.inclusion B S hS Y).obj V))
    (mateEquiv_beckChevalleyIso i f' f g sq)
  exact (ObjectProperty.fullyFaithfulι (IsEtaleOver B S hS X')).map_injective
    (hV.trans (hbig.trans (spacesBaseChangeCompSquare_app_map B S hS i f' f g sq.w V).symm))

end AlgebraicGeometry.Space
