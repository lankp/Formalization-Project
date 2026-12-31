/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageStalkRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback

/-!
# The stalks of the inverse image of a sheaf of rings

Let $f : X → Y$ be a morphism of algebraic spaces over $S$, $x$ a geometric point of $X$ and $y$ its
image in $Y$. For a sheaf $G$ of commutative rings on the small étale site of $Y$ the stalk of
$f^{-1}G$ at $x$ is the stalk of $G$ at $y$.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposHomPushforwardRing`: the direct image of sheaves of
  rings on the small étale sites is the one on the sites of algebraic spaces.
* `AlgebraicGeometry.Space.smallEtaleSkyscraperRingIso`: the direct image of the skyscraper sheaf at
  $x$ is the skyscraper sheaf at $y$.
* `AlgebraicGeometry.Space.smallEtaleInverseImageFiberRingIso`: the isomorphism $(f^{-1}G)_x ≅ G_y$.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedToposHomPushforwardRing_forget`: on sheaves of sets the
  comparison of direct images is the one for sheaves of sets.
* `AlgebraicGeometry.Space.spacesBaseChangeSkyscraperRingIso_hom_app_π`: the factors of the
  isomorphism of skyscraper sheaves.

## References

* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w v v' uC uD uA vA u

/-! ### The direct image of a skyscraper sheaf -/

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type uC} [Category.{v} C] {D : Type uD} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A : Type uA} [Category.{vA} A] [HasProducts.{w} A]
    (Φ : Point.{w} K) (Ψ : Point.{w} J) (u : C ⥤ D) [u.IsContinuous J K]
    (e : u ⋙ Φ.fiber ≅ Ψ.fiber)

/-- Let `u` be a morphism of sites and `e` an isomorphism of the fibre functors of a point `Φ` along
`u` and of a point `Ψ`. The isomorphism of the skyscraper sheaves given by uniqueness of right
adjoints has at a lift `y` the factor at the image of `y` under `e`. -/
theorem rightAdjointUniq_comap_skyscraper_hom_app_π [HasColimitsOfSize.{w, w} A]
    (Φ : Point.{w} K) (Ψ : Point.{w} J) (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]
    (hcover : CoverPreserving J K u) (e : u ⋙ Φ.fiber ≅ Ψ.fiber)
    [InitiallySmall.{w} (u ⋙ Φ.fiber).Elements] (M : A) (V : C) (y : Ψ.fiber.obj V) :
    ((Adjunction.rightAdjointUniq
          ((Φ.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
            (sheafFiberIsoOfFiberIso (Φ.comap u hcover) Ψ e))
          Ψ.skyscraperSheafAdjunction).hom.app M).hom.app (Opposite.op V) ≫
        Pi.π (fun _ : Ψ.fiber.obj V ↦ M) y =
      Pi.π (fun _ : Φ.fiber.obj (u.obj V) ↦ M) (e.inv.app V y) := by
  set adjc := (Φ.comap u hcover).skyscraperSheafAdjunction (A := A) with hadjc
  set eB := sheafFiberIsoOfFiberIso (Φ.comap u hcover) Ψ e (A := A) with heB
  set adj1 := adjc.ofNatIsoLeft eB with hadj1
  set S := (Φ.comap u hcover).skyscraperSheafFunctor.obj M with hS
  have h1 : (Adjunction.rightAdjointUniq adj1 Ψ.skyscraperSheafAdjunction).hom.app M =
      Ψ.skyscraperSheafAdjunction.homEquiv _ M (adj1.counit.app M) := by
    rw [← Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj1
      Ψ.skyscraperSheafAdjunction M, Equiv.apply_symm_apply]
  have key : ((Ψ.skyscraperSheafAdjunction.homEquiv S M) (adj1.counit.app M)).hom =
      Ψ.skyscraperPresheafHomEquiv (adj1.counit.app M) :=
    Ψ.skyscraperSheafAdjunction_homEquiv_apply_hom _
  rw [h1, key]
  have hc : adj1.counit.app M = eB.inv.app S ≫ adjc.counit.app M := rfl
  have h3 : Ψ.toPresheafFiber V y S.obj ≫ eB.inv.app S =
      (Φ.comap u hcover).toPresheafFiber V (e.inv.app V y) S.obj :=
    toPresheafFiber_presheafFiberIsoOfFiberIso_inv (Φ.comap u hcover) Ψ e S.obj V y
  have h4 : adjc.counit.app M = (Φ.comap u hcover).skyscraperPresheafHomEquiv.symm
      (𝟙 ((Φ.comap u hcover).skyscraperPresheaf M)) := rfl
  refine Eq.trans (Ψ.skyscraperPresheafHomEquiv_app_π (P := S.obj) (M := M)
    (adj1.counit.app M) V y) ?_
  refine Eq.trans (congrArg (fun t ↦ Ψ.toPresheafFiber V y S.obj ≫ t) hc) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (fun t ↦ t ≫ adjc.counit.app M) h3) ?_
  refine Eq.trans (congrArg
    (fun t ↦ (Φ.comap u hcover).toPresheafFiber V (e.inv.app V y) S.obj ≫ t) h4) ?_
  refine Eq.trans ((Φ.comap u hcover).toPresheafFiber_skyscraperPresheafHomEquiv_symm
    (𝟙 ((Φ.comap u hcover).skyscraperPresheaf M)) V (e.inv.app V y)) ?_
  exact Category.id_comp _

/-- Let `u` be a morphism of sites and `e` an isomorphism of the fibre functors of a point `Φ` along
`u` and of a point `Ψ`. The isomorphism from the direct image of the skyscraper sheaf at `Φ` to the
skyscraper sheaf at `Ψ` has at a lift `y` the factor at the image of `y` under `e`. -/
theorem comapSkyscraperPushforward_hom_app_π [HasColimitsOfSize.{w, w} A]
    (Φ : Point.{w} K) (Ψ : Point.{w} J) (u : C ⥤ D) [u.IsContinuous J K] [RepresentablyFlat u]
    (hcover : CoverPreserving J K u) (e : u ⋙ Φ.fiber ≅ Ψ.fiber)
    [InitiallySmall.{w} (u ⋙ Φ.fiber).Elements] (M : A) (V : C) (y : Ψ.fiber.obj V) :
    ((Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous u hcover A ≪≫
          Adjunction.rightAdjointUniq
            ((Φ.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
              (sheafFiberIsoOfFiberIso (Φ.comap u hcover) Ψ e))
            Ψ.skyscraperSheafAdjunction).hom.app M).hom.app (Opposite.op V) ≫
        Pi.π (fun _ : Ψ.fiber.obj V ↦ M) y =
      Pi.π (fun _ : Φ.fiber.obj (u.obj V) ↦ M) (e.inv.app V y) := by
  have h : (Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous u hcover A ≪≫
        Adjunction.rightAdjointUniq
          ((Φ.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
            (sheafFiberIsoOfFiberIso (Φ.comap u hcover) Ψ e))
          Ψ.skyscraperSheafAdjunction).hom.app M =
      𝟙 _ ≫ (Adjunction.rightAdjointUniq
          ((Φ.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
            (sheafFiberIsoOfFiberIso (Φ.comap u hcover) Ψ e))
          Ψ.skyscraperSheafAdjunction).hom.app M := rfl
  rw [h, Category.id_comp]
  exact rightAdjointUniq_comap_skyscraper_hom_app_π Φ Ψ u hcover e M V y

end CategoryTheory.GrothendieckTopology.Point

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-! ### The direct image of sheaves of rings -/

/-- A functor sends `a ≫ b` to `e` if it sends `a` to `c` and `b` to `d` and `c ≫ d = e`. -/
private theorem map_comp_eq_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : F.obj X ⟶ F.obj Y} {d : F.obj Y ⟶ F.obj Z}
    {e : F.obj X ⟶ F.obj Z} (ha : F.map a = c) (hb : F.map b = d) (h : c ≫ d = e) :
    F.map (a ≫ b) = e := by
  rw [F.map_comp, ha, hb, h]

section PushforwardRingFactors

variable [(spacesBaseChange B S hS f).functor.IsContinuous
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)]

/-- Restriction of sheaves of rings along the functor from étale charts to algebraic spaces étale
over $Y$ is the functor on sheaves of rings given by the restriction of sheaves of sets. -/
def pushforwardRingTail6 :
    (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
          (SmallEtale.topology B S hS Y.1)
          ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)) ≅
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  Functor.isoWhiskerLeft _
    (restrictionCommRingNatIso.{u}
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)
      (comparisonFunctor B S hS Y))

/-- The composite of the functors on sheaves of rings given by base change and by restriction to
étale charts of $Y$ is the direct image on the site of algebraic spaces followed by restriction. -/
def pushforwardRingTail5 :
    pullbackCommRingSheafFunctor.{u, u, u + 1, u + 1, u + 1, u + 1}
          (SpacesEtale.topology B S hS Y)
          ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
            (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
        pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
          (SmallEtale.topology B S hS Y.1)
          ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)) ≅
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  Functor.isoWhiskerRight
      (restrictionCommRingNatIso.{u}
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
        (spacesBaseChange B S hS f).functor) _ ≪≫
    pushforwardRingTail6 B S hS f

/-- The functor on sheaves of rings given by base change followed by restriction to étale charts of
$Y$ is the direct image on the site of algebraic spaces followed by restriction. -/
def pushforwardRingTail4 :
    pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
        (SmallEtale.topology B S hS Y.1)
        ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
            (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
          (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)) ≅
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  (pullbackCommRingSheafFunctorComp.{u}
      (SpacesEtale.topology B S hS Y) (SmallEtale.topology B S hS Y.1)
      ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X))
      ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y))).symm ≪≫
    pushforwardRingTail5 B S hS f

/-- The functor on sheaves of rings given by restriction to étale charts of $X$ followed by the
direct image of sheaves of sets is the direct image on the site of algebraic spaces followed by
restriction. -/
def pushforwardRingTail3 :
    pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
        (SmallEtale.topology B S hS Y.1)
        ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ⋙
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward) ≅
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        (comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  pullbackCommRingSheafFunctorIsoOfNatIso.{u, u, u, u + 1, u + 1, u + 1} _
      (smallEtaleRingedToposHomPushforwardIso B S hS f) ≪≫
    pushforwardRingTail4 B S hS f

/-- The isomorphism `AlgebraicGeometry.Space.pushforwardRingTail6` is the identity on sheaves of
sets. -/
theorem pushforwardRingTail6_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pushforwardRingTail6 B S hS f).hom.app H) = 𝟙 _ :=
  underlyingRingSheaf_map_restrictionCommRingNatIso_hom.{u}
    (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)
    (comparisonFunctor B S hS Y) _

/-- The first factor of `AlgebraicGeometry.Space.pushforwardRingTail5` is the identity on sheaves of
sets. -/
private theorem pushforwardRingFactor5_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((Functor.isoWhiskerRight
            (restrictionCommRingNatIso.{u} (SpacesEtale.topology B S hS Y)
              (SpacesEtale.topology B S hS X) (spacesBaseChange B S hS f).functor)
            (pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
              (SmallEtale.topology B S hS Y.1)
              ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
                (SmallEtale.topology B S hS Y.1)
                (SpacesEtale.topology B S hS Y)))).hom.app H) = 𝟙 _ := by
  change (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
      (pullbackCommRingSheafMap.{u, u, u, u + 1, u + 1, u + 1}
        (SmallEtale.topology B S hS Y.1)
        ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y))
        ((restrictionCommRingNatIso.{u} (SpacesEtale.topology B S hS Y)
          (SpacesEtale.topology B S hS X)
          (spacesBaseChange B S hS f).functor).hom.app H)) = 𝟙 _
  rw [underlyingRingSheaf_map_pullbackCommRingSheafMap.{u, u, u, u + 1, u + 1, u + 1},
    underlyingRingSheaf_map_restrictionCommRingNatIso_hom]
  exact CategoryTheory.Functor.map_id _ _

/-- The first factor of `AlgebraicGeometry.Space.pushforwardRingTail4` is the identity on sheaves of
sets. -/
private theorem pushforwardRingFactor4_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pullbackCommRingSheafFunctorComp.{u, u + 1, u + 1, u + 1, u + 1, u, u + 1}
            (SpacesEtale.topology B S hS Y) (SmallEtale.topology B S hS Y.1)
            ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
              (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X))
            ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
              (SmallEtale.topology B S hS Y.1)
              (SpacesEtale.topology B S hS Y))).inv.app H) = 𝟙 _ := by
  rw [← Iso.app_inv, ← Functor.mapIso_inv]
  exact Iso.inv_ext ((Category.comp_id _).trans
    (forget_map_pullbackCommRingSheafComp_hom.{u, u + 1, u + 1, u + 1, u + 1, u, u + 1}
      (SpacesEtale.topology B S hS Y) (SmallEtale.topology B S hS Y.1)
      ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X))
      ((comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y)) H))

omit [(spacesBaseChange B S hS f).functor.IsContinuous
  (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)] in
/-- The second factor of `AlgebraicGeometry.Space.pushforwardRingTail1` is the identity on sheaves
of sets. -/
private theorem pushforwardRingFactor2_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pullbackCommRingSheafFunctorComp.{u, u + 1, u + 1, u, u + 1, u, u + 1}
            (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
            ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
              (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))
            (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward).hom.app H) = 𝟙 _ :=
  forget_map_pullbackCommRingSheafComp_hom.{u, u + 1, u + 1, u, u + 1, u, u + 1}
    (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
    ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))
    (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward H

/-- The isomorphism `AlgebraicGeometry.Space.pushforwardRingTail5` is the identity on sheaves of
sets. -/
theorem pushforwardRingTail5_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pushforwardRingTail5 B S hS f).hom.app H) = 𝟙 _ := by
  exact map_comp_eq_of_eq _ (pushforwardRingFactor5_forget B S hS f H)
    (pushforwardRingTail6_forget B S hS f H) (Category.comp_id _)

/-- The isomorphism `AlgebraicGeometry.Space.pushforwardRingTail4` is the identity on sheaves of
sets. -/
theorem pushforwardRingTail4_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pushforwardRingTail4 B S hS f).hom.app H) = 𝟙 _ := by
  exact map_comp_eq_of_eq _ (pushforwardRingFactor4_forget B S hS f H)
    (pushforwardRingTail5_forget B S hS f H) (Category.comp_id _)

/-- The isomorphism `AlgebraicGeometry.Space.pushforwardRingTail3` is on sheaves of sets the
comparison of the direct images of sheaves of sets. -/
theorem pushforwardRingTail3_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pushforwardRingTail3 B S hS f).hom.app H) =
      (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app
        (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H) := by
  exact map_comp_eq_of_eq _
    (underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom.{u, u, u, u + 1,
      u + 1, u + 1} (SmallEtale.topology B S hS Y.1) H
      (smallEtaleRingedToposHomPushforwardIso B S hS f))
    (pushforwardRingTail4_forget B S hS f H) (Category.comp_id _)

end PushforwardRingFactors

/-- Restriction of sheaves of rings to étale charts of $X$ followed by the direct image of sheaves
of rings is the functor given by the same functors on sheaves of sets. -/
def pushforwardRingTail1 :
    (comparisonFunctor B S hS X).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ⋙
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing ≅
      pullbackCommRingSheafFunctor.{u, u, u, u + 1, u + 1, u + 1}
        (SmallEtale.topology B S hS Y.1)
        ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ⋙
          (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward) :=
  Functor.isoWhiskerRight
      (restrictionCommRingNatIso.{u}
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
        (comparisonFunctor B S hS X)).symm _ ≪≫
    pullbackCommRingSheafFunctorComp.{u}
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1)
      ((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X))
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforward

/-- The direct image of sheaves of rings on the small étale sites is the one on the sites of
algebraic spaces. -/
def smallEtaleRingedToposHomPushforwardRing :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    (comparisonFunctor B S hS X).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ⋙
      (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing ≅
    (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) := by
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact pushforwardRingTail1 B S hS f ≪≫ pushforwardRingTail3 B S hS f

/-- The first factor of `AlgebraicGeometry.Space.pushforwardRingTail1` is the identity on sheaves of
sets. -/
private theorem pushforwardRingFactor1_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((Functor.isoWhiskerRight
            (restrictionCommRingNatIso.{u} (SmallEtale.topology B S hS X.1)
              (SpacesEtale.topology B S hS X) (comparisonFunctor B S hS X)).symm
            (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing).hom.app H) =
      𝟙 ((smallEtaleRingedToposHom B S hS f).toToposHom.pushforward.obj
        (((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
            (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).obj
          (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H))) := by
  have h1 : (sheafCompose (SmallEtale.topology B S hS X.1) (forget CommRingCat.{u})).map
        ((restrictionCommRingNatIso.{u} (SmallEtale.topology B S hS X.1)
          (SpacesEtale.topology B S hS X) (comparisonFunctor B S hS X)).inv.app H) =
      𝟙 (((comparisonFunctor B S hS X).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).obj
        (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H)) :=
    restrictionCommRingIso_inv_forget.{u} (SmallEtale.topology B S hS X.1)
      (SpacesEtale.topology B S hS X) (comparisonFunctor B S hS X) H
  change (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
      ((smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing.map
        ((restrictionCommRingNatIso.{u} (SmallEtale.topology B S hS X.1)
          (SpacesEtale.topology B S hS X) (comparisonFunctor B S hS X)).inv.app H)) = _
  refine Eq.trans (MorphismOfTopoi.pushforwardRing_map_forget _ _) ?_
  rw [h1]
  exact CategoryTheory.Functor.map_id _ _

/-- The isomorphism `AlgebraicGeometry.Space.pushforwardRingTail1` is the identity on sheaves of
sets. -/
theorem pushforwardRingTail1_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((pushforwardRingTail1 B S hS f).hom.app H) = 𝟙 _ := by
  exact map_comp_eq_of_eq _ (pushforwardRingFactor1_forget B S hS f H)
    (pushforwardRingFactor2_forget B S hS f H) (Category.comp_id _)

/-- The comparison of the direct images of sheaves of rings is on the underlying sheaves of sets the
comparison of the direct images of sheaves of sets. -/
theorem smallEtaleRingedToposHomPushforwardRing_forget
    (H : Sheaf (SpacesEtale.topology B S hS X) CommRingCat.{u}) :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    (sheafCompose (SmallEtale.topology B S hS Y.1) (forget CommRingCat.{u})).map
        ((smallEtaleRingedToposHomPushforwardRing B S hS f).hom.app H) =
      (smallEtaleRingedToposHomPushforwardIso B S hS f).hom.app
        (DCAG.underlyingRingSheaf (SpacesEtale.topology B S hS X) H) := by
  exact map_comp_eq_of_eq _ (pushforwardRingTail1_forget B S hS f H)
    (pushforwardRingTail3_forget B S hS f H) (Category.id_comp _)

variable (x : GeometricPoint B S hS X.1)

/-- The skyscraper sheaf of rings at $x$ on the small étale site is the restriction of the one on
the site of algebraic spaces étale over $X$. -/
def chartSkyscraperRingIso :
    (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor (A := CommRingCat.{u}) ≅
      (spacesEtaleSitePoint x).skyscraperSheafFunctor ⋙
        (comparisonFunctor B S hS X).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) :=
  Iso.refl _

/-- On the sites of algebraic spaces étale over $X$ and $Y$, the direct image of the skyscraper
sheaf of rings at $x$ is the skyscraper sheaf at $y$. -/
def spacesBaseChangeSkyscraperRingIso :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    (spacesEtaleSitePoint x).skyscraperSheafFunctor (A := CommRingCat.{u}) ⋙
        (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous CommRingCat.{u}
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ≅
      (spacesEtaleSitePoint (geometricPointMap f.hom x)).skyscraperSheafFunctor := by
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  set u := (spacesBaseChange B S hS f).functor with hu
  set Px := spacesEtaleSitePoint x with hPx
  set Py := spacesEtaleSitePoint (geometricPointMap f.hom x) with hPy
  haveI : PreservesLimitsOfShape (Discrete PEmpty.{1}) u :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal u
      (SpacesEtale.isTerminalFinal B S hS Y)
      (isTerminalSpacesBaseChangeIdObj B S hS f)
  letI : HasFiniteLimits (SpacesEtale B S hS Y) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  letI : PreservesFiniteLimits u := preservesFiniteLimits_of_preservesTerminal_and_pullbacks u
  letI : RepresentablyFlat u := flat_of_preservesFiniteLimits u
  let hcover : CoverPreserving (SpacesEtale.topology B S hS Y)
      (SpacesEtale.topology B S hS X) u := CoverPreserving.of_isContinuous u _ _
  let efib : u ⋙ Px.fiber ≅ Py.fiber := spacesBaseChangeFiberIso B S hS f x
  haveI : InitiallySmall.{u} (u ⋙ Px.fiber).Elements :=
    initiallySmall_of_initial_of_initiallySmall
      (CategoryOfElements.equivalenceOfNatIso efib).inverse
  exact Px.skyscraperSheafFunctorCompSheafPushforwardContinuous u hcover CommRingCat.{u} ≪≫
    Adjunction.rightAdjointUniq
      ((Px.comap u hcover).skyscraperSheafAdjunction.ofNatIsoLeft
        (Point.sheafFiberIsoOfFiberIso (Px.comap u hcover) Py efib))
      Py.skyscraperSheafAdjunction

/-- The direct image along $f$ of the skyscraper sheaf of rings at $x$ is the skyscraper sheaf at
the image $y$ of $x$. -/
def smallEtaleSkyscraperRingIso :
    (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafFunctor (A := CommRingCat.{u}) ⋙
        (smallEtaleRingedToposHom B S hS f).toToposHom.pushforwardRing ≅
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafFunctor := by
  letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  exact Functor.isoWhiskerRight (chartSkyscraperRingIso B S hS x) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (smallEtaleRingedToposHomPushforwardRing B S hS f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (spacesBaseChangeSkyscraperRingIso B S hS f x) _ ≪≫
    (chartSkyscraperRingIso B S hS (geometricPointMap f.hom x)).symm

/-- For a sheaf of commutative rings $G$ on the small étale site of $Y$, the stalk of $f^{-1}G$ at a
geometric point $x$ is the stalk of $G$ at the image of $x$. -/
def smallEtaleInverseImageFiberRingIso :
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).sheafFiber
        (A := CommRingCat.{u}) ≅
      (smallEtaleRingedToposHom B S hS f).toToposHom.inverseImageRing ⋙
        (etaleSitePoint B S hS X.1 x X.2).sheafFiber (A := CommRingCat.{u}) :=
  (conjugateIsoEquiv
      ((smallEtaleRingedToposHom B S hS f).toToposHom.ringAdjunction.comp
        (etaleSitePoint B S hS X.1 x X.2).skyscraperSheafAdjunction)
      (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2).skyscraperSheafAdjunction).symm
    (smallEtaleSkyscraperRingIso B S hS f x)

/-- The factors of the isomorphism from the direct image of the skyscraper sheaf of rings at $x$ to
the skyscraper sheaf at $y$, for an algebraic space $V$ étale over $Y$: a lift of $y$ to $V$
corresponds to a lift of $x$ to $X ×_Y V$. -/
theorem spacesBaseChangeSkyscraperRingIso_hom_app_π (M : CommRingCat.{u})
    (V : SpacesEtale B S hS Y)
    (v : (spacesEtaleSitePoint (geometricPointMap f.hom x)).fiber.obj V) :
    letI := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
    ((spacesBaseChangeSkyscraperRingIso B S hS f x).hom.app M).hom.app (Opposite.op V) ≫
        Pi.π (fun _ : (spacesEtaleSitePoint (geometricPointMap f.hom x)).fiber.obj V ↦ M) v =
      Pi.π (fun _ : (spacesEtaleSitePoint x).fiber.obj
        ((spacesBaseChange B S hS f).functor.obj V) ↦ M)
        ((spacesBaseChangeFiberIso B S hS f x).inv.app V v) := by
  have := (spacesBaseChange_isMorphismOfSites B S hS f).isContinuous
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (spacesBaseChange B S hS f).functor :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal _
      (SpacesEtale.isTerminalFinal B S hS Y)
      (isTerminalSpacesBaseChangeIdObj B S hS f)
  have : HasFiniteLimits (SpacesEtale B S hS Y) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits (spacesBaseChange B S hS f).functor :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks _
  have : RepresentablyFlat (spacesBaseChange B S hS f).functor :=
    flat_of_preservesFiniteLimits _
  let efib : (spacesBaseChange B S hS f).functor ⋙ (spacesEtaleSitePoint x).fiber ≅
      (spacesEtaleSitePoint (geometricPointMap f.hom x)).fiber :=
    spacesBaseChangeFiberIso B S hS f x
  have : InitiallySmall.{u}
      ((spacesBaseChange B S hS f).functor ⋙ (spacesEtaleSitePoint x).fiber).Elements :=
    initiallySmall_of_initial_of_initiallySmall
      (CategoryOfElements.equivalenceOfNatIso efib).inverse
  exact Point.comapSkyscraperPushforward_hom_app_π (spacesEtaleSitePoint x)
    (spacesEtaleSitePoint (geometricPointMap f.hom x)) (spacesBaseChange B S hS f).functor
    (CoverPreserving.of_isContinuous _ _ _) (spacesBaseChangeFiberIso B S hS f x) M V v

end AlgebraicGeometry.Space

end
