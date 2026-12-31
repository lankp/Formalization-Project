/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardUnitArrowCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardPresentationArrows
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardSectionsEtaleRestriction

/-!
# The first arrow of the sequence `0 → f_*F → a_*(F|_U) → b_*(F|_R)` on sections

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `τ : U ⟶ X` an étale morphism and `a = τ ≫ f`.
For a sheaf of sets `G` on the small étale site of `X`, the first arrow `f_*G ⟶ a_*(G|_U)`
(`AlgebraicGeometry.Space.chartDirectImageUnitArrow`) is defined by the unit `G ⟶ τ_*(G|_U)`. On
sections over `V` it is the restriction of sections along the projection `U ⨯ (V ×_Y X) ⟶ V ×_Y X`.

## Main definitions

* `AlgebraicGeometry.Space.postcompBaseChangeCompSnd`: the projection `V ×_Y U ⟶ V ×_Y X`, natural
  in `V`.

## Main results

* `AlgebraicGeometry.Space.counit_comp_smallEtaleSetRestrictionAdjunction_unit`: the unit
  `G ⟶ τ_*(G|_U)` on the site of all algebraic spaces étale over `X`.
* `AlgebraicGeometry.Space.chartDirectImageUnitArrow_sectionsIso`: the first arrow on sections.

## Notation

* `𝒞 X`: the restriction of sheaves to the small étale site of `X`, an equivalence.
* `𝓔 G`: the extension of a sheaf `G` on the small étale site to all algebraic spaces étale over
  `X`.
* `𝒯 f`: the direct image of sheaves on these larger sites.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.Equivalence

variable {C D K L : Type*} [Category* C] [Category* D] [Category* K] [Category* L] (e : C ≌ D)

/-- A morphism `m : e.functor.obj A ⟶ P` with transpose `a : A ⟶ e.inverse.obj P` satisfies
`e.inverse.map m = e.unitIso.inv.app A ≫ a`. -/
theorem inverse_map_eq_unitIso_inv_comp {A : C} {P : D} (m : e.functor.obj A ⟶ P)
    (a : A ⟶ e.inverse.obj P) (ha : e.functor.map a ≫ e.counitIso.hom.app P = m) :
    e.inverse.map m = e.unitIso.inv.app A ≫ a := by
  subst ha
  rw [Functor.map_comp, inv_fun_map]
  simp

/-- A morphism `m : P ⟶ e.functor.obj A` with transpose `v : e.inverse.obj P ⟶ A` satisfies
`e.inverse.map m = v ≫ e.unitIso.hom.app A`. -/
theorem inverse_map_eq_comp_unitIso_hom {A : C} {P : D} (m : P ⟶ e.functor.obj A)
    (v : e.inverse.obj P ⟶ A) (hv : e.functor.map v = e.counitIso.hom.app P ≫ m) :
    e.inverse.map m = v ≫ e.unitIso.hom.app A := by
  obtain rfl : m = e.counitIso.inv.app P ≫ e.functor.map v := by rw [hv]; simp
  rw [Functor.map_comp, inv_fun_map]
  simp

/-- Let `m : P ⟶ e.functor.obj A` have the transpose `v`. In a composite of images under a functor
`T`, the morphism `e.inverse.map m` followed by the inverse of the unit is `v`. -/
theorem map_map_inverse_map_comp (T : C ⥤ K) (F : K ⥤ L) {A : C} {P : D} (m : P ⟶ e.functor.obj A)
    (v : e.inverse.obj P ⟶ A) (hv : e.functor.map v = e.counitIso.hom.app P ≫ m) {Z : K}
    (c : T.obj A ⟶ Z) :
    F.map (T.map (e.inverse.map m)) ≫ F.map (T.map (e.unitIso.inv.app A) ≫ c) =
      F.map (T.map v ≫ c) := by
  rw [← F.map_comp, ← Category.assoc, ← T.map_comp, inverse_map_eq_comp_unitIso_hom e m v hv]
  simp

end CategoryTheory.Equivalence

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

local notation "𝒞" => smallEtaleComparisonRestriction B S hS
local notation "𝒯" => spacesSetBaseChange B S hS
local notation "𝓔" G:max => Functor.obj (Equivalence.inverse (Functor.asEquivalence (𝒞 _))) G

/-! ### The projection `V ×_Y U ⟶ V ×_Y X` -/

section Projection

variable {X U Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom) (f : X ⟶ Y)

/-- For `V` étale over `Y`, the projection `V ×_Y U ⟶ V ×_Y X` over `X`, as a morphism of functors
in `V`. -/
noncomputable def postcompBaseChangeCompSnd :
    (spacesBaseChange B S hS (τ ≫ f)).functor ⋙ spacesEtalePostcomp B S hS τ hτ ⟶
      (spacesBaseChange B S hS f).functor where
  app W := (spacesEtalePostcomp B S hS τ hτ).map
        ((spacesBaseChangeComp B S hS τ f).inv.app W) ≫
      (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app
        ((spacesBaseChange B S hS f).functor.obj W)
  naturality W W' k := by
    have h : (spacesBaseChange B S hS (τ ≫ f)).functor.map k ≫
          (spacesBaseChangeComp B S hS τ f).inv.app W' =
        (spacesBaseChangeComp B S hS τ f).inv.app W ≫
          (spacesBaseChange B S hS τ).functor.map ((spacesBaseChange B S hS f).functor.map k) :=
      (spacesBaseChangeComp B S hS τ f).inv.naturality k
    have hc : (spacesEtalePostcomp B S hS τ hτ).map ((spacesBaseChange B S hS τ).functor.map
            ((spacesBaseChange B S hS f).functor.map k)) ≫
          (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app
            ((spacesBaseChange B S hS f).functor.obj W') =
        (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app
            ((spacesBaseChange B S hS f).functor.obj W) ≫
          (spacesBaseChange B S hS f).functor.map k :=
      (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.naturality
        ((spacesBaseChange B S hS f).functor.map k)
    rw [Functor.comp_map, ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
      Category.assoc, hc, ← Category.assoc]

/-- Under the isomorphism of `V ×_Y U` with the product `U ⨯ (V ×_Y X)` over `X`, the morphism
`postcompBaseChangeCompSnd` is the second projection. -/
theorem postcompBaseChangeCompSnd_app_prodIso (W : SpacesEtale B S hS Y) :
    (postcompBaseChangeCompSnd B S hS τ hτ f).app W =
      (postcompBaseChangeCompProdIso B S hS τ hτ f).hom.app W ≫ prod.snd := by
  have h : (postcompBaseChangeProdIso B S hS τ hτ (spacesBaseChange B S hS τ)).hom.app
        ((spacesBaseChange B S hS f).functor.obj W) ≫ prod.snd =
      (spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app
        ((spacesBaseChange B S hS f).functor.obj W) :=
    (postcompBaseChangeProdIsoApp_hom_snd B S hS τ hτ (spacesBaseChange B S hS τ)
        ((spacesBaseChange B S hS f).functor.obj W)).trans
      (spacesEtalePostcompBaseChangeAdjunction_counit_app_eq B S hS τ hτ
        ((spacesBaseChange B S hS f).functor.obj W)).symm
  simp only [postcompBaseChangeCompSnd, postcompBaseChangeCompProdIso, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Category.id_comp]
  rw [← h]
  exact (Category.assoc _ _ _).symm

/-- For a sheaf of sets `M` on the algebraic spaces étale over `X`, the arrow `f_*M ⟶ (τ ≫
f)_*(M|_U)` given by the unit is the restriction of sections along `postcompBaseChangeCompSnd`. -/
theorem spacesDirectImageUnitArrow_hom
    (M : Sheaf (SpacesEtale.topology B S hS X) (Type u)) :
    ((𝒯 f).map ((spacesEtalePostcompSheafAdjunction B S hS (Type u) τ hτ).unit.app M) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS τ f).hom.app
          ((spacesEtaleSetRestriction B S hS τ hτ).obj M)).hom =
      Functor.whiskerRight (NatTrans.op (postcompBaseChangeCompSnd B S hS τ hτ f)) M.obj := by
  refine NatTrans.ext (funext fun W ↦ ?_)
  exact (M.obj.map_comp
    ((spacesEtalePostcompBaseChangeAdjunction B S hS τ hτ).counit.app
      ((spacesBaseChange B S hS f).functor.obj W.unop)).op
    ((spacesEtalePostcomp B S hS τ hτ).map
      ((spacesBaseChangeComp B S hS τ f).inv.app W.unop)).op).symm

end Projection

/-! ### The unit of étale restriction -/

section Unit

variable {X U Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))

/-- The isomorphism `𝓔 (G|_U) ≅ (𝓔 G)|_U` is compatible with the isomorphisms of `G|_U` and `G` with
the restrictions of their extensions. -/
theorem comparison_map_extensionRestrictionIso_inv_comp_counit :
    (𝒞 U).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).inv ≫
        (𝒞 U).asEquivalence.counitIso.hom.app ((smallEtaleSetRestriction B S hS τ hτ).obj G) =
      (smallEtaleSetRestriction B S hS τ hτ).map ((𝒞 X).asEquivalence.counitIso.hom.app G) :=
  (Iso.inv_comp_eq ((𝒞 U).mapIso ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G))).mpr
    (smallEtaleSetRestrictionConjMate_counit B S hS τ hτ G).symm

/-- The unit `G ⟶ τ_*(G|_U)` on the small étale site is the restriction of the unit
`𝓔 G ⟶ τ_*((𝓔 G)|_U)`. -/
theorem counit_comp_smallEtaleSetRestrictionAdjunction_unit :
    (𝒞 X).asEquivalence.counitIso.hom.app G ≫
        (smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app G =
      (𝒞 X).map ((spacesEtalePostcompSheafAdjunction B S hS (Type u) τ hτ).unit.app (𝓔 G) ≫
        (𝒯 τ).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).inv) := by
  have hC := Equivalence.inverse_map_eq_unitIso_inv_comp (𝒞 U).asEquivalence _ _
    (comparison_map_extensionRestrictionIso_inv_comp_counit B S hS τ hτ G)
  have hstep : (smallEtaleDirectImage B S hS τ).map ((smallEtaleSetRestriction B S hS τ hτ).map
        ((𝒞 X).asEquivalence.counitIso.hom.app G)) =
      (smallToposMorphismTypeUComparison B S hS τ).hom.app
          ((spacesEtaleSetRestriction B S hS τ hτ).obj (𝓔 G)) ≫
        (𝒞 X).map ((𝒯 τ).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).inv) :=
    (congrArg (fun m ↦ (𝒞 X).map ((𝒯 τ).map m)) hC).trans
      ((congrArg (𝒞 X).map ((𝒯 τ).map_comp _ _)).trans (((𝒞 X).map_comp _ _).trans
        (congrArg (· ≫ (𝒞 X).map ((𝒯 τ).map _)) (Category.comp_id _).symm)))
  refine ((smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.naturality _).trans ?_
  refine (congrArg (_ ≫ ·) hstep).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ (𝒞 X).map _)
    (smallEtaleSetRestrictionAdjunction_unit_comparison B S hS τ hτ (𝓔 G))).trans
      ((𝒞 X).map_comp _ _).symm

/-- The first arrow `f_*G ⟶ (τ ≫ f)_*(G|_U)` given by the unit of étale restriction is the
restriction of an arrow between sheaves on the algebraic spaces étale over `Y`. -/
theorem chartDirectImageUnitArrow_eq_comparison_map (f : X ⟶ Y) :
    chartDirectImageUnitArrow B S hS f hτ G =
      (𝒞 Y).map (((𝒯 f).map
            ((spacesEtalePostcompSheafAdjunction B S hS (Type u) τ hτ).unit.app (𝓔 G)) ≫
          (spacesBaseChangePushforwardCompTypeU B S hS τ f).hom.app _) ≫
        (𝒯 (τ ≫ f)).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).inv) := by
  have h : chartDirectImageUnitArrow B S hS f hτ G = (smallEtaleDirectImage B S hS f).map
      ((smallEtaleSetRestrictionAdjunction B S hS τ hτ).unit.app G) ≫
        (smallEtaleDirectImageCompIso B S hS τ f).hom.app _ := rfl
  refine h.trans ((congrArg (_ ≫ ·) (smallEtaleDirectImageCompIso_hom_app B S hS τ f _)).trans ?_)
  refine (Equivalence.map_map_inverse_map_comp (𝒞 X).asEquivalence (𝒯 f) (𝒞 Y) _ _
    (counit_comp_smallEtaleSetRestrictionAdjunction_unit B S hS τ hτ G).symm _).trans
      (congrArg (𝒞 Y).map ?_)
  refine (congrArg (· ≫ _) ((𝒯 f).map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) ((spacesBaseChangePushforwardCompTypeU B S hS τ f).hom.naturality
    ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).inv)).trans
      (Category.assoc _ _ _).symm

/-- On sections over `V`, the first arrow `f_*G ⟶ (τ ≫ f)_*(G|_U)` given by the unit of étale
restriction is the restriction of sections of `𝓔 G` along `V ×_Y U ⟶ V ×_Y X`. -/
theorem chartDirectImageUnitArrow_baseChangeIso (f : X ⟶ Y) :
    (chartDirectImageUnitArrow B S hS f hτ G).hom ≫
        (directImageEtaleRestrictionBaseChangeIso B S hS τ hτ f G).hom =
      Functor.whiskerLeft (comparisonFunctor B S hS Y).op
        (Functor.whiskerRight (NatTrans.op (postcompBaseChangeCompSnd B S hS τ hτ f))
          (𝓔 G).obj) := by
  have key : chartDirectImageUnitArrow B S hS f hτ G ≫ (𝒞 Y).map ((𝒯 (τ ≫ f)).map
        ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).hom) =
      (𝒞 Y).map ((𝒯 f).map
          ((spacesEtalePostcompSheafAdjunction B S hS (Type u) τ hτ).unit.app (𝓔 G)) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS τ f).hom.app _) := by
    refine (congrArg (· ≫ _) (chartDirectImageUnitArrow_eq_comparison_map B S hS τ hτ G f)).trans ?_
    refine ((𝒞 Y).map_comp _ _).symm.trans (congrArg (𝒞 Y).map ?_)
    exact (Iso.eq_comp_inv ((𝒯 (τ ≫ f)).mapIso
      ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G))).mp rfl
  exact (Sheaf.hom_ext_iff.mp key).trans
    (congrArg (Functor.whiskerLeft (comparisonFunctor B S hS Y).op)
      (spacesDirectImageUnitArrow_hom B S hS τ hτ f (𝓔 G)))

/-- On sections over `V`, the first arrow `f_*G ⟶ (τ ≫ f)_*(G|_U)` given by the unit of étale
restriction is the restriction of sections of `𝓔 G` along the projection `U ⨯ (V ×_Y X) ⟶ V ×_Y X`.
-/
theorem chartDirectImageUnitArrow_sectionsIso (f : X ⟶ Y) :
    (chartDirectImageUnitArrow B S hS f hτ G).hom ≫
        (directImageEtaleRestrictionSectionsIso B S hS τ hτ f G).hom =
      Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
        (Functor.whiskerRight (NatTrans.op ((prodComonad (etaleOverObj B S hS τ hτ)).ε))
            (𝓔 G).obj :
          (𝓔 G).obj ⟶ (prod.functor.obj (etaleOverObj B S hS τ hτ)).op ⋙ (𝓔 G).obj) := by
  have hsections : Functor.whiskerRight
          (NatTrans.op (postcompBaseChangeCompSnd B S hS τ hτ f)) (𝓔 G).obj ≫
        (postcompBaseChangeCompSectionsIso B S hS τ hτ f (𝓔 G).obj).hom =
      Functor.whiskerLeft (spacesBaseChange B S hS f).functor.op
        (Functor.whiskerRight (NatTrans.op ((prodComonad (etaleOverObj B S hS τ hτ)).ε))
          (𝓔 G).obj) := by
    refine NatTrans.ext (funext fun W ↦ ?_)
    refine ((𝓔 G).obj.map_comp
      ((postcompBaseChangeCompSnd B S hS τ hτ f).app W.unop).op
      ((postcompBaseChangeCompProdIso B S hS τ hτ f).inv.app W.unop).op).symm.trans ?_
    exact congrArg (fun m ↦ (𝓔 G).obj.map (Quiver.Hom.op m))
      ((Iso.inv_comp_eq ((postcompBaseChangeCompProdIso B S hS τ hτ f).app W.unop)).mpr
        (postcompBaseChangeCompSnd_app_prodIso B S hS τ hτ f W.unop))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ Functor.whiskerLeft (comparisonFunctor B S hS Y).op
      (postcompBaseChangeCompSectionsIso B S hS τ hτ f (𝓔 G).obj).hom)
    (chartDirectImageUnitArrow_baseChangeIso B S hS τ hτ G f)).trans
      (congrArg (Functor.whiskerLeft (comparisonFunctor B S hS Y).op) hsections)

end Unit

end AlgebraicGeometry.Space
