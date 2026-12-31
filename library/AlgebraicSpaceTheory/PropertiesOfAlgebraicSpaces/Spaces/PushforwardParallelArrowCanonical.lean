/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardParallelArrowCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardUnitArrowCanonical

/-!
# The parallel arrows of the sequence `0 → f_*F → a_*(F|_U) → b_*(F|_R)` on sections

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `θ : R ⟶ U` and `τ : U ⟶ X` étale morphisms,
`a = τ ≫ f` and `b = θ ≫ τ ≫ f`. For a sheaf of sets `G` on the small étale site of `X`, the arrow
`a_*(G|_U) ⟶ b_*(G|_R)` (`AlgebraicGeometry.Space.chartDirectImageParallelArrow`) is defined by the
unit `G|_U ⟶ θ_*(G|_R)`. On sections over `V` it is the restriction of sections along
`V ×_Y R ⟶ V ×_Y U`.

## Main results

* `AlgebraicGeometry.Space.postcompBaseChange_counit_comp`: the counit of base change along `θ` is
  the projection `W ×_X R ⟶ W ×_X U`.
* `AlgebraicGeometry.Space.directImageEtaleRestrictionParallel_eq_chartDirectImageParallelArrow`:
  the arrow on sections.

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

namespace AlgebraicGeometry.Space

/-! ### Composites in a category -/

section Category

variable {C D K L : Type*} [Category* C] [Category* D] [Category* K] [Category* L]

/-- A morphism `w`, moved to the other side of an equivalence and back, in a composite of images. -/
private theorem map_comp_map_inverse_map_functor_map (e : C ≌ D) (T : C ⥤ K) (F : K ⥤ L) {A A' : C}
    (w : A ⟶ A') {P Q : K} (p : P ⟶ T.obj A) (q : T.obj A' ⟶ Q) :
    F.map (p ≫ T.map (e.unitIso.hom.app A)) ≫ F.map (T.map (e.inverse.map (e.functor.map w))) ≫
      F.map (T.map (e.unitIso.inv.app A') ≫ q) = F.map (p ≫ T.map w ≫ q) := by
  have h : T.map w = T.map (e.unitIso.hom.app A) ≫ T.map (e.inverse.map (e.functor.map w)) ≫
      T.map (e.unitIso.inv.app A') := by
    rw [← T.map_comp, ← T.map_comp, Equivalence.inv_fun_map]
    simp
  rw [h, ← F.map_comp, ← F.map_comp]
  simp only [Category.assoc]

/-- Naturality of the unit of an adjunction in a composite. -/
private theorem unit_app_comp_map_map_comp {F : C ⥤ D} {T : D ⥤ C} (adj : F ⊣ T) {A A' : C} {Z : D}
    (φ : A ⟶ A') (ψ : F.obj A' ⟶ Z) :
    adj.unit.app A ≫ T.map (F.map φ ≫ ψ) = φ ≫ adj.unit.app A' ≫ T.map ψ := by
  simp

/-- Naturality of `α : F ⋙ T ⟶ T'` in a composite. -/
private theorem map_comp_comp_app {F : C ⥤ D} {T : D ⥤ K} {T' : C ⥤ K} (α : F ⋙ T ⟶ T') {A A' : D}
    {Z Z' : C} (φ : A ⟶ A') (η : A' ⟶ F.obj Z) (ψ : Z ⟶ Z') :
    T.map (φ ≫ η ≫ F.map ψ) ≫ α.app Z' = T.map φ ≫ (T.map η ≫ α.app Z) ≫ T'.map ψ := by
  have h : T.map (F.map ψ) ≫ α.app Z' = α.app Z ≫ T'.map ψ := α.naturality ψ
  simp only [Functor.map_comp, Category.assoc, h]

/-- Naturality of `α : T₁ ⟶ F ⋙ T` and `β : F' ⋙ T ⟶ T₂` in a composite. -/
private theorem app_comp_map_comp_app {F : C ⥤ D} {F' : L ⥤ D} {T : D ⥤ K} {T₁ : C ⥤ K}
    {T₂ : L ⥤ K} (α : T₁ ⟶ F ⋙ T) (β : F' ⋙ T ⟶ T₂) {A A' : C} {Z Z' : L}
    (φ : A ⟶ A') (c : F.obj A' ⟶ F'.obj Z) (ψ : Z ⟶ Z') :
    α.app A ≫ T.map (F.map φ ≫ c ≫ F'.map ψ) ≫ β.app Z' =
      T₁.map φ ≫ (α.app A' ≫ T.map c ≫ β.app Z) ≫ T₂.map ψ := by
  have h : T.map (F'.map ψ) ≫ β.app Z' = β.app Z ≫ T₂.map ψ := β.naturality ψ
  have h' : T₁.map φ ≫ α.app A' = α.app A ≫ T.map (F.map φ) := α.naturality φ
  simp only [Functor.map_comp, Category.assoc, h]
  rw [← Category.assoc, ← h', Category.assoc]

/-- The value of a presheaf on a composite of four morphisms. -/
private theorem map_op_comp_comp (M : Cᵒᵖ ⥤ D) {A₁ A₂ A₃ A₄ A₅ : C} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
    (c : A₃ ⟶ A₄) (d : A₄ ⟶ A₅) :
    M.map d.op ≫ (M.map c.op ≫ M.map b.op) ≫ M.map a.op = M.map (a ≫ (b ≫ c) ≫ d).op := by
  simp

end Category

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

local notation "𝒞" => smallEtaleComparisonRestriction B S hS
local notation "𝒯" => spacesSetBaseChange B S hS
local notation "𝓔" G:max => Functor.obj (Equivalence.inverse (Functor.asEquivalence (𝒞 _))) G

/-- The inverse of the isomorphism `h_* ⋙ g_* ≅ (h ≫ g)_*` on the small étale sites. -/
private theorem smallEtaleDirectImageCompIso_inv_app {U V W : AlgebraicSpaces B S hS} (h : U ⟶ V)
    (g : V ⟶ W) (P : Sheaf (SmallEtale.topology B S hS U.1) (Type u)) :
    (smallEtaleDirectImageCompIso B S hS h g).inv.app P =
      (𝒞 W).map ((spacesBaseChangePushforwardCompTypeU B S hS h g).inv.app (𝓔 P) ≫
        (𝒯 g).map ((𝒞 V).asEquivalence.unitIso.hom.app ((𝒯 h).obj (𝓔 P)))) :=
  congrArg Iso.inv (Iso.ext (smallEtaleDirectImageCompIso_hom_app B S hS h g P) :
    (smallEtaleDirectImageCompIso B S hS h g).app P = (𝒞 W).mapIso
      ((𝒯 g).mapIso ((𝒞 V).asEquivalence.unitIso.app ((𝒯 h).obj (𝓔 P))).symm ≪≫
        (spacesBaseChangePushforwardCompTypeU B S hS h g).app (𝓔 P)))

variable {X U R Y : AlgebraicSpaces B S hS} (τ : U ⟶ X) (hτ : IsEtale B S hS τ.hom)
    (θ : R ⟶ U) (hθ' : IsEtale B S hS θ.hom) (hc : IsEtale B S hS (θ ≫ τ).hom)

/-! ### The counit of base change -/

/-- Let `θ : R ⟶ U` and `τ : U ⟶ X` be étale and `W` étale over `X`. The counit of base change along
`θ` at `W ×_X U` is the projection `W ×_X R ⟶ W ×_X U`. -/
theorem postcompBaseChange_counit_comp (W : SpacesEtale B S hS X) :
    (spacesEtalePostcomp B S hS (θ ≫ τ) hc).map
          ((spacesBaseChangeComp B S hS θ τ).inv.app W) ≫
        (spacesEtalePostcomp B S hS τ hτ).map
          ((spacesEtalePostcompBaseChangeAdjunction B S hS θ hθ').counit.app
            ((spacesBaseChange B S hS τ).functor.obj W)) =
      postcompBaseChangeOverMap B S hS τ hτ hc θ rfl (spacesBaseChange B S hS (θ ≫ τ))
        (spacesBaseChange B S hS τ) W := by
  let i := ((spacesBaseChangeComp B S hS θ τ).inv.app W).hom
  have hiso : i.left ≫ ((spacesBaseChangeComp B S hS θ τ).hom.app W).hom.left = 𝟙 _ :=
    congrArg (fun k ↦ k.hom.left) ((spacesBaseChangeComp B S hS θ τ).inv_hom_id_app W)
  refine isPullbackOverEtale_hom_ext B S hS τ hτ
    (postcompBaseChangeFst B S hS τ hτ (spacesBaseChange B S hS τ) W)
    (postcompBaseChangeSnd B S hS τ hτ (spacesBaseChange B S hS τ) W)
    (isPullback_postcompBaseChange B S hS τ hτ (spacesBaseChange B S hS τ) W) ?_ ?_
  · refine Eq.trans ?_ (postcompBaseChangeOverMap_fst B S hS τ hτ hc θ rfl
      (spacesBaseChange B S hS (θ ≫ τ)) (spacesBaseChange B S hS τ) W).symm
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    have hw := Over.w ((spacesEtalePostcompBaseChangeAdjunction B S hS θ hθ').counit.app
      ((spacesBaseChange B S hS τ).functor.obj W)).hom
    exact (congrArg (i.left ≫ ·) hw).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ) (Over.w i)))
  · refine Eq.trans ?_ (postcompBaseChangeOverMap_snd B S hS τ hτ hc θ rfl
      (spacesBaseChange B S hS (θ ≫ τ)) (spacesBaseChange B S hS τ) W).symm
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    exact (congrArg (i.left ≫ ·) (spacesBaseChange_comp_projection B S hS θ τ W).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hiso).trans (Category.id_comp _)))

/-! ### The arrow on the larger sites -/

variable (f : X ⟶ Y) (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))

/-- The isomorphisms `𝓔 (G|_U) ≅ (𝓔 G)|_U` are compatible with composition of étale morphisms. -/
theorem spacesEtaleExtensionRestrictionIso_comp :
    (spacesEtaleSetRestriction B S hS θ hθ').map
          ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).hom ≫
        ((spacesEtaleExtensionRestrictionIso B S hS (θ ≫ τ) hc).app G).inv =
      ((spacesEtaleExtensionRestrictionIso B S hS θ hθ').app
        ((smallEtaleSetRestriction B S hS τ hτ).obj G)).inv := by
  apply (𝒞 R).map_injective
  apply (cancel_mono ((𝒞 R).asEquivalence.counitIso.hom.app
    ((smallEtaleSetRestriction B S hS θ hθ').obj
      ((smallEtaleSetRestriction B S hS τ hτ).obj G)))).mp
  refine Eq.trans ?_ (comparison_map_extensionRestrictionIso_inv_comp_counit B S hS θ hθ' _).symm
  refine ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (comparison_map_extensionRestrictionIso_inv_comp_counit B S hS (θ ≫ τ) hc
      G)))).trans ?_
  exact ((smallEtaleSetRestriction B S hS θ hθ').map_comp _ _).symm.trans
    (congrArg (smallEtaleSetRestriction B S hS θ hθ').map
      (smallEtaleSetRestrictionConjMate_counit B S hS τ hτ G))

/-- The unit `G|_U ⟶ θ_*(G|_R)` on the small étale site is the restriction of the unit
`(𝓔 G)|_U ⟶ θ_*((𝓔 G)|_R)`. -/
private theorem comparison_map_restriction_unit :
    (𝒞 U).map (((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).hom ≫
        (spacesEtalePostcompSheafAdjunction B S hS (Type u) θ hθ').unit.app
          ((spacesEtaleSetRestriction B S hS τ hτ).obj (𝓔 G)) ≫
        (𝒯 θ).map ((spacesEtaleExtensionRestrictionIso B S hS (θ ≫ τ) hc).app G).inv) =
      (𝒞 U).asEquivalence.counitIso.hom.app ((smallEtaleSetRestriction B S hS τ hτ).obj G) ≫
        (smallEtaleSetRestrictionAdjunction B S hS θ hθ').unit.app
          ((smallEtaleSetRestriction B S hS τ hτ).obj G) := by
  refine Eq.trans (congrArg (𝒞 U).map ?_)
    (counit_comp_smallEtaleSetRestrictionAdjunction_unit B S hS θ hθ' _).symm
  rw [← spacesEtaleExtensionRestrictionIso_comp B S hS τ hτ θ hθ' hc G]
  exact (unit_app_comp_map_map_comp _ _ _).symm

/-- The arrow `τ_*((𝓔 G)|_U) ⟶ (θ ≫ τ)_*((𝓔 G)|_R)` given by the unit
`(𝓔 G)|_U ⟶ θ_*((𝓔 G)|_R)`. -/
noncomputable def spacesRestrictionUnitArrow :
    (𝒯 τ).obj ((spacesEtaleSetRestriction B S hS τ hτ).obj (𝓔 G)) ⟶
      (𝒯 (θ ≫ τ)).obj ((spacesEtaleSetRestriction B S hS (θ ≫ τ) hc).obj (𝓔 G)) :=
  (𝒯 τ).map ((spacesEtalePostcompSheafAdjunction B S hS (Type u) θ hθ').unit.app
      ((spacesEtaleSetRestriction B S hS τ hτ).obj (𝓔 G))) ≫
    (spacesBaseChangePushforwardCompTypeU B S hS θ τ).hom.app
      ((spacesEtaleSetRestriction B S hS (θ ≫ τ) hc).obj (𝓔 G))

/-- The arrow `τ_*(G|_U) ⟶ (θ ≫ τ)_*(G|_R)` is the restriction of `spacesRestrictionUnitArrow`. -/
private theorem restrictionUnitArrow_eq_comparison_map :
    restrictionUnitArrow B S hS hτ hθ' hc rfl G =
      (𝒞 X).map ((𝒯 τ).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).hom ≫
        spacesRestrictionUnitArrow B S hS τ hτ θ hθ' hc G ≫
        (𝒯 (θ ≫ τ)).map ((spacesEtaleExtensionRestrictionIso B S hS (θ ≫ τ) hc).app G).inv) := by
  have h : restrictionUnitArrow B S hS hτ hθ' hc rfl G = (smallEtaleDirectImage B S hS τ).map
      ((smallEtaleSetRestrictionAdjunction B S hS θ hθ').unit.app _) ≫
        (smallEtaleDirectImageCompIso B S hS θ τ).hom.app _ := rfl
  refine h.trans ((congrArg (_ ≫ ·) (smallEtaleDirectImageCompIso_hom_app B S hS θ τ _)).trans ?_)
  exact (Equivalence.map_map_inverse_map_comp (𝒞 U).asEquivalence (𝒯 τ) (𝒞 X) _ _
    (comparison_map_restriction_unit B S hS τ hτ θ hθ' hc G) _).trans
      (congrArg (𝒞 X).map (map_comp_comp_app _ _ _ _))

/-- The arrow `(τ ≫ f)_*((𝓔 G)|_U) ⟶ (θ ≫ τ ≫ f)_*((𝓔 G)|_R)` given by the unit
`(𝓔 G)|_U ⟶ θ_*((𝓔 G)|_R)`. -/
noncomputable def spacesDirectImageParallelArrow :
    (𝒯 (τ ≫ f)).obj ((spacesEtaleSetRestriction B S hS τ hτ).obj (𝓔 G)) ⟶
      (𝒯 ((θ ≫ τ) ≫ f)).obj ((spacesEtaleSetRestriction B S hS (θ ≫ τ) hc).obj (𝓔 G)) :=
  (spacesBaseChangePushforwardCompTypeU B S hS τ f).inv.app _ ≫
    (𝒯 f).map (spacesRestrictionUnitArrow B S hS τ hτ θ hθ' hc G) ≫
    (spacesBaseChangePushforwardCompTypeU B S hS (θ ≫ τ) f).hom.app _

/-- The arrow `(τ ≫ f)_*(G|_U) ⟶ (θ ≫ τ ≫ f)_*(G|_R)` is the restriction of
`spacesDirectImageParallelArrow`. -/
private theorem chartDirectImageParallelArrow_eq_comparison_map :
    chartDirectImageParallelArrow B S hS f hτ hθ' hc rfl G =
      (𝒞 Y).map ((𝒯 (τ ≫ f)).map ((spacesEtaleExtensionRestrictionIso B S hS τ hτ).app G).hom ≫
        spacesDirectImageParallelArrow B S hS τ hτ θ hθ' hc f G ≫
        (𝒯 ((θ ≫ τ) ≫ f)).map
          ((spacesEtaleExtensionRestrictionIso B S hS (θ ≫ τ) hc).app G).inv) := by
  have h : chartDirectImageParallelArrow B S hS f hτ hθ' hc rfl G =
      (smallEtaleDirectImageCompIso B S hS τ f).inv.app _ ≫
        (smallEtaleDirectImage B S hS f).map (restrictionUnitArrow B S hS hτ hθ' hc rfl G) ≫
        (smallEtaleDirectImageCompIso B S hS (θ ≫ τ) f).hom.app _ := rfl
  refine h.trans ((congrArg₂ (· ≫ ·) (smallEtaleDirectImageCompIso_inv_app B S hS τ f _)
    (congrArg₂ (· ≫ ·) (congrArg (smallEtaleDirectImage B S hS f).map
      (restrictionUnitArrow_eq_comparison_map B S hS τ hτ θ hθ' hc G))
        (smallEtaleDirectImageCompIso_hom_app B S hS (θ ≫ τ) f _))).trans ?_)
  exact (map_comp_map_inverse_map_functor_map (𝒞 X).asEquivalence (𝒯 f) (𝒞 Y) _ _ _).trans
    (congrArg (𝒞 Y).map (app_comp_map_comp_app
      (spacesBaseChangePushforwardCompTypeU B S hS τ f).inv
      (spacesBaseChangePushforwardCompTypeU B S hS (θ ≫ τ) f).hom _ _ _))

/-- On sections, `spacesDirectImageParallelArrow` is the restriction along `V ×_Y R ⟶ V ×_Y U`. -/
theorem spacesDirectImageParallelArrow_hom :
    (spacesDirectImageParallelArrow B S hS τ hτ θ hθ' hc f G).hom =
      Functor.whiskerRight (NatTrans.op (postcompBaseChangeCompOverMapNat B S hS τ hτ hc θ rfl f))
        (𝓔 G).obj := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  let W := (spacesBaseChange B S hS f).functor.obj V.unop
  let a := (spacesEtalePostcomp B S hS (θ ≫ τ) hc).map
    ((spacesBaseChangeComp B S hS (θ ≫ τ) f).inv.app V.unop)
  let b := (spacesEtalePostcomp B S hS (θ ≫ τ) hc).map
    ((spacesBaseChangeComp B S hS θ τ).inv.app W)
  let c := (spacesEtalePostcomp B S hS τ hτ).map
    ((spacesEtalePostcompBaseChangeAdjunction B S hS θ hθ').counit.app
      ((spacesBaseChange B S hS τ).functor.obj W))
  let d := (spacesEtalePostcomp B S hS τ hτ).map
    ((spacesBaseChangeComp B S hS τ f).hom.app V.unop)
  exact (map_op_comp_comp (𝓔 G).obj a b c d).trans
    (congrArg (fun m ↦ (𝓔 G).obj.map (Quiver.Hom.op (a ≫ m ≫ d)))
    (postcompBaseChange_counit_comp B S hS τ hτ θ hθ' hc W))

/-- Let `ρ : R ⟶ X` be étale with `θ ≫ τ = ρ`. On sections over `V`, the arrow
`(τ ≫ f)_*(G|_U) ⟶ (ρ ≫ f)_*(G|_R)` is the restriction of sections of `𝓔 G` along
`V ×_Y R ⟶ V ×_Y U`. -/
theorem directImageEtaleRestrictionParallel_eq_chartDirectImageParallelArrow
    {ρ : R ⟶ X} (hρ : IsEtale B S hS ρ.hom) (hθ : θ ≫ τ = ρ) :
    directImageEtaleRestrictionParallel B S hS τ hτ hρ θ hθ f G =
      (chartDirectImageParallelArrow B S hS f hτ hθ' hρ hθ G).hom := by
  subst hθ
  refine Eq.trans ?_ (congrArg (fun z ↦ z.hom)
    (chartDirectImageParallelArrow_eq_comparison_map B S hS τ hτ θ hθ' hρ f G)).symm
  exact congrArg (fun z ↦ (directImageEtaleRestrictionBaseChangeIso B S hS τ hτ f G).hom ≫
      Functor.whiskerLeft (comparisonFunctor B S hS Y).op z ≫
        (directImageEtaleRestrictionBaseChangeIso B S hS (θ ≫ τ) hρ f G).inv)
    (spacesDirectImageParallelArrow_hom B S hS τ hτ θ hθ' hρ f G).symm

end AlgebraicGeometry.Space
