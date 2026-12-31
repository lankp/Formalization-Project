/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange

/-!
# The cocycle identity of derived inverse images in the locally small derived category

The two isomorphisms from `Lh^* ⋙ Lg^* ⋙ Lf^*` to `L(f ≫ g ≫ h)^*` agree. This is known in the
standard derived categories and follows for those with morphisms in `Type u` by the equivalence
between them.

## Main results

* `DCAG.DerivedModel.derivedPullbackCompIsoCanonical_assoc_app_locallySmall`: the cocycle identity.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u

namespace DCAG.DerivedModel

/-- The derived category with morphisms in the universe `u`. -/
local notation "small" => DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

/-- The standard derived category. -/
local notation "std" => HasDerivedCategory.standard _

/-- Two natural transformations are equal if they agree on the image of an equivalence. -/
theorem natTrans_ext_of_equivalence {C D E : Type*} [Category C] [Category D] [Category E]
    (e : C ≌ D) {F G : D ⥤ E} (α β : F ⟶ G) (h : ∀ K : C, α.app (e.functor.obj K) =
      β.app (e.functor.obj K)) : α = β := by
  ext M
  have hα := α.naturality ((e.counitIso.app M).inv)
  have hβ := β.naturality ((e.counitIso.app M).inv)
  simp only [Functor.id_obj, Functor.comp_obj] at hα hβ
  rw [← cancel_mono (G.map (e.counitIso.app M).inv), ← hα, ← hβ, h]

/-- The diagram chase for the cocycle identity, for morphisms of any category. -/
private theorem assoc_chase {C : Type*} [Category C] {Oa Ob Oc Od Oe Of Og Oh Oi Oj Ok Ol : C}
    {x₁ : Oa ⟶ Ob} {x₂ : Ob ⟶ Oc} {y₁ : Oa ⟶ Oh} {y₂ : Oh ⟶ Oc} {m : Oc ⟶ Od}
    {p : Ob ⟶ Oe} {q : Oe ⟶ Of} {s₁ : Of ⟶ Od} {u : Oa ⟶ Og} {v : Og ⟶ Oe} {w : Og ⟶ Oi}
    {z : Oi ⟶ Oj} {t : Oj ⟶ Of} {r : Oj ⟶ Ok} {s₃ : Ok ⟶ Od} {k : Oh ⟶ Ol} {z' : Ol ⟶ Ok}
    {ℓ : Oi ⟶ Ol}
    (c₁ : x₂ ≫ m = p ≫ q ≫ s₁) (n₁ : x₁ ≫ p = u ≫ v) (c₂ : v ≫ q = w ≫ z ≫ t)
    (hstd : t ≫ s₁ = r ≫ s₃) (c₃ : y₂ ≫ m = k ≫ z' ≫ s₃) (c₄ : y₁ ≫ k = u ≫ w ≫ ℓ)
    (n₂ : ℓ ≫ z' = z ≫ r) :
    x₁ ≫ x₂ ≫ m = y₁ ≫ y₂ ≫ m := by
  rw [c₁, reassoc_of% n₁, reassoc_of% c₂, hstd, c₃, reassoc_of% c₄, reassoc_of% n₂]

variable {X Y Z W : RingedSpace.{u, u}}

/-- The two isomorphisms from `Lh^* ⋙ Lg^* ⋙ Lf^*` to `L(f ≫ g ≫ h)^*` agree on the image of the
standard derived category. -/
private theorem derivedPullbackCompIsoCanonical_assoc_app_model (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (K : @DerivedCategory _ _ _ (HasDerivedCategory.standard
      (SheafOfModules.{u} (structureSheafRing W)))) :
    (@derivedPullbackCompIsoCanonical _ _ _ f g small small small).hom.app
          ((@derivedPullback _ _ h small small inferInstance).obj
            ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K)) ≫
      (@derivedPullbackCompIsoCanonical _ _ _ (f ≫ g) h small small small).hom.app
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K) =
    (@derivedPullback _ _ f small small inferInstance).map
        ((@derivedPullbackCompIsoCanonical _ _ _ g h small small small).hom.app
          ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K)) ≫
      (@derivedPullbackCompIsoCanonical _ _ _ f (g ≫ h) small small small).hom.app
        ((DCAG.Injectives.grothendieckModelEquiv _).functor.obj K) := by
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing X)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Z)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing W)) := small
  let E := DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing W))
  let EX := DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing X))
  refine (cancel_mono ((derivedPullbackModelIso ((f ≫ g) ≫ h)).inv.app K)).1 ?_
  simp only [Category.assoc]
  have c₁ := derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso (f ≫ g) h K
  have c₂ := derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso f g
    ((@derivedPullback _ _ h std std inferInstance).obj K)
  have c₃ : (derivedPullbackCompIsoCanonical f (g ≫ h)).hom.app (E.functor.obj K) ≫
      (derivedPullbackModelIso ((f ≫ g) ≫ h)).inv.app K = _ :=
    derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso f (g ≫ h) K
  have c₄ := derivedPullbackCompIsoCanonical_comp_derivedPullbackModelIso g h K
  have hstd :=
    DCAG.Cohomology.DerivedPushforwardAssociativity.derivedPullbackCompIsoCanonical_assoc_app
      f g h K
  have n₁ := (derivedPullbackCompIsoCanonical f g).hom.naturality
    ((derivedPullbackModelIso h).inv.app K)
  have n₂ := (derivedPullbackModelIso f).inv.naturality
    ((@derivedPullbackCompIsoCanonical _ _ _ g h std std std).hom.app K)
  simp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂
  have c₄' := ((derivedPullback f).map_comp _ _).symm.trans
    ((congrArg (derivedPullback f).map c₄).trans (((derivedPullback f).map_comp _ _).trans
      (congrArg ((derivedPullback f).map _ ≫ ·) ((derivedPullback f).map_comp _ _))))
  have hstd' := (EX.functor.map_comp _ _).symm.trans
    ((congrArg EX.functor.map hstd).trans (EX.functor.map_comp _ _))
  exact (assoc_chase c₁ n₁.symm c₂ hstd' c₃ c₄' n₂).trans (Category.assoc _ _ _).symm

/-- The two isomorphisms from `Lh^* ⋙ Lg^* ⋙ Lf^*` to `L(f ≫ g ≫ h)^*` agree in the derived
categories with morphisms in `Type u`. -/
theorem derivedPullbackCompIsoCanonical_assoc_app_locallySmall (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W)
    (M : @DerivedCategory _ _ _ (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (structureSheafRing W)))) :
    (@derivedPullbackCompIsoCanonical _ _ _ f g small small small).hom.app
          ((@derivedPullback _ _ h small small inferInstance).obj M) ≫
      (@derivedPullbackCompIsoCanonical _ _ _ (f ≫ g) h small small small).hom.app M =
    (@derivedPullback _ _ f small small inferInstance).map
        ((@derivedPullbackCompIsoCanonical _ _ _ g h small small small).hom.app M) ≫
      (@derivedPullbackCompIsoCanonical _ _ _ f (g ≫ h) small small small).hom.app M := by
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing X)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Z)) := small
  let : HasDerivedCategory (SheafOfModules.{u} (structureSheafRing W)) := small
  let α : derivedPullback h ⋙ derivedPullback g ⋙ derivedPullback f ⟶
      derivedPullback ((f ≫ g) ≫ h) :=
    Functor.whiskerLeft (derivedPullback h) (derivedPullbackCompIsoCanonical f g).hom ≫
      (derivedPullbackCompIsoCanonical (f ≫ g) h).hom
  let β : derivedPullback h ⋙ derivedPullback g ⋙ derivedPullback f ⟶
      derivedPullback ((f ≫ g) ≫ h) :=
    Functor.whiskerRight (derivedPullbackCompIsoCanonical g h).hom (derivedPullback f) ≫
      (derivedPullbackCompIsoCanonical f (g ≫ h)).hom
  have hαβ : α = β := natTrans_ext_of_equivalence (DCAG.Injectives.grothendieckModelEquiv _) α β
    (derivedPullbackCompIsoCanonical_assoc_app_model f g h)
  exact congr_app hαβ M

end DCAG.DerivedModel
