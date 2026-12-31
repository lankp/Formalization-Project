/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoefficientNat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoefficientIso.Unit

/-!
# Restriction and inverse image along composites of open immersions

For open immersions `u` and `b` the isomorphism of the restriction with the inverse image is
compatible with composition: those for `u` and `b` compose to that for `u ≫ b`.  Both sides
correspond to the unit of `(u ≫ b)^* ⊣ (u ≫ b)_*`.

## Main definitions

* `pullbackCompAdjunction`, `restrictCompAdjunction`: the composites of the two adjunctions.

## Main results

* `restrictFunctorIsoPullback_comp`: the compatibility.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.CoefficientNaturality

/-! ### Composites of restriction maps -/

variable {X : Scheme.{u}}

/-- The composite of two restriction maps of a presheaf is a restriction map. -/
theorem thin_map_comp₂ {A : Type*} [Category A] (P : (X.Opens)ᵒᵖ ⥤ A)
    {U V W : (X.Opens)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (h : U ⟶ W) :
    P.map f ≫ P.map g = P.map h :=
  (P.map_comp f g).symm.trans (congrArg P.map (Subsingleton.elim _ _))

/-- The composite of three restriction maps of a presheaf is a restriction map. -/
theorem thin_map_comp₃ {A : Type*} [Category A] (P : (X.Opens)ᵒᵖ ⥤ A)
    {U V W T : (X.Opens)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (k : W ⟶ T) (h : U ⟶ T) :
    (P.map f ≫ P.map g) ≫ P.map k = P.map h :=
  (congrArg (· ≫ P.map k) (thin_map_comp₂ P f g (f ≫ g))).trans
    (thin_map_comp₂ P (f ≫ g) k h)

/-! ### The two composite adjunctions -/

variable {Y Z : Scheme.{u}} (u : Y ⟶ Z) (b : Z ⟶ X)

/-- The composite of the adjunctions `b^* ⊣ b_*` and `u^* ⊣ u_*`. -/
noncomputable def pullbackCompAdjunction :
    Scheme.Modules.pullback b ⋙ Scheme.Modules.pullback u ⊣
      pushforward u ⋙ pushforward b :=
  (pullbackPushforwardAdjunction b).comp (pullbackPushforwardAdjunction u)

variable [IsOpenImmersion u] [IsOpenImmersion b]

/-- The composite of the adjunctions of the restrictions along `b` and `u`. -/
noncomputable def restrictCompAdjunction :
    restrictFunctor b ⋙ restrictFunctor u ⊣ pushforward u ⋙ pushforward b :=
  (restrictAdjunction b).comp (restrictAdjunction u)

/-- The unit of the composite of the restrictions along `b` and `u` is the unit of the restriction
along `u ≫ b`. -/
theorem unit_restrictCompAdjunction_comp_restrictFunctorComp_inv (M : X.Modules) :
    (restrictCompAdjunction u b).unit.app M ≫
        (pushforward u ⋙ pushforward b).map ((restrictFunctorComp u b).inv.app M) =
      (restrictAdjunction (u ≫ b)).unit.app M := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  rw [restrictCompAdjunction, Adjunction.comp_unit_app]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app, Scheme.Modules.restrict_map,
    Functor.comp_map]
  refine Eq.trans ?_ (Scheme.Modules.restrictAdjunction_unit_app_app (u ≫ b) M U).symm
  exact thin_map_comp₃ M.presheaf _ _ _ _

/-- The unit of the restriction along `u` is natural for the comparison along `b`. -/
private theorem unit_comp_map_isoPullback (M : X.Modules) :
    (restrictAdjunction u).unit.app ((restrictFunctor b).obj M) ≫
        (pushforward u).map ((restrictFunctor u).map ((restrictFunctorIsoPullback b).hom.app M)) =
      (restrictFunctorIsoPullback b).hom.app M ≫
        (restrictAdjunction u).unit.app ((Scheme.Modules.pullback b).obj M) :=
  ((restrictAdjunction u).unit.naturality ((restrictFunctorIsoPullback b).hom.app M)).symm

/-- The unit for the composite of the restrictions, followed by the two comparisons, is the unit for
the composite of the inverse images. -/
theorem unit_restrictCompAdjunction_comp_isoPullback (M : X.Modules) :
    (restrictCompAdjunction u b).unit.app M ≫ (pushforward u ⋙ pushforward b).map
        ((restrictFunctor u).map ((restrictFunctorIsoPullback b).hom.app M) ≫
          (restrictFunctorIsoPullback u).hom.app ((Scheme.Modules.pullback b).obj M)) =
      (pullbackCompAdjunction u b).unit.app M := by
  have hnat := congrArg (pushforward b).map (unit_comp_map_isoPullback u b M)
  simp only [Functor.map_comp] at hnat
  rw [restrictCompAdjunction, pullbackCompAdjunction, Adjunction.comp_unit_app,
    Adjunction.comp_unit_app,
    DCAG.CoefficientUnit.unit_pullbackPushforwardAdjunction_app b M,
    DCAG.CoefficientUnit.unit_pullbackPushforwardAdjunction_app u
      ((Scheme.Modules.pullback b).obj M),
    Functor.map_comp, Functor.map_comp]
  simp only [Functor.comp_map, Category.assoc]
  refine congrArg (fun k ↦ (restrictAdjunction b).unit.app M ≫ k) ?_
  rw [← Category.assoc, ← Category.assoc, hnat]

/-! ### Compatibility with composition -/

/-- The composite of the two comparisons corresponds to the unit of `(u ≫ b)^* ⊣ (u ≫ b)_*`. -/
theorem unit_restrictCompAdjunction_comp_isoPullback_comp_pullbackComp (M : X.Modules) :
    (restrictCompAdjunction u b).unit.app M ≫ (pushforward u ⋙ pushforward b).map
        (((restrictFunctor u).map ((restrictFunctorIsoPullback b).hom.app M) ≫
          (restrictFunctorIsoPullback u).hom.app ((Scheme.Modules.pullback b).obj M)) ≫
          (pullbackComp u b).hom.app M) =
      (pullbackPushforwardAdjunction (u ≫ b)).unit.app M := by
  rw [Functor.map_comp, ← Category.assoc,
    unit_restrictCompAdjunction_comp_isoPullback u b M, pullbackCompAdjunction,
    DCAG.AlgebraicGeometry.RelativeCech.unit_comp_app,
    DCAG.AlgebraicGeometry.RelativeCech.pushforward_comp_functor_map]
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (fun k ↦
    (pullbackPushforwardAdjunction (u ≫ b)).unit.app M ≫ k) ?_) (Category.comp_id _)
  exact (((pushforward (u ≫ b)).map_comp _ _).symm.trans
    (congrArg (pushforward (u ≫ b)).map ((pullbackComp u b).inv_hom_id_app M))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The comparison for `u ≫ b` corresponds to the unit of `(u ≫ b)^* ⊣ (u ≫ b)_*`. -/
theorem unit_restrictCompAdjunction_comp_restrictFunctorComp_inv_comp_isoPullback
    (M : X.Modules) :
    (restrictCompAdjunction u b).unit.app M ≫ (pushforward u ⋙ pushforward b).map
        ((restrictFunctorComp u b).inv.app M ≫
          (restrictFunctorIsoPullback (u ≫ b)).hom.app M) =
      (pullbackPushforwardAdjunction (u ≫ b)).unit.app M := by
  rw [Functor.map_comp, ← Category.assoc,
    unit_restrictCompAdjunction_comp_restrictFunctorComp_inv u b M]
  exact (DCAG.CoefficientUnit.unit_pullbackPushforwardAdjunction_app
    (u ≫ b) M).symm

/-- For open immersions `u` and `b`, the comparisons of restriction and inverse image along `u` and
`b` compose to the one along `u ≫ b`. -/
theorem restrictFunctorIsoPullback_comp (M : X.Modules) :
    ((restrictFunctor u).map ((restrictFunctorIsoPullback b).hom.app M) ≫
          (restrictFunctorIsoPullback u).hom.app ((Scheme.Modules.pullback b).obj M)) ≫
        (pullbackComp u b).hom.app M =
      (restrictFunctorComp u b).inv.app M ≫
        (restrictFunctorIsoPullback (u ≫ b)).hom.app M := by
  refine ((restrictCompAdjunction u b).homEquiv M _).injective ?_
  rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply,
    unit_restrictCompAdjunction_comp_isoPullback_comp_pullbackComp u b M,
    unit_restrictCompAdjunction_comp_restrictFunctorComp_inv_comp_isoPullback u b M]

end DCAG.CoefficientNaturality
