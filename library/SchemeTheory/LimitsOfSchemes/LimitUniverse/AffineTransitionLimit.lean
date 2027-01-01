/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitUniverse/AffineTransitionLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Filtered.FinallySmall

/-!
# Cofiltered limits of schemes with affine transitions at an independent index universe

The results of `Mathlib.AlgebraicGeometry.AffineTransitionLimit` for an index category in any
universe that is initially small.

## Main results

* `AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit_of_initiallySmall`: if the limit is affine,
  so is some stage.
* `AlgebraicGeometry.exists_preimage_eq_of_initiallySmall`: a quasi-compact open of the limit comes
  from a stage.
* `AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall`:
  a morphism from the limit to a scheme locally of finite presentation factors through a stage.
-/

@[expose] public section

universe w v uI u

open CategoryTheory Limits CategoryTheory.InitiallySmall

namespace AlgebraicGeometry

variable {I : Type uI} [Category.{v} I] {S X : Scheme.{u}}
  (D : I ⥤ Scheme.{u}) (c : Cone D)

section

variable [IsCofiltered I] [LocallySmall.{u} I] [InitiallySmall.{u} I]

/-! ### Transport of the diagram along the small cofiltered model -/

/-- A limit cone over `D` restricts to a limit cone over the reindexed diagram. -/
private noncomputable def isLimitWhiskerFromCofilteredInitialModel {D : I ⥤ Scheme.{u}}
    (c : Cone D) (hc : IsLimit c) : IsLimit (c.whisker (fromCofilteredInitialModel.{u} I)) :=
  (Functor.Initial.isLimitWhiskerEquiv (fromCofilteredInitialModel.{u} I) c).symm hc

/-- The transition maps of the reindexed diagram are affine. -/
private theorem isAffineHom_map_fromCofilteredInitialModel
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] :
    ∀ {a b : CofilteredInitialModel.{u} I} (g : a ⟶ b),
      IsAffineHom ((fromCofilteredInitialModel.{u} I ⋙ D).map g) := by
  intros; dsimp; infer_instance

/-- The objects of the reindexed diagram are compact. -/
private theorem compactSpace_obj_fromCofilteredInitialModel [∀ i, CompactSpace (D.obj i)] :
    ∀ a, CompactSpace ((fromCofilteredInitialModel.{u} I ⋙ D).obj a) := by
  intro a; dsimp; infer_instance

/-- The objects of the reindexed diagram are quasi-separated. -/
private theorem quasiSeparatedSpace_obj_fromCofilteredInitialModel
    [∀ i, QuasiSeparatedSpace (D.obj i)] :
    ∀ a, QuasiSeparatedSpace ((fromCofilteredInitialModel.{u} I ⋙ D).obj a) := by
  intro a; dsimp; infer_instance

/-- Mathlib's `AlgebraicGeometry.Scheme.compactSpace_of_isLimit` with the index universes
independent of the scheme universe. -/
theorem Scheme.compactSpace_of_isLimit_of_initiallySmall (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] [∀ i, CompactSpace (D.obj i)] :
    CompactSpace c.pt := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  have h₃ := compactSpace_obj_fromCofilteredInitialModel D
  exact Scheme.compactSpace_of_isLimit _ _
    (isLimitWhiskerFromCofilteredInitialModel c hc)

/-- Mathlib's `AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit` (Stacks 01Z6) with the index
universes independent of the scheme universe. -/
theorem Scheme.exists_isAffine_of_isLimit_of_initiallySmall (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] [IsAffine c.pt] :
    ∃ i, IsAffine (D.obj i) := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  have h₃ := compactSpace_obj_fromCofilteredInitialModel D
  have h₄ := quasiSeparatedSpace_obj_fromCofilteredInitialModel D
  have h₅ : IsAffine (Cone.whisker (fromCofilteredInitialModel.{u} I) c).pt :=
    inferInstanceAs (IsAffine c.pt)
  obtain ⟨a, ha⟩ := Scheme.exists_isAffine_of_isLimit _ _
    (isLimitWhiskerFromCofilteredInitialModel c hc)
  exact ⟨_, ha⟩

/-- Mathlib's `AlgebraicGeometry.exists_preimage_eq` (Stacks 01Z4 (1)) with the index universes
independent of the scheme universe. -/
@[stacks 01Z4 "(1)"]
theorem exists_preimage_eq_of_initiallySmall (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (U : c.pt.Opens) (hU : IsCompact (U : Set c.pt)) :
    ∃ (i : I) (V : (D.obj i).Opens), IsCompact (V : Set (D.obj i)) ∧ c.π.app i ⁻¹ᵁ V = U := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  obtain ⟨a, V, hV, hVU⟩ := exists_preimage_eq _ _
    (isLimitWhiskerFromCofilteredInitialModel c hc) U hU
  exact ⟨_, V, hV, hVU⟩

/-- Mathlib's `AlgebraicGeometry.exists_appTop_π_eq_of_isLimit` with the index universes independent
of the scheme universe. -/
theorem exists_appTop_π_eq_of_isLimit_of_initiallySmall (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] (s : Γ(c.pt, ⊤)) :
    ∃ (i : I) (t : Γ(D.obj i, ⊤)), s = (c.π.app i).appTop t := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  have h₃ := compactSpace_obj_fromCofilteredInitialModel D
  have h₄ := quasiSeparatedSpace_obj_fromCofilteredInitialModel D
  obtain ⟨a, t, ht⟩ := exists_appTop_π_eq_of_isLimit _ _
    (isLimitWhiskerFromCofilteredInitialModel c hc) s
  exact ⟨_, t, ht⟩

/-! ### Opens and sections of a stage -/

/-- Mathlib's `AlgebraicGeometry.exists_app_map_eq_map_of_isLimit` with the index universes
independent of the scheme universe. -/
theorem exists_app_map_eq_map_of_isLimit_of_initiallySmall (hc : IsLimit c)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    {i : I} {U : (D.obj i).Opens} (hU : IsCompact (U : Set (D.obj i))) (s s' : Γ(D.obj i, U))
    (hs : (c.π.app i).app U s = (c.π.app i).app U s') :
    ∃ (j : I) (fji : j ⟶ i), (D.map fji).app U s = (D.map fji).app U s' := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  obtain ⟨b, h, hb⟩ := exists_app_map_eq_map_of_isLimit
    (fromCofilteredInitialModel.{u} I ⋙ D) _
    (isLimitWhiskerFromCofilteredInitialModel c hc)
    (i := Functor.Initial.lift (fromCofilteredInitialModel.{u} I) i)
    (U := D.map (Functor.Initial.homToLift (fromCofilteredInitialModel.{u} I) i) ⁻¹ᵁ U)
    (QuasiCompact.isCompact_preimage _ U.isOpen hU)
    ((D.map (Functor.Initial.homToLift (fromCofilteredInitialModel.{u} I) i)).app U s)
    ((D.map (Functor.Initial.homToLift (fromCofilteredInitialModel.{u} I) i)).app U s')
    (by simp only [Cone.whisker_π, Functor.whiskerLeft_app]
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Scheme.Hom.comp_app]
        exact Eq.mpr (congrArg (fun φ : c.pt ⟶ D.obj i ↦
          (Scheme.Hom.app φ U) s = (Scheme.Hom.app φ U) s')
          (c.w (Functor.Initial.homToLift (fromCofilteredInitialModel.{u} I) i))) hs)
  refine ⟨_, (fromCofilteredInitialModel.{u} I).map h ≫
    Functor.Initial.homToLift (fromCofilteredInitialModel.{u} I) i, ?_⟩
  rw [Functor.map_comp, Scheme.Hom.comp_app]
  exact hb

/-! ### Diagrams over a base scheme -/

/-- Mathlib's `AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` with
the index universes independent of the scheme universe. -/
theorem Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall
    (τ : D ⟶ (Functor.const I).obj S) (f : X ⟶ S) (hc : IsLimit c)
    [LocallyOfFinitePresentation f] [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (a : c.pt ⟶ X) (ha : c.π ≫ τ = (Functor.const I).map (a ≫ f)) :
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = τ.app i := by
  have h₁ := @isAffineHom_map_fromCofilteredInitialModel _ _ D _ _ _ _
  have h₃ := compactSpace_obj_fromCofilteredInitialModel D
  have h₄ := quasiSeparatedSpace_obj_fromCofilteredInitialModel D
  obtain ⟨b, g, hg₁, hg₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (fromCofilteredInitialModel.{u} I ⋙ D)
    ({ app x := τ.app ((fromCofilteredInitialModel.{u} I).obj x),
       naturality := fun x y g ↦ τ.naturality _ })
    f _ (isLimitWhiskerFromCofilteredInitialModel c hc)
    a (by ext x; exact NatTrans.congr_app ha ((fromCofilteredInitialModel.{u} I).obj x))
  exact ⟨_, g, hg₁, hg₂⟩

end

end AlgebraicGeometry
