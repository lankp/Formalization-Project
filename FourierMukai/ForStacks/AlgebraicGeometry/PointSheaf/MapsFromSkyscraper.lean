/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.PointSheaf.SupportedSections
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.Orlov.SkyscraperUnit
public import StacksFrontier.AlgebraicGeometry.DerivedVarieties.SiblingFunctors.CoherentDecomposition
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.TorAmplitudeStalkwise
public import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic

/-!
# Morphisms from skyscraper sheaves

Let `x` be a closed point of a locally Noetherian scheme `X`. A morphism from a skyscraper sheaf at
`x` to a sheaf of modules `M` is determined by its effect on the stalks at `x`, and every linear map
from a cyclic `𝒪_{X,x}`-module of finite length to the stalk of `M` at `x` comes from a morphism
from the skyscraper sheaf to `M`. The second statement is obtained from a section of `M` supported
at `x`: the image of the morphism `𝒪_X ⟶ M` it defines is a skyscraper sheaf.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.ofGlobalSection`: the morphism `𝒪_X ⟶ M` given by a global
  section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_pointStalk_map_eq_zero`,
  `AlgebraicGeometry.Scheme.Modules.exists_pointStalk_map_eq`: the two statements.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

/-- Let `f : M ⟶ N` be a monomorphism of modules. A linear map from `R ⧸ I` to `N` that sends `1` to
an element of the image of `f` factors through `f`. -/
theorem ModuleCat.exists_comp_eq_of_mono {R : Type u} [CommRing R] {I : Ideal R}
    {M N : ModuleCat.{u} R} (s : ModuleCat.of R (R ⧸ I) ⟶ N) (f : M ⟶ N) [Mono f] (g : M)
    (hg : f g = s.hom (Submodule.Quotient.mk 1)) :
    ∃ s₁ : ModuleCat.of R (R ⧸ I) ⟶ M, s₁ ≫ f = s := by
  have hf := (ModuleCat.mono_iff_injective f).1 inferInstance
  have hI (c : R) (hc : c ∈ I) : c • g = 0 := hf (by
    have h : c • s.hom (Submodule.Quotient.mk 1) = 0 := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hc), map_zero]
    rw [map_zero]
    exact (map_smul f.hom c g).trans ((congr_arg (c • ·) hg).trans h))
  exact ⟨ModuleCat.ofHom (Submodule.liftQ I (LinearMap.toSpanSingleton R M g) hI),
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext_ring
      ((congr_arg f (one_smul _ g)).trans hg)))⟩

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (x : X)

instance : PreservesFiniteLimits (pointStalk X x) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.stalkFunctor X.ringCatSheaf x))

instance : (pointStalk X x).IsLeftAdjoint := (pointAdjunction X x).isLeftAdjoint

instance : (pointSkyscraper X x).IsRightAdjoint := (pointAdjunction X x).isRightAdjoint

instance : PreservesFiniteColimits (pointSkyscraper X x) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.skyscraperFunctor X.ringCatSheaf x))

instance : PreservesFiniteLimits (pointSkyscraper X x) := inferInstance

instance : IsIso (pointAdjunction X x).counit :=
  Stacks.AlgebraicGeometry.DerivedVarieties.Orlov.isIso_stalkSkyscraperAdjunction_counit X x

instance : (pointSkyscraper X x).Full := (pointAdjunction X x).fullyFaithfulROfIsIsoCounit.full

instance : (pointSkyscraper X x).Faithful :=
  (pointAdjunction X x).fullyFaithfulROfIsIsoCounit.faithful

variable {X x}

/-- A sheaf of modules on a scheme is zero if and only if all its stalks are zero. -/
theorem isZero_iff_forall_isZero_pointStalk (M : X.Modules) :
    IsZero M ↔ ∀ y : X, IsZero ((pointStalk X y).obj M) :=
  SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj X.ringCatSheaf M

/-- Let `x` be a closed point. The stalk at a point `y ≠ x` of a skyscraper sheaf at `x`, with value
any `𝒪_{X,x}`-module, is zero. -/
theorem isZero_pointStalk_pointSkyscraper (hx : IsClosed ({x} : Set X)) {y : X} (hy : y ≠ x)
    (N : ModuleCat.{u} (PointRing X x)) :
    IsZero ((pointStalk X y).obj ((pointSkyscraper X x).obj N)) :=
  Stacks.AlgebraicGeometry.DerivedVarieties.Orlov.isZero_stalkFunctor_skyscraperObj_of_ne X x hx hy
    N

/-- The image of `f` has zero stalk at `y` if `f` is zero on the stalks at `y`. -/
theorem isZero_pointStalk_image {P M : X.Modules} (f : P ⟶ M) (y : X)
    (h : (pointStalk X y).map f = 0) : IsZero ((pointStalk X y).obj (Abelian.image f)) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_epi ((pointStalk X y).map (Abelian.factorThruImage f)),
    ← cancel_mono ((pointStalk X y).map (Abelian.image.ι f))]
  simpa [← Functor.map_comp] using h

/-- **A morphism from a skyscraper sheaf at a closed point `x` is zero if it is zero on the stalks
at `x`.** -/
theorem eq_zero_of_pointStalk_map_eq_zero (hx : IsClosed ({x} : Set X))
    {N : ModuleCat.{u} (PointRing X x)} {M : X.Modules} (f : (pointSkyscraper X x).obj N ⟶ M)
    (h : (pointStalk X x).map f = 0) : f = 0 := by
  have hI : IsZero (Abelian.image f) := by
    refine (isZero_iff_forall_isZero_pointStalk _).2 fun y ↦ ?_
    refine isZero_pointStalk_image f y ?_
    by_cases hyx : y = x
    · subst hyx; exact h
    · exact (isZero_pointStalk_pointSkyscraper hx hyx N).eq_of_src _ _
  rw [← Abelian.image.fac f, hI.eq_of_src (Abelian.image.ι f) 0, comp_zero]

/-- The map of stalks induced by a morphism of sheaves of modules sends germs to germs. -/
theorem pointStalk_map_pointGerm {M N : X.Modules} (f : M ⟶ N) (U : X.Opens) (y : X) (hy : y ∈ U)
    (s : M.val.presheaf.obj (op U)) :
    (pointStalk X y).map f (M.pointGerm U y hy s) = N.pointGerm U y hy (f.val.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U y hy
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val) s

/-- A global section `t` of `M`, as a morphism from the structure sheaf. -/
def ofGlobalSection (M : X.Modules) (t : M.val.presheaf.obj (op (⊤ : X.Opens))) :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M :=
  (SheafOfModules.unitHomEquiv M).symm
    ⟨fun _ ↦ M.val.presheaf.map (homOfLE le_top).op t, fun _ ↦
      (ConcreteCategory.congr_hom (M.val.presheaf.map_comp _ _) t).symm⟩

/-- The morphism `𝒪_X ⟶ M` given by a global section `t` of `M` sends a function `a` on `U` to
`a · t|_U`. -/
theorem ofGlobalSection_val_app (M : X.Modules) (t : M.val.presheaf.obj (op (⊤ : X.Opens)))
    (U : X.Opens) (a : Γ(X, U)) :
    (ofGlobalSection M t).val.app (op U) a =
      M.sectionSmul U a (M.val.presheaf.map (homOfLE le_top).op t) := by
  have h₁ : (ofGlobalSection M t).val.app (op U) (1 : Γ(X, U)) =
      M.val.presheaf.map (homOfLE le_top).op t :=
    congr_arg (fun s : M.sections ↦ s.val (op U))
      ((SheafOfModules.unitHomEquiv M).apply_symm_apply _)
  have h₂ := ((ofGlobalSection M t).val.app (op U)).hom.map_smul a (1 : Γ(X, U))
  exact (congr_arg _ (mul_one a).symm).trans (h₂.trans (congr_arg (M.sectionSmul U a) h₁))

/-- On stalks at a point `y` of `U`, the morphism `𝒪_X ⟶ M` given by a global section `t` of `M`
sends the germ `a_y` of a function `a` on `U` to `a_y · t_y`. -/
theorem pointStalk_map_ofGlobalSection_pointGerm (M : X.Modules)
    (t : M.val.presheaf.obj (op (⊤ : X.Opens))) (U : X.Opens) (y : X) (hy : y ∈ U) (a : Γ(X, U)) :
    (pointStalk X y).map (ofGlobalSection M t) (pointGerm _ U y hy a) =
      structureGerm U y hy a • M.pointGerm ⊤ y trivial t :=
  (pointStalk_map_pointGerm (ofGlobalSection M t) U y hy a).trans
    ((congr_arg _ (ofGlobalSection_val_app M t U a)).trans
      ((M.pointGerm_sectionSmul U y hy a _).trans
        (congr_arg (_ • ·) (M.pointGerm_map le_top y hy t))))

/-- Let `φ : P ⟶ M` be a morphism that is zero on the stalks away from the closed point `x`, and `r`
an element of the stalk of `P` at `x`. A linear map from `𝒪_{X,x} ⧸ I` to the stalk of `M` at `x`
that sends `1` to the image of `r` comes from a morphism from the skyscraper sheaf to `M`. The image
of `φ` is supported at `x`, so it is the skyscraper sheaf of its stalk (AxiomMath's
`AlgebraicGeometry.isIso_stalkSkyscraperAdjunction_unit_app`). -/
theorem exists_pointStalk_map_eq_of_forall_map_eq_zero (hx : IsClosed ({x} : Set X))
    {P M : X.Modules} (φ : P ⟶ M) (hφ : ∀ y : X, y ≠ x → (pointStalk X y).map φ = 0)
    (I : Ideal (PointRing X x)) (r : (pointStalk X x).obj P)
    (s : ModuleCat.of (PointRing X x) (PointRing X x ⧸ I) ⟶ (pointStalk X x).obj M)
    (hr : (pointStalk X x).map φ r = s.hom (Submodule.Quotient.mk 1)) :
    ∃ s' : (pointSkyscraper X x).obj (ModuleCat.of (PointRing X x) (PointRing X x ⧸ I)) ⟶ M,
      (pointStalk X x).map s' = (pointAdjunction X x).counit.app _ ≫ s := by
  have : IsIso ((pointAdjunction X x).unit.app (Abelian.image φ)) :=
    isIso_stalkSkyscraperAdjunction_unit_app x hx _ fun y hy ↦ by_contra fun h ↦
      (notMem_supp_iff_isZero_stalk _ y).2 (isZero_pointStalk_image φ y (hφ y h)) hy
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ModuleCat.of (PointRing X x) (PointRing X x ⧸ I) ⟶
      (pointStalk X x).obj (Abelian.image φ), s₁ ≫ (pointStalk X x).map (Abelian.image.ι φ) = s :=
    ModuleCat.exists_comp_eq_of_mono s ((pointStalk X x).map (Abelian.image.ι φ))
      ((pointStalk X x).map (Abelian.factorThruImage φ) r) (by
        rw [← hr]
        exact ConcreteCategory.congr_hom (((pointStalk X x).map_comp _ _).symm.trans
          (congr_arg _ (Abelian.image.fac φ))) r)
  refine ⟨(pointSkyscraper X x).map s₁ ≫ inv ((pointAdjunction X x).unit.app _) ≫
    Abelian.image.ι φ, ?_⟩
  have hinv : (pointStalk X x).map (inv ((pointAdjunction X x).unit.app (Abelian.image φ))) =
      (pointAdjunction X x).counit.app _ := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_hom_inv_id ((pointAdjunction X x).left_triangle_components _)
  rw [Functor.map_comp, Functor.map_comp, hinv, ← hs₁]
  exact (pointAdjunction X x).counit.naturality_assoc s₁ _

/-- **Every linear map from a cyclic module of finite length to the stalk of `M` at a closed point
`x` comes from a morphism from the skyscraper sheaf to `M`.** -/
theorem exists_pointStalk_map_eq [IsLocallyNoetherian X] (hx : IsClosed ({x} : Set X))
    (M : X.Modules) (I : Ideal (PointRing X x)) (n : ℕ)
    (hI : IsLocalRing.maximalIdeal (PointRing X x) ^ n ≤ I)
    (s : ModuleCat.of (PointRing X x) (PointRing X x ⧸ I) ⟶ (pointStalk X x).obj M) :
    ∃ s' : (pointSkyscraper X x).obj (ModuleCat.of (PointRing X x) (PointRing X x ⧸ I)) ⟶ M,
      (pointStalk X x).map s' = (pointAdjunction X x).counit.app _ ≫ s := by
  obtain ⟨t, ht, ht'⟩ := M.exists_section_germ_eq_of_pow_smul_eq_zero hx n
    (s.hom (Submodule.Quotient.mk 1)) fun r hr ↦ by
      rw [← _root_.map_smul, ← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hI hr), _root_.map_zero]
  refine exists_pointStalk_map_eq_of_forall_map_eq_zero hx (ofGlobalSection M t)
    (fun y hy ↦ ?_) I (pointGerm _ ⊤ x trivial (1 : Γ(X, ⊤))) s ?_
  · refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    obtain ⟨U, hyU, a, rfl⟩ := exists_pointGerm_eq y _ r
    refine (pointStalk_map_ofGlobalSection_pointGerm M t U y hyU a).trans ?_
    rw [ht' y hy, smul_zero]
    rfl
  · refine (pointStalk_map_ofGlobalSection_pointGerm M t ⊤ x trivial 1).trans ?_
    rw [map_one, one_smul, ht]

end AlgebraicGeometry.Scheme.Modules
