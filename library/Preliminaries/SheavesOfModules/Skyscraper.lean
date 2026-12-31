/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Skyscraper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Colimits

/-!
# Skyscraper sheaves of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.skyscraperObj`: the skyscraper sheaf of modules at `x` with
  value `M`: `M` on the open sets that contain `x`, and zero on the others.
* `AlgebraicGeometry.SheafOfModules.skyscraperFunctor`: the direct image of modules along the
  inclusion of a point.
* `AlgebraicGeometry.SheafOfModules.skyscraperStalkIso`: the isomorphism `skyscraperStalkEquiv`,
  natural in `M`.
* `AlgebraicGeometry.SheafOfModules.skyscraperEvalIso`: the sections over an open set that contains
  `x` of the skyscraper sheaf with value `M` are `M`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isZero_skyscraperEval`: the sections over an open set that does
  not contain `x` of a skyscraper sheaf are zero.
* `AlgebraicGeometry.SheafOfModules.skyscraperFunctor_preservesFiniteLimits`: the functor of the
  skyscraper sheaf preserves finite limits.
* `AlgebraicGeometry.SheafOfModules.skyscraperFunctor_preservesFiniteColimits`: the functor of the
  skyscraper sheaf preserves finite colimits.

## References

* [Stacks Project, Tag 009A](https://stacks.math.columbia.edu/tag/009A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

section Construction

variable (M : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))

/-- The presheaf of groups with value the functions from `x ∈ U` to `M` on `U`. -/
def skyscraperAb : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (PLift (x ∈ U.unop) → M)
  map {_ _} i := AddCommGrpCat.ofHom
    { toFun := fun s h ↦ s ⟨leOfHom i.unop h.down⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- The restriction maps of `skyscraperAb`. -/
@[simp]
theorem skyscraperAb_map_apply {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (s : PLift (x ∈ U.unop) → M) (h : PLift (x ∈ V.unop)) :
    ((skyscraperAb O x M).map i).hom s h = s ⟨leOfHom i.unop h.down⟩ :=
  rfl

/-- The homomorphism from `𝒪(U)` to the functions from `x ∈ U` to `𝒪_x`. -/
def skyscraperGerm (U : (Opens X)ᵒᵖ) :
    O.obj.obj U →+* (PLift (x ∈ U.unop) →
      TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) where
  toFun r := fun h ↦
    (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x h.down).hom r
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

/-- The structure of `𝒪(U)`-module on the sections of `skyscraperAb`. -/
@[instance_reducible]
def skyscraperModule (U : (Opens X)ᵒᵖ) :
    Module (O.obj.obj U) ((skyscraperAb O x M).obj U) :=
  Module.compHom (PLift (x ∈ U.unop) → M) (skyscraperGerm O x U)

attribute [local instance] skyscraperModule

/-- A section of `𝒪` acts on the sections of `skyscraperAb` through its germ at `x`. -/
theorem skyscraperModule_smul_apply (U : (Opens X)ᵒᵖ) (r : O.obj.obj U)
    (s : (skyscraperAb O x M).obj U) (h : PLift (x ∈ U.unop)) :
    (r • s) h =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x h.down).hom r • s h :=
  rfl

/-- The skyscraper presheaf of modules at `x` with value `M`. -/
def skyscraperVal : PresheafOfModules.{u} O.obj :=
  PresheafOfModules.ofPresheaf (skyscraperAb O x M) (fun {_U _V} i r s ↦ funext fun h ↦
    congrArg
      (fun t : TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x ↦
        t • s ⟨leOfHom i.unop h.down⟩)
      (TopCat.Presheaf.germ_res_apply O.obj i.unop x h.down r).symm)

/-- The presheaf `skyscraperAb` is a sheaf. -/
theorem isSheaf_skyscraperAb :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) (skyscraperAb O x M) := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (skyscraperAb O x M)).mpr ?_
  intro ι U sf hsf
  have key : ∀ (i j : ι) (hi : x ∈ U i) (hj : x ∈ U j), sf i ⟨hi⟩ = sf j ⟨hj⟩ :=
    fun i j hi hj ↦ congrFun (hsf i j) ⟨⟨hi, hj⟩⟩
  refine ⟨fun h ↦ sf _
    ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩, fun i ↦ funext fun h ↦ key _ i _ h.down, ?_⟩
  exact fun t ht ↦ funext fun h ↦ congrFun (ht _)
    ⟨(Opens.mem_iSup.mp h.down).choose_spec⟩

/-- The skyscraper sheaf of modules at `x` with value `M`: `M` on the open sets that contain `x`,
and zero on the others. -/
def skyscraperObj : _root_.SheafOfModules.{u} O where
  val := skyscraperVal O x M
  isSheaf := isSheaf_skyscraperAb O x M

end Construction

section Functor

attribute [local instance] skyscraperModule

variable {M N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x)}

/-- The morphism of presheaves `skyscraperAb` of a linear map. -/
def skyscraperAbMap (f : M ⟶ N) : skyscraperAb O x M ⟶ skyscraperAb O x N where
  app _ := AddCommGrpCat.ofHom
    { toFun := fun s h ↦ f.hom (s h)
      map_zero' := funext fun _ ↦ map_zero f.hom
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add f.hom _ _ }
  naturality := by
    intros
    rfl

/-- The morphism of skyscraper sheaves of a linear map. -/
def skyscraperMap (f : M ⟶ N) : skyscraperObj O x M ⟶ skyscraperObj O x N where
  val := PresheafOfModules.homMk (skyscraperAbMap O x f)
    (fun _ _ _ ↦ funext fun _ ↦ map_smul f.hom _ _)

/-- The direct image of modules along the inclusion of a point. -/
def skyscraperFunctor :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) ⥤
      _root_.SheafOfModules.{u} O where
  obj M := skyscraperObj O x M
  map f := skyscraperMap O x f
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

end Functor

section Stalk

attribute [local instance] skyscraperModule

variable (M : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))

/-- The germ at `x` of a constant section does not depend on the open set. -/
theorem germ_skyscraper_const (U : Opens X) (hxU : x ∈ U) (m : M) :
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        (skyscraperVal O x M).presheaf U x hxU).hom (fun _ ↦ m) =
      (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        (skyscraperVal O x M).presheaf ⊤ x trivial).hom (fun _ ↦ m) :=
  TopCat.Presheaf.germ_res_apply (skyscraperVal O x M).presheaf (homOfLE le_top) x hxU
    (fun _ ↦ m)

/-- The homomorphism from `M` to the stalk at `x` of its skyscraper sheaf. -/
def toSkyscraperStalk : M ⟶ stalkObj O x (skyscraperObj O x M) :=
  ModuleCat.ofHom
    { toFun := fun m ↦ (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
        (skyscraperVal O x M).presheaf ⊤ x trivial).hom (fun _ ↦ m)
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun r m ↦ by
        obtain ⟨U, hxU, r', hr'⟩ := TopCat.Presheaf.exists_germ_eq O.obj r
        have hconst : (r' • (show (skyscraperVal O x M).obj (op U) from fun _ ↦ m)) =
            (fun _ ↦ r • m) :=
          funext fun _ ↦ congrArg (fun t ↦ t • m) hr'
        calc (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf ⊤ x trivial).hom (fun _ ↦ r • m)
            = (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf U x hxU).hom (fun _ ↦ r • m) :=
              (germ_skyscraper_const O x M U hxU (r • m)).symm
          _ = (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf U x hxU).hom
              (r' • (show (skyscraperVal O x M).obj (op U) from fun _ ↦ m)) :=
              congrArg _ hconst.symm
          _ = (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U x hxU).hom r' •
              (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf U x hxU).hom (fun _ ↦ m) :=
              germ_hom_smul O x (skyscraperVal O x M) U hxU r' _
          _ = r • (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf U x hxU).hom (fun _ ↦ m) :=
              congrArg (fun t ↦ t • _) hr'
          _ = r • (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (X := X)
                (skyscraperVal O x M).presheaf ⊤ x trivial).hom (fun _ ↦ m) :=
              congrArg (fun t ↦ r • t) (germ_skyscraper_const O x M U hxU m) }

/-- The homomorphism `toSkyscraperStalk` is injective. -/
theorem toSkyscraperStalk_injective : Function.Injective (toSkyscraperStalk O x M).hom := by
  intro m₁ m₂ hm
  obtain ⟨W, hxW, iU, iV, e⟩ :=
    TopCat.Presheaf.germ_eq (U := ⊤) (V := ⊤) (skyscraperVal O x M).presheaf x trivial trivial
      (fun _ ↦ m₁) (fun _ ↦ m₂) hm
  exact congrFun e ⟨hxW⟩

/-- The homomorphism `toSkyscraperStalk` is surjective. -/
theorem toSkyscraperStalk_surjective : Function.Surjective (toSkyscraperStalk O x M).hom := by
  intro t
  obtain ⟨U, hxU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (skyscraperVal O x M).presheaf t
  exact ⟨s ⟨hxU⟩, (germ_skyscraper_const O x M U hxU (s ⟨hxU⟩)).symm⟩

/-- The stalk at `x` of the skyscraper sheaf at `x` with value `M` is `M`. -/
def skyscraperStalkEquiv : M ≃ₗ[TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x]
    stalkObj O x (skyscraperObj O x M) :=
  LinearEquiv.ofBijective (toSkyscraperStalk O x M).hom
    ⟨toSkyscraperStalk_injective O x M, toSkyscraperStalk_surjective O x M⟩

/-- The isomorphism `skyscraperStalkEquiv` in the category of `𝒪_x`-modules. -/
def skyscraperStalkIsoObj : stalkObj O x (skyscraperObj O x M) ≅ M where
  hom := ModuleCat.ofHom (skyscraperStalkEquiv O x M).symm.toLinearMap
  inv := toSkyscraperStalk O x M
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun t ↦
    (skyscraperStalkEquiv O x M).apply_symm_apply t)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦
    (skyscraperStalkEquiv O x M).symm_apply_apply m)

/-- The isomorphism `skyscraperStalkEquiv`, natural in `M`. -/
def skyscraperStalkIso : skyscraperFunctor O x ⋙ stalkFunctor O x ≅ 𝟭 _ :=
  (NatIso.ofComponents (fun M ↦ (skyscraperStalkIsoObj O x M).symm) (fun {M N} f ↦ by
    ext m
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) ⊤ x trivial
      ((PresheafOfModules.toPresheaf O.obj).map (skyscraperMap O x f).val) (fun _ ↦ m)).symm)).symm

end Stalk

section Exactness

attribute [local instance] skyscraperModule

/-- The functor of the sections over `U` of the skyscraper sheaf. -/
def skyscraperEval (U : (Opens X)ᵒᵖ) :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x) ⥤
      ModuleCat.{u} (O.obj.obj U) :=
  skyscraperFunctor O x ⋙ _root_.SheafOfModules.forget O ⋙
    PresheafOfModules.evaluation O.obj U

/-- The sections over an open set that contains `x` of the skyscraper sheaf with value `M` are `M`.
-/
def skyscraperEvalIso (U : (Opens X)ᵒᵖ) (hxU : x ∈ U.unop) :
    skyscraperEval O x U ≅ ModuleCat.restrictScalars
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x hxU).hom :=
  NatIso.ofComponents
    (fun M ↦ LinearEquiv.toModuleIso
      (X₁ := (skyscraperEval O x U).obj M)
      (X₂ := (ModuleCat.restrictScalars
        (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x hxU).hom).obj M)
      (g₁ := ModuleCat.isAddCommGroup _) (m₁ := ModuleCat.isModule _)
      (g₂ := ModuleCat.isAddCommGroup _) (m₂ := ModuleCat.isModule _)
      { toFun := fun s ↦ s ⟨hxU⟩
        invFun := fun m _ ↦ m
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    (fun _ ↦ rfl)

/-- The sections over an open set that does not contain `x` of a skyscraper sheaf are zero. -/
theorem isZero_skyscraperEval (U : (Opens X)ᵒᵖ) (hxU : x ∉ U.unop) :
    IsZero (skyscraperEval O x U) := by
  rw [IsZero.iff_id_eq_zero]
  ext M s
  exact funext fun h ↦ absurd h.down hxU

/-- The functor `skyscraperEval` preserves finite limits. -/
instance skyscraperEval_preservesFiniteLimits (U : (Opens X)ᵒᵖ) :
    PreservesFiniteLimits (skyscraperEval O x U) := by
  by_cases hxU : x ∈ U.unop
  · have : PreservesFiniteLimits (ModuleCat.restrictScalars.{u}
        (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x hxU).hom) :=
      ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
    exact preservesFiniteLimits_of_natIso (skyscraperEvalIso O x U hxU).symm
  · have : PreservesLimitsOfSize.{0, 0} (skyscraperEval O x U) :=
      Functor.preservesLimitsOfSize_of_isZero _ (isZero_skyscraperEval O x U hxU)
    exact ⟨fun _ _ _ ↦ inferInstance⟩

/-- The functor `skyscraperEval` preserves finite colimits. -/
instance skyscraperEval_preservesFiniteColimits (U : (Opens X)ᵒᵖ) :
    PreservesFiniteColimits (skyscraperEval O x U) := by
  by_cases hxU : x ∈ U.unop
  · have : PreservesFiniteColimits (ModuleCat.restrictScalars.{u}
        (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X) O.obj U.unop x hxU).hom) :=
      ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
    exact preservesFiniteColimits_of_natIso (skyscraperEvalIso O x U hxU).symm
  · have : PreservesColimitsOfSize.{0, 0} (skyscraperEval O x U) :=
      Functor.preservesColimitsOfSize_of_isZero _ (isZero_skyscraperEval O x U hxU)
    exact ⟨fun _ _ _ ↦ inferInstance⟩

/-- The functor of the skyscraper presheaf preserves finite limits. -/
instance skyscraperForget_preservesFiniteLimits :
    PreservesFiniteLimits (skyscraperFunctor O x ⋙ _root_.SheafOfModules.forget O) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun {_c} hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _
      (fun U ↦ isLimitOfPreserves (skyscraperEval O x U) hc)⟩⟩⟩⟩

/-- The functor of the skyscraper presheaf preserves finite colimits. -/
instance skyscraperForget_preservesFiniteColimits :
    PreservesFiniteColimits (skyscraperFunctor O x ⋙ _root_.SheafOfModules.forget O) :=
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun {_c} hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
      (fun U ↦ isColimitOfPreserves (skyscraperEval O x U) hc)⟩⟩⟩⟩

/-- The functor of the skyscraper sheaf preserves finite limits. -/
instance skyscraperFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (skyscraperFunctor O x) :=
  preservesFiniteLimits_of_reflects_of_preserves (skyscraperFunctor O x)
    (_root_.SheafOfModules.forget O)

/-- The functor of the skyscraper sheaf preserves finite colimits. -/
instance skyscraperFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (skyscraperFunctor O x) :=
  preservesFiniteColimits_of_reflects_of_preserves (skyscraperFunctor O x)
    (_root_.SheafOfModules.forget O)

/-- The functor of the skyscraper sheaf is additive. -/
instance skyscraperFunctor_additive : (skyscraperFunctor O x).Additive where
  map_add := by
    intros
    ext
    rfl

end Exactness

end AlgebraicGeometry.SheafOfModules

end

end
