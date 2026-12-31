/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso

/-!
# The pullback of presheaves of modules is a monoidal functor

Let `φ : S ⟶ F.op ⋙ R` be a morphism of presheaves of commutative rings, for a functor `F`.

## Main definitions

* `PresheafOfModules.pushforwardLaxMonoidal`: the pushforward is a lax monoidal functor.
* `PresheafOfModules.pullbackOplaxMonoidal`: the pullback is an oplax monoidal functor.
* `DCAG.PullbackMonoidal.presheafPullbackMonoidal`: the pullback along a morphism of ringed spaces
  is a monoidal functor.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace PresheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {F : C ⥤ D}
  {S : Cᵒᵖ ⥤ CommRingCat.{u}} {R : Dᵒᵖ ⥤ CommRingCat.{u}}
  (φ : S ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⟶
    F.op ⋙ R ⋙ forget₂ CommRingCat.{u} RingCat.{u})

/-- The morphism of commutative rings `φ_X`. -/
noncomputable abbrev pushforwardRingHom (X : Cᵒᵖ) :
    (S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj X ⟶
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (F.op.obj X) :=
  φ.app X

/-- The unit map of the pushforward. -/
noncomputable def pushforwardEpsilon :
    𝟙_ (PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})) ⟶
      (pushforward φ).obj (𝟙_ (PresheafOfModules.{u}
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))) where
  app X := ε (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom)
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r ↦ ?_)
    refine Eq.trans (ModuleCat.restrictScalars_η (pushforwardRingHom φ Y).hom ((S.map f) r)) ?_
    refine Eq.trans (RingHom.congr_fun (congrArg RingCat.Hom.hom (φ.naturality f)) r) ?_
    exact congrArg (fun z ↦ ((pushforward φ).obj
        (𝟙_ (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})))).map f z)
      (ModuleCat.restrictScalars_η (pushforwardRingHom φ X).hom r).symm

/-- The tensorator of the pushforward. -/
noncomputable def pushforwardMu
    (M₁ M₂ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) :
    (pushforward φ).obj M₁ ⊗ (pushforward φ).obj M₂ ⟶ (pushforward φ).obj (M₁ ⊗ M₂) where
  app X := μ (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom)
    (M₁.obj (F.op.obj X)) (M₂.obj (F.op.obj X))
  naturality {X Y} f := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun m₁ m₂ ↦ ?_
    refine Eq.trans (ModuleCat.restrictScalars_μ_tmul (pushforwardRingHom φ Y).hom
      (M₁.obj (F.op.obj Y)) (M₂.obj (F.op.obj Y))
      (M₁.map (F.op.map f) m₁) (M₂.map (F.op.map f) m₂)) ?_
    exact (congrArg (fun z ↦ ((pushforward φ).obj (M₁ ⊗ M₂)).map f z)
      (ModuleCat.restrictScalars_μ_tmul (pushforwardRingHom φ X).hom
        (M₁.obj (F.op.obj X)) (M₂.obj (F.op.obj X)) m₁ m₂)).symm

/-- The pushforward of presheaves of modules is lax monoidal. -/
@[instance_reducible]
noncomputable def pushforwardLaxMonoidal : (pushforward.{u} φ).LaxMonoidal where
  ε := pushforwardEpsilon φ
  μ := pushforwardMu φ
  μ_natural_left {M₁ M₂} ψ M₃ := by
    ext1 X
    exact Functor.LaxMonoidal.μ_natural_left
      (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom)
      (Hom.app ψ (F.op.obj X)) (M₃.obj (F.op.obj X))
  μ_natural_right {M₁ M₂} M₃ ψ := by
    ext1 X
    exact Functor.LaxMonoidal.μ_natural_right
      (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom)
      (M₃.obj (F.op.obj X)) (Hom.app ψ (F.op.obj X))
  associativity M₁ M₂ M₃ := by
    ext1 X
    exact Functor.LaxMonoidal.associativity
      (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom)
      (M₁.obj (F.op.obj X)) (M₂.obj (F.op.obj X)) (M₃.obj (F.op.obj X))
  left_unitality M := by
    ext1 X
    exact (PresheafOfModulesOfCommRing.leftUnitor_hom_app ((pushforward φ).obj M) X).trans
      (Functor.LaxMonoidal.left_unitality
        (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom) (M.obj (F.op.obj X)))
  right_unitality M := by
    ext1 X
    exact (PresheafOfModulesOfCommRing.rightUnitor_hom_app ((pushforward φ).obj M) X).trans
      (Functor.LaxMonoidal.right_unitality
        (ModuleCat.restrictScalars (pushforwardRingHom φ X).hom) (M.obj (F.op.obj X)))

/-- The tensorator of the pushforward sends, at an object `W`, the pure tensor `m₁ ⊗ₜ m₂` over
the ring `S(W)` to the pure tensor `m₁ ⊗ₜ m₂` over the ring `R(F(W))`. -/
lemma pushforwardMu_app_tmul
    (M₁ M₂ : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) (W : Cᵒᵖ)
    (m₁ : M₁.obj (F.op.obj W)) (m₂ : M₂.obj (F.op.obj W)) :
    Hom.app (pushforwardMu φ M₁ M₂) W
        (m₁ ⊗ₜ[(S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W] m₂) =
      (m₁ ⊗ₜ[(R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (F.op.obj W)] m₂) :=
  ModuleCat.restrictScalars_μ_tmul (pushforwardRingHom φ W).hom
    (M₁.obj (F.op.obj W)) (M₂.obj (F.op.obj W)) m₁ m₂

section Sections

/-- The canonical map from the sections of a presheaf of modules to the sections of its
pushforward. -/
def pushforwardSections {M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (s : M.sections) : ((pushforward.{u} φ).obj M).sections where
  val _ := s.val _
  property _ := s.property _

/-- The sections of a pushforward are the sections, when the functor of sites is final. -/
lemma bijective_pushforwardSections [F.Final]
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) :
    Function.Bijective (pushforwardSections φ (M := M)) :=
  Functor.bijective_sectionsPrecomp _ _

/-- The unit map of the pushforward, on a section of the structure presheaf: it is the
image of that section under `φ`. -/
lemma pushforwardEpsilon_app_apply (W : Cᵒᵖ) (a : S.obj W) :
    Hom.app (pushforwardEpsilon φ) W a = φ.app W a :=
  ModuleCat.restrictScalars_η (pushforwardRingHom φ W).hom a

/-- Compatibility of `pushforwardSections` with the corepresentation of sections by the unit
object. -/
lemma pushforwardSections_unitHomEquiv
    {M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (g : 𝟙_ (PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})) ⟶ M) :
    pushforwardSections φ (M.unitHomEquiv g) =
      ((pushforward.{u} φ).obj M).unitHomEquiv
        (pushforwardEpsilon φ ≫ (pushforward.{u} φ).map g) := by
  ext W
  refine Eq.trans ?_ (congrArg (fun z ↦ Hom.app g (F.op.obj W) z)
    (pushforwardEpsilon_app_apply φ W 1)).symm
  refine congrArg (fun z ↦ Hom.app g (F.op.obj W) z) ?_
  exact (map_one (RingCat.Hom.hom (φ.app W))).symm

end Sections

/-- The pullback of presheaves of modules is oplax monoidal. -/
@[instance_reducible]
noncomputable def pullbackOplaxMonoidal [(pushforward.{u} φ).IsRightAdjoint] :
    (pullback.{u} φ).OplaxMonoidal :=
  letI := pushforwardLaxMonoidal φ
  (pullbackPushforwardAdjunction φ).leftAdjointOplaxMonoidal

variable [(pushforward.{u} φ).IsRightAdjoint]

/-- A local section of a presheaf of modules, carried into the pullback by the unit of the
adjunction `f^* ⊣ f_*`. -/
noncomputable def pullbackAdjUnit
    (M : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})) (W : Cᵒᵖ)
    (z : M.obj W) : ((pullback.{u} φ).obj M).obj (F.op.obj W) :=
  Hom.app ((pullbackPushforwardAdjunction.{u} φ).unit.app M) W z

/-- A morphism out of a pullback, read on the unit image of a section: it is the adjoint
transpose evaluated at that section. -/
lemma homEquiv_symm_app_pullbackAdjUnit
    {M : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    {N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (g : M ⟶ (pushforward.{u} φ).obj N) (W : Cᵒᵖ) (z : M.obj W) :
    Hom.app (((pullbackPushforwardAdjunction.{u} φ).homEquiv M N).symm g) (F.op.obj W)
        (pullbackAdjUnit φ M W z) = Hom.app g W z := by
  have h : g = (pullbackPushforwardAdjunction.{u} φ).unit.app M ≫
      (pushforward.{u} φ).map (((pullbackPushforwardAdjunction.{u} φ).homEquiv M N).symm g) := by
    simp [Adjunction.homEquiv_counit]
  exact (hom_congr_apply h W z).symm

/-- The oplax tensorator of the pullback of presheaves of modules is the canonical comparison. -/
theorem delta_pullbackAdjUnit_tmul
    (M₁ M₂ : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})) (W : Cᵒᵖ)
    (m₁ : M₁.obj W) (m₂ : M₂.obj W) :
    Hom.app (δ (self := pullbackOplaxMonoidal φ) (pullback.{u} φ) M₁ M₂) (F.op.obj W)
        (pullbackAdjUnit φ (M₁ ⊗ M₂) W
          (m₁ ⊗ₜ[(S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W] m₂)) =
      (pullbackAdjUnit φ M₁ W m₁ ⊗ₜ[
          (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj (F.op.obj W)]
        pullbackAdjUnit φ M₂ W m₂) := by
  refine Eq.trans (homEquiv_symm_app_pullbackAdjUnit φ
    (((pullbackPushforwardAdjunction.{u} φ).unit.app M₁ ⊗ₘ
        (pullbackPushforwardAdjunction.{u} φ).unit.app M₂) ≫
      pushforwardMu φ ((pullback.{u} φ).obj M₁) ((pullback.{u} φ).obj M₂)) W
    (m₁ ⊗ₜ[(S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W] m₂)) ?_
  exact pushforwardMu_app_tmul φ ((pullback.{u} φ).obj M₁) ((pullback.{u} φ).obj M₂) W _ _

/-- An adjoint transpose of a morphism out of a pullback, read on a section. -/
lemma homEquiv_app_pullbackAdjUnit
    {M : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    {N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    (θ : (pullback.{u} φ).obj M ⟶ N) (W : Cᵒᵖ) (z : M.obj W) :
    Hom.app ((pullbackPushforwardAdjunction.{u} φ).homEquiv M N θ) W z =
      Hom.app θ (F.op.obj W) (pullbackAdjUnit φ M W z) := by
  have := homEquiv_symm_app_pullbackAdjUnit φ
    ((pullbackPushforwardAdjunction.{u} φ).homEquiv M N θ) W z
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- Two morphisms out of the pullback of a tensor product are equal if they agree on the images of
`s ⊗ t` for all sections. -/
lemma pullback_tensor_hom_ext
    {M₁ M₂ : PresheafOfModules.{u} (S ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    {P : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})}
    {θ₁ θ₂ : (pullback.{u} φ).obj (M₁ ⊗ M₂) ⟶ P}
    (h : ∀ (W : Cᵒᵖ) (m₁ : M₁.obj W) (m₂ : M₂.obj W),
      Hom.app θ₁ (F.op.obj W) (pullbackAdjUnit φ (M₁ ⊗ M₂) W
          (m₁ ⊗ₜ[(S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W] m₂)) =
        Hom.app θ₂ (F.op.obj W) (pullbackAdjUnit φ (M₁ ⊗ M₂) W
          (m₁ ⊗ₜ[(S ⋙ forget₂ CommRingCat.{u} RingCat.{u}).obj W] m₂))) :
    θ₁ = θ₂ := by
  refine ((pullbackPushforwardAdjunction.{u} φ).homEquiv _ _).injective
    (tensorObj_hom_ext (F := M₁) (G := M₂) fun W m₁ m₂ ↦ ?_)
  exact (homEquiv_app_pullbackAdjUnit φ θ₁ W _).trans
    ((h W m₁ m₂).trans (homEquiv_app_pullbackAdjUnit φ θ₂ W _).symm)

/-- The oplax unit of the pullback is an isomorphism: the pullback of the structure presheaf, read
as a module over itself, is the structure presheaf of the source. -/
instance isIso_eta [F.Final] :
    IsIso (Functor.OplaxMonoidal.η (self := pullbackOplaxMonoidal φ) (pullback.{u} φ)) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((pullbackPushforwardAdjunction.{u} φ).homEquiv _ _).bijective.of_comp_iff',
    ← (unitHomEquiv _).bijective.of_comp_iff']
  convert! (bijective_pushforwardSections φ M).comp (unitHomEquiv _).bijective
  ext g : 1
  dsimp
  rw [pushforwardSections_unitHomEquiv, EmbeddingLike.apply_eq_iff_eq,
    Adjunction.homEquiv_naturality_right]
  exact congrArg (fun z ↦ z ≫ (pushforward.{u} φ).map g)
    (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction.{u} φ).homEquiv _ _)
      (pushforwardEpsilon φ))

end PresheafOfModules

namespace DCAG.PullbackMonoidal

open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.RingedSpace DCAG.PullbackTensor TopologicalSpace
open scoped TensorProduct

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The structure morphism `𝒪_Y ⟶ f_* 𝒪_X` of a morphism of ringed spaces, as a morphism of
presheaves of rings. -/
noncomputable def structurePresheafHom :
    Y.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⟶
      (opensMap f).op ⋙ X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u} :=
  (structureSheafHom f).hom

/-- The pushforward of presheaves of modules along a morphism of ringed spaces has a left adjoint.
-/
instance isRightAdjoint_presheafPushforward :
    (PresheafOfModules.pushforward.{u} (structurePresheafHom f)).IsRightAdjoint :=
  PresheafOfModules.instIsRightAdjointPushforward _

variable (M N : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))

/-- The oplax structure of the pullback of presheaves of modules is the isomorphism
`pullbackTensorIso`. -/
theorem delta_eq_pullbackTensorIso :
    Functor.OplaxMonoidal.δ
        (self := PresheafOfModules.pullbackOplaxMonoidal (structurePresheafHom f))
        (PresheafOfModules.pullback.{u} (structurePresheafHom f)) M N =
      (pullbackTensorIso f.hom.c).hom.app (M, N) := by
  refine PresheafOfModules.pullback_tensor_hom_ext _ fun U x y ↦ ?_
  refine Eq.trans (PresheafOfModules.delta_pullbackAdjUnit_tmul _ M N U x y) ?_
  exact (pullbackTensorIso_hom_preUnit_tmul f M N U x y).symm

/-- The oplax tensorator of the presheaf-level pullback is an isomorphism. -/
instance isIso_delta : IsIso (Functor.OplaxMonoidal.δ
    (self := PresheafOfModules.pullbackOplaxMonoidal (structurePresheafHom f))
    (PresheafOfModules.pullback.{u} (structurePresheafHom f)) M N) := by
  rw [delta_eq_pullbackTensorIso]
  exact inferInstanceAs (IsIso ((pullbackTensorIso f.hom.c).app (M, N)).hom)

/-- The pullback of presheaves of modules along a morphism of ringed spaces is a monoidal functor.
-/
@[instance_reducible]
noncomputable def presheafPullbackMonoidal :
    (PresheafOfModules.pullback.{u} (structurePresheafHom f)).Monoidal :=
  letI := PresheafOfModules.pullbackOplaxMonoidal (structurePresheafHom f)
  Functor.Monoidal.ofOplaxMonoidal _

end DCAG.PullbackMonoidal

end
