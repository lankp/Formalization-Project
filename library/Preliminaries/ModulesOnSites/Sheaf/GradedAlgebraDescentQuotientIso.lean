/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescentQuotientIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorAlgebraSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescent
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentSitePushforward

/-!
# Descent of sheaves of graded algebras to isomorphic quotients
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe v u t a

namespace DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O R₁ R₂ : Sheaf J RingCat.{t}}
  (α₁ : O ⟶ R₁) [Presheaf.IsLocallySurjective J α₁.hom]
  (α₂ : O ⟶ R₂) [Presheaf.IsLocallySurjective J α₂.hom]
  (θ : R₁ ⟶ R₂) (hθ : α₁ ≫ θ = α₂)

omit [Presheaf.IsLocallySurjective J α₁.hom] [Presheaf.IsLocallySurjective J α₂.hom] in
include hθ in
/-- The morphism `θ` takes the image of a section under `α₁` to that under `α₂`. -/
theorem hom_app_comp (V : Cᵒᵖ) (b : O.obj.obj V) :
    (θ.hom.app V).hom ((α₁.hom.app V).hom b) = (α₂.hom.app V).hom b :=
  congrArg (fun ψ : O ⟶ R₂ ↦ (ψ.hom.app V).hom b) hθ

omit [Presheaf.IsLocallySurjective J α₁.hom] [Presheaf.IsLocallySurjective J α₂.hom] in
include hθ in
/-- If `θ` is an isomorphism, then `α₁` and `α₂` have the same kernel. -/
theorem ker_eq_ker_of_ringIso (e : R₁ ≅ R₂) (hθ' : θ = e.hom) (V : Cᵒᵖ) :
    RingHom.ker (α₂.hom.app V).hom = RingHom.ker (α₁.hom.app V).hom := by
  subst hθ'
  refine le_antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · rw [RingHom.mem_ker] at hb ⊢
    have hcancel : (e.inv.hom.app V).hom ((e.hom.hom.app V).hom ((α₁.hom.app V).hom b)) =
        (α₁.hom.app V).hom b :=
      ConcreteCategory.congr_hom
        (congrArg (fun ψ : R₁ ⟶ R₁ ↦ ψ.hom.app V) e.hom_inv_id) ((α₁.hom.app V).hom b)
    refine hcancel.symm.trans ?_
    rw [hom_app_comp α₁ α₂ e.hom hθ V b, hb]
    exact map_zero _
  · rw [RingHom.mem_ker] at hb ⊢
    rw [← hom_app_comp α₁ α₂ e.hom hθ V b, hb]
    exact map_zero _

section Module

variable (G : _root_.SheafOfModules.{a} O)
  (hG₁ : ∀ (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₁.hom.app V).hom →
    ∀ m : G.val.obj V, b • m = 0)
  (hG₂ : ∀ (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₂.hom.app V).hom →
    ∀ m : G.val.obj V, b • m = 0)

include hθ in
/-- The actions of `R₁` and `R₂` on `G` correspond under `θ`. -/
theorem liftedSMul_ringIso (V : Cᵒᵖ) (b : R₁.obj.obj V) (m : G.val.obj V) :
    liftedSMul α₂ G hG₂ ((θ.hom.app V).hom b) m = liftedSMul α₁ G hG₁ b m := by
  refine sections_ext G (Presheaf.imageSieve_mem J α₁.hom b) (fun W g hg ↦ ?_)
  obtain ⟨c, hc⟩ := hg
  have hc₂ : (α₂.hom.app (op W)).hom c = (R₂.obj.map g.op).hom ((θ.hom.app V).hom b) := by
    rw [← hom_app_comp α₁ α₂ θ hθ (op W) c, hc]
    exact ConcreteCategory.congr_hom (θ.hom.naturality g.op) b
  rw [map_liftedSMul α₂ G hG₂ _ m g c hc₂, map_liftedSMul α₁ G hG₁ b m g c hc]

/-- The identity of the presheaf of abelian groups of `G`, between the two descents. -/
def ringIsoLiftedPresheafId :
    ((PresheafOfModules.restrictScalars.{a} θ.hom).obj
        (liftedSheaf α₂ G hG₂).val).presheaf ⟶ (liftedSheaf α₁ G hG₁).val.presheaf :=
  𝟙 _

include hθ in
/-- The descent of `G` along `α₂`, with scalars restricted along `θ`, is that along `α₁`. -/
def liftedSheafRingIso :
    (_root_.SheafOfModules.restrictScalars.{a} θ).obj (liftedSheaf α₂ G hG₂) ≅
      liftedSheaf α₁ G hG₁ where
  hom := ⟨PresheafOfModules.homMk (ringIsoLiftedPresheafId α₁ α₂ θ G hG₁ hG₂)
    (fun V b m ↦ liftedSMul_ringIso α₁ α₂ θ hθ G hG₁ hG₂ V b m)⟩
  inv := ⟨PresheafOfModules.homMk
    (M₂ := ((_root_.SheafOfModules.restrictScalars.{a} θ).obj (liftedSheaf α₂ G hG₂)).val)
    (ringIsoLiftedPresheafId α₁ α₂ θ G hG₁ hG₂)
    (fun V b m ↦ (liftedSMul_ringIso α₁ α₂ θ hθ G hG₁ hG₂ V b m).symm)⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

include hθ in
/-- `liftedSheafRingIso` is the identity on sections. -/
@[simp]
theorem liftedSheafRingIso_hom_val_app (V : Cᵒᵖ)
    (m : ((_root_.SheafOfModules.restrictScalars.{a} θ).obj (liftedSheaf α₂ G hG₂)).val.obj V) :
    (liftedSheafRingIso α₁ α₂ θ hθ G hG₁ hG₂).hom.val.app V m = m :=
  rfl

end Module

end DCAG.SheafOfModules.ChangeOfRings

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R S : Sheaf J RingCat.{t}}

/-- The restriction of scalars of a sheaf of graded algebras. -/
def scalarRestrict (θ : S ⟶ R) (A : GradedAlgebra.{t, a} R) : GradedAlgebra.{t, a} S where
  piece n := (_root_.SheafOfModules.restrictScalars.{a} θ).obj (A.piece n)
  mul i j :=
    { app V := (A.mul i j).app V
      map_smul_left V r x y := (A.mul i j).map_smul_left V ((θ.hom.app V).hom r) x y
      map_smul_right V r x y := (A.mul i j).map_smul_right V ((θ.hom.app V).hom r) x y
      naturality f x y := (A.mul i j).naturality f x y }
  one := A.one
  mul_assoc i j k V x y z := A.mul_assoc i j k V x y z
  one_mul i V x := A.one_mul i V x
  mul_one i V x := A.mul_one i V x

/-- The pieces of a restriction of scalars are the restrictions of scalars of the pieces. -/
@[simp]
theorem scalarRestrict_piece (θ : S ⟶ R) (A : GradedAlgebra.{t, a} R) (n : ℤ) :
    (scalarRestrict θ A).piece n =
      (_root_.SheafOfModules.restrictScalars.{a} θ).obj (A.piece n) :=
  rfl

section Hom

variable {A B : GradedAlgebra.{t, a} R}

/-- The restriction of scalars of a homomorphism of sheaves of graded algebras. -/
def UnitalHom.scalarRestrict (θ : S ⟶ R) (g : UnitalHom A B) :
    UnitalHom (GradedAlgebra.scalarRestrict θ A) (GradedAlgebra.scalarRestrict θ B) where
  app n := (_root_.SheafOfModules.restrictScalars.{a} θ).map (g.app n)
  map_mul i j V x y := g.map_mul i j V x y
  map_one V := g.map_one V

/-- The components of `g.scalarRestrict θ` are the restrictions of scalars of those of `g`. -/
@[simp]
theorem UnitalHom.scalarRestrict_app (θ : S ⟶ R) (g : UnitalHom A B) (n : ℤ) :
    (g.scalarRestrict θ).app n = (_root_.SheafOfModules.restrictScalars.{a} θ).map (g.app n) :=
  rfl

/-- The restriction of scalars of a morphism `M ⟶ A_1`. -/
abbrev genScalarRestrict (θ : S ⟶ R) {M : _root_.SheafOfModules.{a} R} (ι : M ⟶ A.piece 1) :
    (_root_.SheafOfModules.restrictScalars.{a} θ).obj M ⟶
      (GradedAlgebra.scalarRestrict θ A).piece 1 :=
  (_root_.SheafOfModules.restrictScalars.{a} θ).map ι

/-- The values of `ι` square to zero if and only if those of its restriction of scalars do. -/
theorem squareZero_scalarRestrict_iff (θ : S ⟶ R) {M : _root_.SheafOfModules.{a} R}
    (ι : M ⟶ A.piece 1) :
    SquareZero (A := GradedAlgebra.scalarRestrict θ A) (genScalarRestrict θ ι) ↔
      SquareZero ι :=
  Iff.rfl

end Hom

section FullyFaithful

variable (θ : S ⟶ R) [Presheaf.IsLocallySurjective J θ.hom]

/-- Restriction of scalars along a locally surjective morphism is fully faithful. -/
def scalarRestrictHomEquiv (M N : _root_.SheafOfModules.{a} R) :
    (M ⟶ N) ≃ ((_root_.SheafOfModules.restrictScalars.{a} θ).obj M ⟶
      (_root_.SheafOfModules.restrictScalars.{a} θ).obj N) where
  toFun f := (_root_.SheafOfModules.restrictScalars.{a} θ).map f
  invFun g :=
    ⟨(PresheafOfModules.restrictHomEquivOfIsLocallySurjective (α := θ.hom)
      N.isSheaf).symm g.val⟩
  left_inv f := _root_.SheafOfModules.hom_ext
    ((PresheafOfModules.restrictHomEquivOfIsLocallySurjective (α := θ.hom)
      N.isSheaf).symm_apply_apply f.val)
  right_inv g := _root_.SheafOfModules.hom_ext
    ((PresheafOfModules.restrictHomEquivOfIsLocallySurjective (α := θ.hom)
      N.isSheaf).apply_symm_apply g.val)

section Lift

variable {A B : GradedAlgebra.{t, a} R}

/-- The homomorphism of one between the restrictions of scalars. -/
def UnitalHom.scalarRestrictLift
    (g : UnitalHom (GradedAlgebra.scalarRestrict θ A) (GradedAlgebra.scalarRestrict θ B)) :
    UnitalHom A B where
  app n := (scalarRestrictHomEquiv θ (A.piece n) (B.piece n)).symm (g.app n)
  map_mul i j V x y := g.map_mul i j V x y
  map_one V := g.map_one V

/-- Homomorphisms `A ⟶ B` are those of the restrictions of scalars. -/
def UnitalHom.scalarRestrictEquiv :
    UnitalHom A B ≃
      UnitalHom (GradedAlgebra.scalarRestrict θ A) (GradedAlgebra.scalarRestrict θ B) where
  toFun g := g.scalarRestrict θ
  invFun g := g.scalarRestrictLift θ
  left_inv g := UnitalHom.ext fun n ↦
    (scalarRestrictHomEquiv θ (A.piece n) (B.piece n)).symm_apply_apply (g.app n)
  right_inv g := UnitalHom.ext fun n ↦
    (scalarRestrictHomEquiv θ (A.piece n) (B.piece n)).apply_symm_apply (g.app n)

/-- A homomorphism `f` takes `ι` to `κ` if and only if its restriction of scalars does. -/
theorem genScalarRestrict_comp_app_iff {M : _root_.SheafOfModules.{a} R} (ι : M ⟶ A.piece 1)
    (κ : M ⟶ B.piece 1) (f : UnitalHom A B) :
    genScalarRestrict θ ι ≫ (f.scalarRestrict θ).app 1 = genScalarRestrict θ κ ↔
      ι ≫ f.app 1 = κ := by
  rw [← (scalarRestrictHomEquiv θ M (B.piece 1)).injective.eq_iff]
  exact (Eq.congr_left ((_root_.SheafOfModules.restrictScalars.{a} θ).map_comp ι (f.app 1))).symm

/-- If the restriction of scalars of `A` is an exterior algebra, then so is `A`. -/
theorem IsExteriorAlgebra.of_scalarRestrict {M : _root_.SheafOfModules.{a} R}
    {ι : M ⟶ A.piece 1}
    (h : IsExteriorAlgebra (GradedAlgebra.scalarRestrict θ A) (genScalarRestrict θ ι)) :
    IsExteriorAlgebra A ι := by
  refine ⟨(squareZero_scalarRestrict_iff θ ι).1 h.1, fun B κ hκ ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h.2 (GradedAlgebra.scalarRestrict θ B) (genScalarRestrict θ κ)
    ((squareZero_scalarRestrict_iff θ κ).2 hκ)
  refine ⟨(UnitalHom.scalarRestrictEquiv θ).symm g, ?_, fun f hf ↦ ?_⟩
  · refine (genScalarRestrict_comp_app_iff θ ι κ _).1 ?_
    rw [show ((UnitalHom.scalarRestrictEquiv θ).symm g).scalarRestrict θ = g from
      (UnitalHom.scalarRestrictEquiv θ).apply_symm_apply g]
    exact hg
  · refine (UnitalHom.scalarRestrictEquiv θ).injective ?_
    rw [(UnitalHom.scalarRestrictEquiv θ).apply_symm_apply]
    exact hg' _ ((genScalarRestrict_comp_app_iff θ ι κ f).2 hf)

end Lift

end FullyFaithful

section Descend

open DCAG.SheafOfModules.ChangeOfRings

variable {O R₁ R₂ : Sheaf J RingCat.{t}}
  (α₁ : O ⟶ R₁) [Presheaf.IsLocallySurjective J α₁.hom]
  (α₂ : O ⟶ R₂) [Presheaf.IsLocallySurjective J α₂.hom]
  (θ : R₁ ⟶ R₂) (hθ : α₁ ≫ θ = α₂)
  (A : GradedAlgebra.{t, t} O)
  (hA₁ : ∀ (n : ℤ) (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₁.hom.app V).hom →
    ∀ m : (A.piece n).val.obj V, b • m = 0)
  (hA₂ : ∀ (n : ℤ) (V : Cᵒᵖ) (b : O.obj.obj V), b ∈ RingHom.ker (α₂.hom.app V).hom →
    ∀ m : (A.piece n).val.obj V, b • m = 0)

include hθ in
/-- The homomorphism from the descent of `A` along `α₂`, with scalars restricted, to that along
`α₁`. -/
def descendRingIsoHom :
    UnitalHom (scalarRestrict θ (descend α₂ A hA₂)) (descend α₁ A hA₁) where
  app n := (liftedSheafRingIso α₁ α₂ θ hθ (A.piece n) (hA₁ n) (hA₂ n)).hom
  map_mul _ _ _ _ _ := rfl
  map_one _ := rfl

include hθ in
/-- `descendRingIsoHom` is an isomorphism in each degree. -/
instance isIso_descendRingIsoHom_app (n : ℤ) :
    IsIso ((descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).app n) :=
  (liftedSheafRingIso α₁ α₂ θ hθ (A.piece n) (hA₁ n) (hA₂ n)).isIso_hom

include hθ in
/-- If the descent of `A` along `α₁` is an exterior algebra, then so is that along `α₂`. -/
theorem isExteriorAlgebra_descend_of_ringIso [Presheaf.IsLocallySurjective J θ.hom]
    {M : _root_.SheafOfModules.{t} R₂} {ι : M ⟶ (descend α₂ A hA₂).piece 1}
    (h : IsExteriorAlgebra (descend α₁ A hA₁)
      (genScalarRestrict θ ι ≫ (descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).app 1)) :
    IsExteriorAlgebra (descend α₂ A hA₂) ι := by
  have : ∀ n, IsIso ((descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).inverse.app n) :=
    fun n ↦ inferInstanceAs
      (IsIso (inv ((descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).app n)))
  refine IsExteriorAlgebra.of_scalarRestrict θ ?_
  have key := h.isUniversal.ofDegreewiseIso
    (descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).inverse
    (h.1.compUnitalHom (descendRingIsoHom α₁ α₂ θ hθ A hA₁ hA₂).inverse)
  rwa [Category.assoc, UnitalHom.inverse_app, IsIso.hom_inv_id, Category.comp_id] at key

end Descend

end SheafOfModules.GradedAlgebra
