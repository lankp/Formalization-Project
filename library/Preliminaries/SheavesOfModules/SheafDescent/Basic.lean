/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafDescent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The inverse of a locally trivial sheaf of modules

## Main definitions

* `DCAG.SheafDescent.DualSection`: a section over `U` of the dual of a presheaf of modules `P`: a
  family of `O(W)`-linear forms on the sections of `P` over the objects `W` lying over `U`,
  compatible with restriction.
* `DCAG.SheafDescent.DualSection.restrict`: restriction of a dual section along a morphism of the
  site.
* `DCAG.SheafDescent.dual`: the dual of a presheaf of modules: over `U` its sections are the
  `O`-linear forms on the sections of `P` over the objects lying over `U`.
* `DCAG.SheafDescent.ev`: the evaluation morphism from `P` tensored with its dual to the monoidal
  unit: a section is evaluated at the identity of the object over which it lives.
* `DCAG.SheafDescent.Trivialization`: a sectionwise trivialization of `P` over `U`: `O(W)`-linear
  isomorphisms from the sections of `P` to those of `O`, for every object `W` lying over `U`,
  compatible with restriction.
* `DCAG.SheafDescent.Trivialization.comp`: a trivialization over `U` induces one over any object
  lying over `U`.
* `DCAG.SheafDescent.Trivialization.dualSection`: the dual section of `P` over `U` determined by a
  trivialization.
* `DCAG.SheafDescent.Trivialization.basis`: the local basis element: the section of `P` over `U`
  sent to `1` by the trivialization.
* `DCAG.SheafDescent.Trivialization.basisAt`: the local basis element, restricted to an object lying
  over `U`.
* `DCAG.SheafDescent.Trivialization.evAppEquiv`: evaluation on sections over `U` is an isomorphism,
  as soon as `P` is trivialized over `U`.
* `DCAG.SheafDescent.Trivialization.ofIso`: a trivialization, read sectionwise, of the restriction
  of a sheaf of modules to the slice category over an object, from an isomorphism with the
  restricted structure sheaf.
* `DCAG.SheafDescent.tensorFun`: the sheafified tensor functor, written with the monoidal structure
  of presheaves of modules over `structureRingPresheaf O`, with a presheaf as the fixed tensor
  factor.
* `DCAG.SheafDescent.tensorFunIso`: tensoring by a sheaf of modules `A` is the sheafified tensor
  functor of the underlying presheaf of `A`.
* `DCAG.SheafDescent.sheafifyTensorLeftIso`: sheafifying the second factor does not change the
  sheafification of a tensor product.
* `DCAG.SheafDescent.sheafifyTensorRightIso`: sheafifying the first factor does not change the
  sheafification of a tensor product.
* `DCAG.SheafDescent.tensorLeftSheafifyUnit`: the sheafification unit, tensored on the left by `B`
  and sheafified.
* `DCAG.SheafDescent.tensorLeftSheafifyUnitIso`: tensoring on the left by `B` commutes with
  sheafification, after sheafification.
* `DCAG.SheafDescent.tensorRightSheafifyUnit`: the sheafification unit, tensored on the right and
  sheafified.
* `DCAG.SheafDescent.tensorRightSheafifyUnitIso`: replacing the tensoring object by its
  sheafification does not change the sheafified tensor functor.
* `DCAG.SheafDescent.tensorFunComp`: the composite of two sheafified tensor functors is the
  sheafified tensor functor of the sheafified tensor product.
* `DCAG.SheafDescent.tensorFunCompUnitIso`: two tensor functors compose to the identity as soon as
  the sheafified tensor product of the two objects is the structure sheaf.
* `DCAG.SheafDescent.tensorDualUnitIso`: the sheafified tensor product of `P` with its dual is the
  structure sheaf, as soon as `P` is sectionwise trivial on a family covering the terminal object.

## Main results

* `DCAG.SheafDescent.DualSection.ext_app`: two dual sections are equal if their linear forms agree
  on every section.
* `DCAG.SheafDescent.DualSection.zero_app`: the linear forms of the zero dual section vanish.
* `DCAG.SheafDescent.DualSection.add_app`: the linear forms of a sum of dual sections are the sums
  of the linear forms.
* `DCAG.SheafDescent.DualSection.neg_app`: the linear forms of the negative of a dual section are
  the negated linear forms.
* `DCAG.SheafDescent.DualSection.smul_app`: the linear forms of `r • φ` are those of `φ` multiplied
  by the restrictions of `r`.
* `DCAG.SheafDescent.DualSection.restrict_app`: the restriction of `φ` along `f` evaluates over `g`
  as `φ` evaluates over `g ≫ f.unop`.
* `DCAG.SheafDescent.Trivialization.dualSection_app`: the linear forms of the dual section of a
  trivialization are its isomorphisms.
* `DCAG.SheafDescent.Trivialization.θ_basis`: the trivialization over `U` sends the local basis
  element to `1`.
* `DCAG.SheafDescent.Trivialization.θ_basisAt`: the trivialization over `W` sends the restricted
  local basis element to `1`.
* `DCAG.SheafDescent.Trivialization.naturality_basisAt`: the value of a dual section on the
  restricted local basis element is the restriction of its value on the local basis element.
* `DCAG.SheafDescent.Trivialization.eq_smul_basisAt`: every section of `P` over `W` is its image
  under the trivialization times the restricted local basis element.
* `DCAG.SheafDescent.Trivialization.dualSection_spec`: every dual section over `U` is the dual
  section of the trivialization scaled by its value on the local basis element.
* `DCAG.SheafDescent.Trivialization.evInv_ev_tmul`: on a pure tensor `m ⊗ₜ φ`, the section `(θ U (𝟙
  U)).symm (φ.app U (𝟙 U) m) ⊗ₜ dualSection` equals `m ⊗ₜ φ`.
* `DCAG.SheafDescent.Trivialization.bijective_ev_app`: evaluation on sections over `U` is bijective
  when `P` is trivialized over `U`.
* `DCAG.SheafDescent.isLocallySurjective_ev`: evaluation is locally surjective as soon as `P` is
  trivialized on a family of objects covering the terminal object.
* `DCAG.SheafDescent.isLocallyInjective_ev`: evaluation is locally injective as soon as `P` is
  trivialized on a family of objects covering the terminal object.
* `DCAG.SheafDescent.isIso_sheafify_map_ev`: evaluation becomes an isomorphism after sheafification,
  as soon as `P` is trivialized on a family of objects covering the terminal object.
* `DCAG.SheafDescent.isIso_tensorLeftSheafifyUnit_app`: each component of `tensorLeftSheafifyUnit`
  is an isomorphism.
* `DCAG.SheafDescent.isIso_tensorRightSheafifyUnit_app`: each component of `tensorRightSheafifyUnit`
  is an isomorphism.
* `DCAG.SheafDescent.isInvertible_of_trivialization`: a sheaf of modules that is sectionwise trivial
  on a family of objects covering the terminal object is invertible.
* `DCAG.SheafDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one`: a sheaf of modules that is
  finite locally free of rank one is invertible.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite DCAG.SheafOfModules.TensorSheafification
open DCAG (ringPresheaf)

universe v u w

namespace DCAG.SheafDescent

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v w})
  (P : PresheafOfModules.{max u v w} (ringPresheaf O))

/-- The restriction maps of `O` compose. -/
theorem ringMap_comp_apply {W W' U : C} (h : W ⟶ U) (h' : W' ⟶ W)
    (r : (ringPresheaf O).obj (op U)) :
    (ringPresheaf O).map (h' ≫ h).op r =
      (ringPresheaf O).map h'.op ((ringPresheaf O).map h.op r) :=
  ConcreteCategory.congr_hom ((ringPresheaf O).map_comp h.op h'.op) r

/-- The restriction map of `O` along an identity is the identity. -/
theorem ringMap_id_apply {U : C} (r : (ringPresheaf O).obj (op U)) :
    (ringPresheaf O).map (𝟙 U).op r = r :=
  ConcreteCategory.congr_hom ((ringPresheaf O).map_id (op U)) r

/-- A section over `U` of the dual of a presheaf of modules `P`: a family of `O(W)`-linear forms on
the sections of `P` over the objects `W` lying over `U`, compatible with restriction. -/
@[ext]
structure DualSection (U : Cᵒᵖ) where
  /-- The linear form attached to an object `W` lying over `U` by a map `h`. -/
  app (W : C) (h : W ⟶ U.unop) :
    (P.obj (op W) : Type max u v w) →ₗ[((ringPresheaf O).obj (op W) : Type max u v w)]
      ((ringPresheaf O).obj (op W) : Type max u v w)
  /-- The forms are compatible with the restriction maps of `P` and of `O`. -/
  naturality {W W' : C} (h : W ⟶ U.unop) (h' : W' ⟶ W) (m : P.obj (op W)) :
    app W' (h' ≫ h) (P.map h'.op m) = (ringPresheaf O).map h'.op (app W h m)

namespace DualSection

variable {O P} {U : Cᵒᵖ}

/-- Two dual sections are equal if their linear forms agree on every section. -/
theorem ext_app {φ ψ : DualSection O P U}
    (h : ∀ (W : C) (g : W ⟶ U.unop) (m : P.obj (op W)), φ.app W g m = ψ.app W g m) : φ = ψ :=
  DualSection.ext (funext fun W ↦ funext fun g ↦ LinearMap.ext (h W g))

/-- The zero dual section, all of whose linear forms vanish. -/
instance : Zero (DualSection O P U) where
  zero :=
    { app := fun _ _ ↦ 0
      naturality := fun {_ _} _ h' _ ↦ by
        change (0 : ((ringPresheaf O).obj (op _) : Type max u v w)) =
          (ringPresheaf O).map h'.op 0
        rw [map_zero] }

/-- The linear forms of the zero dual section vanish. -/
@[simp] theorem zero_app (W : C) (g : W ⟶ U.unop) (m : P.obj (op W)) :
    (0 : DualSection O P U).app W g m = 0 := rfl

/-- The sum of two dual sections, formed linear form by linear form. -/
instance : Add (DualSection O P U) where
  add φ ψ :=
    { app := fun W h ↦ φ.app W h + ψ.app W h
      naturality := fun {_ _} h h' m ↦ by
        change φ.app _ (h' ≫ h) (P.map h'.op m) + ψ.app _ (h' ≫ h) (P.map h'.op m) =
          (ringPresheaf O).map h'.op (φ.app _ h m + ψ.app _ h m)
        rw [map_add, φ.naturality, ψ.naturality] }

/-- The linear forms of a sum of dual sections are the sums of the linear forms. -/
@[simp] theorem add_app (φ ψ : DualSection O P U) (W : C) (g : W ⟶ U.unop) (m : P.obj (op W)) :
    (φ + ψ).app W g m = φ.app W g m + ψ.app W g m := rfl

/-- The negative of a dual section, formed linear form by linear form. -/
instance : Neg (DualSection O P U) where
  neg φ :=
    { app := fun W h ↦ -φ.app W h
      naturality := fun {_ _} h h' m ↦ by
        change -φ.app _ (h' ≫ h) (P.map h'.op m) =
          (ringPresheaf O).map h'.op (-φ.app _ h m)
        rw [map_neg, φ.naturality] }

/-- The linear forms of the negative of a dual section are the negated linear forms. -/
@[simp] theorem neg_app (φ : DualSection O P U) (W : C) (g : W ⟶ U.unop) (m : P.obj (op W)) :
    (-φ).app W g m = -φ.app W g m := rfl

/-- The dual sections over `U` form an additive commutative group. -/
instance : AddCommGroup (DualSection O P U) where
  add_assoc a b c := by ext W g m; exact add_assoc (a.app W g m) (b.app W g m) (c.app W g m)
  zero_add a := by ext W g m; exact zero_add (a.app W g m)
  add_zero a := by ext W g m; exact add_zero (a.app W g m)
  neg_add_cancel a := by ext W g m; exact neg_add_cancel (a.app W g m)
  add_comm a b := by ext W g m; exact add_comm (a.app W g m) (b.app W g m)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A section `r` of `O` over `U` scales a dual section: the form over `h : W ⟶ U` is multiplied
by the restriction of `r` along `h`. -/
instance : SMul ((ringPresheaf O).obj U : Type max u v w) (DualSection O P U) where
  smul r φ :=
    { app := fun W h ↦ (ringPresheaf O).map h.op r • φ.app W h
      naturality := fun {_ _} h h' m ↦ by
        change (ringPresheaf O).map (h' ≫ h).op r • φ.app _ (h' ≫ h) (P.map h'.op m) =
          (ringPresheaf O).map h'.op
            ((ringPresheaf O).map h.op r • φ.app _ h m)
        rw [smul_eq_mul, smul_eq_mul, map_mul, ringMap_comp_apply, φ.naturality] }

/-- The linear forms of `r • φ` are those of `φ` multiplied by the restrictions of `r`. -/
@[simp] theorem smul_app (r : (ringPresheaf O).obj U) (φ : DualSection O P U)
    (W : C) (g : W ⟶ U.unop) (m : P.obj (op W)) :
    (r • φ).app W g m = (ringPresheaf O).map g.op r • φ.app W g m := rfl

/-- The dual sections over `U` form a module over the sections of `O` over `U`. -/
instance : Module ((ringPresheaf O).obj U : Type max u v w) (DualSection O P U) where
  one_smul a := by
    ext W g m
    change (ringPresheaf O).map g.op 1 • a.app W g m = a.app W g m
    rw [map_one, one_smul]
  mul_smul r s a := by
    ext W g m
    change (ringPresheaf O).map g.op (r * s) • a.app W g m =
      (ringPresheaf O).map g.op r • (ringPresheaf O).map g.op s • a.app W g m
    rw [map_mul, mul_smul]
  smul_zero r := by
    ext W g m
    exact smul_zero ((ringPresheaf O).map g.op r)
  smul_add r a b := by
    ext W g m
    exact smul_add ((ringPresheaf O).map g.op r) (a.app W g m) (b.app W g m)
  add_smul r s a := by
    ext W g m
    change (ringPresheaf O).map g.op (r + s) • a.app W g m =
      (ringPresheaf O).map g.op r • a.app W g m +
        (ringPresheaf O).map g.op s • a.app W g m
    rw [map_add, add_smul]
  zero_smul a := by
    ext W g m
    change (ringPresheaf O).map g.op 0 • a.app W g m = 0
    rw [map_zero, zero_smul]

/-- Restriction of a dual section along a morphism of the site. -/
def restrict (φ : DualSection O P U) {U' : Cᵒᵖ} (f : U ⟶ U') : DualSection O P U' where
  app W h := φ.app W (h ≫ f.unop)
  naturality {_ _} h h' m := by
    rw [Category.assoc]
    exact φ.naturality (h ≫ f.unop) h' m

/-- The restriction of `φ` along `f` evaluates over `g` as `φ` evaluates over `g ≫ f.unop`. -/
@[simp] theorem restrict_app (φ : DualSection O P U) {U' : Cᵒᵖ} (f : U ⟶ U')
    (W : C) (g : W ⟶ U'.unop) (m : P.obj (op W)) :
    (φ.restrict f).app W g m = φ.app W (g ≫ f.unop) m := rfl

end DualSection

/-- The dual of a presheaf of modules: over `U` its sections are the `O`-linear forms on the
sections of `P` over the objects lying over `U`. -/
noncomputable def dual : PresheafOfModules.{max u v w} (ringPresheaf O) where
  obj U := ModuleCat.of _ (DualSection O P U)
  map {_ U'} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((ringPresheaf O).map f).hom).obj
        (ModuleCat.of _ (DualSection O P U')))
    { toFun := fun φ ↦ φ.restrict f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r φ ↦ DualSection.ext_app fun W h m ↦
        congrArg (fun s ↦ s • φ.app W (h ≫ f.unop) m) (ringMap_comp_apply O f.unop h r) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun φ ↦ DualSection.ext_app fun W h m ↦
    congrArg (fun g ↦ φ.app W g m) (Category.comp_id h))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun φ ↦ DualSection.ext_app fun W h m ↦
    congrArg (fun k ↦ φ.app W k m) (Category.assoc h g.unop f.unop).symm)

/-- The evaluation morphism from `P` tensored with its dual to the monoidal unit: a section is
evaluated at the identity of the object over which it lives. -/
noncomputable def ev :
    P ⊗ dual O P ⟶ 𝟙_ (PresheafOfModules.{max u v w} (ringPresheaf O)) where
  app U := ModuleCat.MonoidalCategory.tensorLift
    (fun (m : P.obj U) (φ : DualSection O P U) ↦ φ.app U.unop (𝟙 U.unop) m)
    (fun m m' _ ↦ map_add _ m m') (fun a m _ ↦ map_smul _ a m) (fun _ _ _ ↦ rfl)
    (fun a m φ ↦ (DualSection.smul_app (O := O) (P := P) a φ U.unop (𝟙 U.unop) m).trans
      (congrArg (· • φ.app U.unop (𝟙 U.unop) m) (ringMap_id_apply O a)))
  naturality {U V} f := ModuleCat.MonoidalCategory.tensor_ext
      fun (m : P.obj U) (φ : DualSection O P U) ↦ by
    have h := φ.naturality (𝟙 U.unop) f.unop m
    rw [Category.comp_id] at h
    change φ.app _ (𝟙 V.unop ≫ f.unop) (P.map f.unop.op m) =
      (ringPresheaf O).map f.unop.op (φ.app _ (𝟙 U.unop) m)
    rw [Category.id_comp]
    exact h

/-- A sectionwise trivialization of `P` over `U`: `O(W)`-linear isomorphisms from the sections of
`P` to those of `O`, for every object `W` lying over `U`, compatible with restriction. -/
structure Trivialization (U : C) where
  /-- The isomorphism on sections over an object `W` lying over `U` by a map `h`. -/
  θ (W : C) (h : W ⟶ U) :
    (P.obj (op W) : Type max u v w) ≃ₗ[((ringPresheaf O).obj (op W) : Type max u v w)]
      ((ringPresheaf O).obj (op W) : Type max u v w)
  /-- The isomorphisms are compatible with the restriction maps of `P` and of `O`. -/
  θ_naturality {W W' : C} (h : W ⟶ U) (h' : W' ⟶ W) (m : P.obj (op W)) :
    θ W' (h' ≫ h) (P.map h'.op m) = (ringPresheaf O).map h'.op (θ W h m)

namespace Trivialization

variable {O P} {U : C} (t : Trivialization O P U)

/-- A trivialization over `U` induces one over any object lying over `U`. -/
def comp {V : C} (g : V ⟶ U) : Trivialization O P V where
  θ W h := t.θ W (h ≫ g)
  θ_naturality {_ _} h h' m := by
    rw [Category.assoc]
    exact t.θ_naturality (h ≫ g) h' m

/-- The dual section of `P` over `U` determined by a trivialization. -/
def dualSection : DualSection O P (op U) where
  app W h := (t.θ W h).toLinearMap
  naturality := t.θ_naturality

/-- The linear forms of the dual section of a trivialization are its isomorphisms. -/
@[simp] theorem dualSection_app (W : C) (h : W ⟶ U) (m : P.obj (op W)) :
    t.dualSection.app W h m = t.θ W h m := rfl

/-- The local basis element: the section of `P` over `U` sent to `1` by the trivialization. -/
noncomputable def basis : P.obj (op U) := (t.θ U (𝟙 U)).symm 1

/-- The trivialization over `U` sends the local basis element to `1`. -/
theorem θ_basis : t.θ U (𝟙 U) t.basis = 1 := (t.θ U (𝟙 U)).apply_symm_apply 1

/-- The local basis element, restricted to an object lying over `U`. -/
noncomputable def basisAt {W : C} (h : W ⟶ U) : (P.obj (op W) : Type max u v w) :=
  P.map h.op t.basis

/-- The trivialization over `W` sends the restricted local basis element to `1`. -/
theorem θ_basisAt {W : C} (h : W ⟶ U) : t.θ W h (t.basisAt h) = 1 := by
  simpa [t.θ_basis, basisAt] using t.θ_naturality (𝟙 U) h t.basis

/-- The value of a dual section on the restricted local basis element is the restriction of its
value on the local basis element. -/
theorem naturality_basisAt (φ : DualSection O P (op U)) {W : C} (h : W ⟶ U) :
    φ.app W h (t.basisAt h) =
      (ringPresheaf O).map h.op (φ.app U (𝟙 U) t.basis) := by
  simpa [basisAt] using φ.naturality (𝟙 U) h t.basis

/-- Every section of `P` over `W` is its image under the trivialization times the restricted local
basis element. -/
theorem eq_smul_basisAt {W : C} (h : W ⟶ U) (m : P.obj (op W)) :
    m = t.θ W h m • t.basisAt h := by
  apply (t.θ W h).injective
  rw [map_smul, t.θ_basisAt, smul_eq_mul, mul_one]

/-- Every dual section over `U` is the dual section of the trivialization scaled by its value on the
local basis element. -/
theorem dualSection_spec (φ : DualSection O P (op U)) :
    φ = φ.app U (𝟙 U) t.basis • t.dualSection := by
  refine DualSection.ext_app fun W h m ↦ ?_
  rw [DualSection.smul_app, dualSection_app, ← t.naturality_basisAt φ h]
  conv_lhs => rw [t.eq_smul_basisAt h m]
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- On a pure tensor `m ⊗ₜ φ`, the section `(θ U (𝟙 U)).symm (φ.app U (𝟙 U) m) ⊗ₜ dualSection`
equals `m ⊗ₜ φ`. -/
theorem evInv_ev_tmul (m : P.obj (op U)) (φ : DualSection O P (op U)) :
    (t.θ U (𝟙 U)).symm (φ.app U (𝟙 U) m)
        ⊗ₜ[((ringPresheaf O).obj (op U) : Type max u v w)] t.dualSection =
      m ⊗ₜ[((ringPresheaf O).obj (op U) : Type max u v w)] φ := by
  have hφ := t.dualSection_spec φ
  have hev : φ.app U (𝟙 U) m = φ.app U (𝟙 U) t.basis * t.θ U (𝟙 U) m := by
    conv_lhs => rw [hφ]
    rw [DualSection.smul_app, dualSection_app, ringMap_id_apply, smul_eq_mul]
  have hsym : (t.θ U (𝟙 U)).symm (φ.app U (𝟙 U) m) = φ.app U (𝟙 U) t.basis • m := by
    rw [hev, ← smul_eq_mul, map_smul, LinearEquiv.symm_apply_apply]
  have hmk : m ⊗ₜ[((ringPresheaf O).obj (op U) : Type max u v w)]
        (φ.app U (𝟙 U) t.basis • t.dualSection) =
      φ.app U (𝟙 U) t.basis •
        m ⊗ₜ[((ringPresheaf O).obj (op U) : Type max u v w)] t.dualSection :=
    map_smul (TensorProduct.mk _ _ _ m) _ t.dualSection
  rw [hsym, ← TensorProduct.smul_tmul', ← hmk, ← hφ]

/-- Evaluation on sections over `U` is an isomorphism, as soon as `P` is trivialized over `U`. -/
noncomputable def evAppEquiv :
    ((P ⊗ dual O P).obj (op U) : Type max u v w)
      ≃ₗ[((ringPresheaf O).obj (op U) : Type max u v w)]
      ((ringPresheaf O).obj (op U) : Type max u v w) :=
  LinearEquiv.ofLinearMap ((ev O P).app (op U)).hom
    { toFun := fun r ↦ (t.θ U (𝟙 U)).symm r ⊗ₜ t.dualSection
      map_add' := fun r s ↦ by rw [map_add]; exact TensorProduct.add_tmul _ _ _
      map_smul' := fun a r ↦ by rw [map_smul]; rfl }
    (LinearMap.ext fun r ↦ by exact (t.θ U (𝟙 U)).apply_symm_apply r)
    (by exact TensorProduct.ext' fun m φ ↦ t.evInv_ev_tmul m φ)

include t in
/-- Evaluation on sections over `U` is bijective when `P` is trivialized over `U`. -/
theorem bijective_ev_app : Function.Bijective ((ev O P).app (op U)).hom :=
  LinearEquiv.bijective t.evAppEquiv

end Trivialization

section Local

variable {J : GrothendieckTopology C} {I : Type*} {Y : I → C}

/-- Evaluation is locally surjective as soon as `P` is trivialized on a family of objects covering
the terminal object. -/
theorem isLocallySurjective_ev (hY : J.CoversTop Y) (t : ∀ i, Trivialization O P (Y i)) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O)).map (ev O P)) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (hY U)
    rintro W g ⟨i, ⟨k⟩⟩
    exact ((t i).comp k).bijective_ev_app.surjective _

/-- Evaluation is locally injective as soon as `P` is trivialized on a family of objects covering
the terminal object. -/
theorem isLocallyInjective_ev (hY : J.CoversTop Y) (t : ∀ i, Trivialization O P (Y i)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (ringPresheaf O)).map (ev O P)) where
  equalizerSieve_mem {V} x y h := by
    refine J.superset_covering ?_ (hY V.unop)
    rintro W g ⟨i, ⟨k⟩⟩
    refine ((t i).comp k).bijective_ev_app.injective ?_
    have key (z : (P ⊗ dual O P).obj V) : (ev O P).app (op W) ((P ⊗ dual O P).map g.op z) =
        (PresheafOfModules.unit (ringPresheaf O)).map g.op ((ev O P).app V z) :=
      PresheafOfModules.naturality_apply (ev O P) g.op z
    exact (key x).trans (Eq.trans (congrArg _ h) (key y).symm)

variable (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [HasWeakSheafify J AddCommGrpCat.{max u v w}]

/-- Evaluation becomes an isomorphism after sheafification, as soon as `P` is trivialized on a
family of objects covering the terminal object. -/
theorem isIso_sheafify_map_ev (hY : J.CoversTop Y) (t : ∀ i, Trivialization O P (Y i)) :
    IsIso ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (ev O P)) := by
  have hW : J.W ((PresheafOfModules.toPresheaf (ringPresheaf O)).map (ev O P)) :=
    (J.W_iff_isLocallyBijective _).2
      ⟨isLocallyInjective_ev O P hY t, isLocallySurjective_ev O P hY t⟩
  exact Localization.inverts
    (PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      O hO).obj))
    (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).obj)) _
    ((MorphismProperty.inverseImage_iff _ _ _).2 hW)

end Local

section Assembly

attribute [local implicit_reducible] DCAG.SheafOfModules.TensorSheafification.structureSheaf

open AlgebraicGeometry.SheafOfModules DCAG.SheafOfModules

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

variable {J : GrothendieckTopology C}
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [HasWeakSheafify J AddCommGrpCat.{max u v w}]

/-- A trivialization, read sectionwise, of the restriction of a sheaf of modules to the slice
category over an object, from an isomorphism with the restricted structure sheaf. -/
noncomputable def Trivialization.ofIso {X : C}
    {L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)}
    (e : L.over X ≅ SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf
      O hO).over X)) :
    Trivialization O L.val X where
  θ W h := ((PresheafOfModules.evaluation _ (op (Over.mk h))).mapIso
    ((SheafOfModules.forget _).mapIso e)).toLinearEquiv
  θ_naturality {W W'} h h' m :=
    PresheafOfModules.naturality_apply (M₁ := (L.over X).val) e.hom.val
      (Over.homMk h' (by simp) : Over.mk (h' ≫ h) ⟶ Over.mk h).op m

/-- The sheafified tensor functor, written with the monoidal structure of presheaves of modules over
`structureRingPresheaf O`, with a presheaf as the fixed tensor factor. -/
noncomputable abbrev tensorFun (A : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  SheafOfModules.forget _ ⋙ tensorLeft A ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO

/-- Tensoring by a sheaf of modules `A` is the sheafified tensor functor of the underlying presheaf
of `A`. -/
noncomputable def tensorFunIso (A : SheafOfModules.{max u v w}
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v w, max u v w, max u v w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).obj A ≅
        tensorFun O hO A.val :=
  Functor.isoWhiskerLeft (SheafOfModules.forget _ ⋙ tensorLeft A.val)
    (DCAG.SheafOfModules.Tensor.sheafificationIso
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).symm

/-- Sheafifying the second factor does not change the sheafification of a tensor product. -/
noncomputable def sheafifyTensorLeftIso
    (A B : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (A ⊗ B) ≅
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (A ⊗
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj B).val) :=
  @asIso _ _ _ _ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (A ◁
    DCAG.SheafOfModules.TensorSheafification.toSheafify O hO B))
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft O hO A
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO B)
      (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO B))

/-- Sheafifying the first factor does not change the sheafification of a tensor product. -/
noncomputable def sheafifyTensorRightIso
    (A B : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (A ⊗ B) ≅
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj
        (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A).val ⊗ B) :=
  @asIso _ _ _ _ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map
    (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A ▷ B))
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A) B
      (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO A))

/-- The sheafification unit, tensored on the left by `B` and sheafified. -/
noncomputable def tensorLeftSheafifyUnit
    (B : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ⟶
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO ⋙ SheafOfModules.forget _) ⋙
        tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
  Functor.whiskerRight (Functor.whiskerRight
    (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction O hO).unit
    (tensorLeft B)) (DCAG.SheafOfModules.TensorSheafification.sheafify O hO)

/-- Each component of `tensorLeftSheafifyUnit` is an isomorphism. -/
theorem isIso_tensorLeftSheafifyUnit_app
    (B Q : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    IsIso ((tensorLeftSheafifyUnit O hO B).app Q) :=
  DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerLeft O hO B
    (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO Q)
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO Q)

/-- Tensoring on the left by `B` commutes with sheafification, after sheafification. -/
noncomputable def tensorLeftSheafifyUnitIso
    (B : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO ⋙ SheafOfModules.forget _) ⋙
        tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
  haveI : ∀ Q, IsIso ((tensorLeftSheafifyUnit O hO B).app Q) :=
    isIso_tensorLeftSheafifyUnit_app O hO B
  @asIso _ _ _ _ (tensorLeftSheafifyUnit O hO B)
    (NatIso.isIso_of_isIso_app (tensorLeftSheafifyUnit O hO B))

/-- The sheafification unit, tensored on the right and sheafified. -/
noncomputable def tensorRightSheafifyUnit
    (A : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    tensorLeft A ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ⟶
      tensorLeft (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A).val) ⋙
        DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
  Functor.whiskerRight
    ((curriedTensor (PresheafOfModules.{max u v w} (ringPresheaf O))).map
      (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A))
        (DCAG.SheafOfModules.TensorSheafification.sheafify O hO)

/-- Each component of `tensorRightSheafifyUnit` is an isomorphism. -/
theorem isIso_tensorRightSheafifyUnit_app
    (A Q : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    IsIso ((tensorRightSheafifyUnit O hO A).app Q) :=
  DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_whiskerRight O hO
    (DCAG.SheafOfModules.TensorSheafification.toSheafify O hO A) Q
    (DCAG.SheafOfModules.TensorSheafification.isIso_sheafify_map_toSheafify O hO A)

/-- Replacing the tensoring object by its sheafification does not change the sheafified tensor
functor. -/
noncomputable def tensorRightSheafifyUnitIso
    (A : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    tensorLeft A ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅
      tensorLeft (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj A).val) ⋙
        DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
  haveI : ∀ Q, IsIso ((tensorRightSheafifyUnit O hO A).app Q) :=
    isIso_tensorRightSheafifyUnit_app O hO A
  @asIso _ _ _ _ (tensorRightSheafifyUnit O hO A)
    (NatIso.isIso_of_isIso_app (tensorRightSheafifyUnit O hO A))

/-- The composite of two sheafified tensor functors is the sheafified tensor functor of the
sheafified tensor product. -/
noncomputable def tensorFunComp
    (A B : PresheafOfModules.{max u v w} (ringPresheaf O)) :
    tensorFun O hO A ⋙ tensorFun O hO B ≅
      tensorFun O hO (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (B ⊗ A)).val)
        :=
  by
  have h1 : tensorFun O hO A ⋙ tensorFun O hO B ≅
      SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        tensorLeft A ⋙ tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
    (Functor.isoWhiskerLeft
      (SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        tensorLeft A)
      (tensorLeftSheafifyUnitIso O hO B)).symm
  have h2 : SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        tensorLeft A ⋙ tensorLeft B ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅
      SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        tensorLeft (B ⊗ A) ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO :=
    (Functor.isoWhiskerLeft (SheafOfModules.forget
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (Functor.isoWhiskerRight (tensorLeftTensor B A)
        (DCAG.SheafOfModules.TensorSheafification.sheafify O hO))).symm
  have h3 : SheafOfModules.forget (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⋙
        tensorLeft (B ⊗ A) ⋙ DCAG.SheafOfModules.TensorSheafification.sheafify O hO ≅
      tensorFun O hO (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (B ⊗ A)).val)
        :=
    Functor.isoWhiskerLeft (SheafOfModules.forget
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (tensorRightSheafifyUnitIso O hO (B ⊗ A))
  exact h1 ≪≫ h2 ≪≫ h3

/-- Two tensor functors compose to the identity as soon as the sheafified tensor product of the two
objects is the structure sheaf. -/
noncomputable def tensorFunCompUnitIso
    (A B : PresheafOfModules.{max u v w} (ringPresheaf O))
    (e : (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (B ⊗ A) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    tensorFun O hO A ⋙ tensorFun O hO B ≅ 𝟭 _ :=
  tensorFunComp O hO A B ≪≫
    (tensorFunIso O hO
      ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (B ⊗ A))).symm ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max u v w, max u v w, max u v w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).mapIso
        (X := (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (B ⊗ A))
        (Y := SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) e ≪≫
    tensorLeftFunctorUnitIso O hO

variable {I : Type*} {Y : I → C}

/-- The sheafified tensor product of `P` with its dual is the structure sheaf, as soon as `P` is
sectionwise trivial on a family covering the terminal object. -/
noncomputable def tensorDualUnitIso (hY : J.CoversTop Y)
    (t : ∀ i, Trivialization O P (Y i)) :
    (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (P ⊗ dual O P) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  @asIso _ _ _ _ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).map (ev O P))
      (isIso_sheafify_map_ev O P hO hY t) ≪≫
    (forgetSheafifyIso O hO).app (SheafOfModules.unit
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))

/-- A sheaf of modules that is sectionwise trivial on a family of objects covering the terminal
object is invertible. -/
theorem isInvertible_of_trivialization
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO)) (hY : J.CoversTop Y)
    (t : ∀ i, Trivialization O L.val (Y i)) :
    IsInvertible O hO L := by
  refine (isInvertible_iff_tensorLeftFunctor_isEquivalence O hO L).mpr ?_
  have u2 : (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj
      (L.val ⊗ ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (dual O L.val)).val)
        ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
    (sheafifyTensorLeftIso O hO L.val (dual O L.val)).symm ≪≫
      tensorDualUnitIso O L.val hO hY t
  have hbr : dual O L.val ⊗ L.val ≅ L.val ⊗ dual O L.val := β_ (dual O L.val) L.val
  have u1 : (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj
      (((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (dual O L.val)).val ⊗ L.val)
        ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
    (sheafifyTensorRightIso O hO (dual O L.val) L.val).symm ≪≫
      (DCAG.SheafOfModules.TensorSheafification.sheafify O hO).mapIso hbr ≪≫ tensorDualUnitIso O
        L.val hO hY t
  exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ (tensorFunIso O hO L).symm
    (CategoryTheory.Equivalence.mk (tensorFun O hO L.val)
      (tensorFun O hO ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj
        (dual O L.val)).val)
      (tensorFunCompUnitIso O hO L.val
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (dual O L.val)).val
          u1).symm
      (tensorFunCompUnitIso O hO
        ((DCAG.SheafOfModules.TensorSheafification.sheafify O hO).obj (dual O L.val)).val
          L.val u2)).isEquivalence_functor

/-- A sheaf of modules that is trivial on a family of objects covering the terminal object is
invertible. -/
private theorem isInvertible_of_exists_coversTop_nonempty_iso_unit
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO))
    (h : ∃ (I' : Type u) (X : I' → C) (_ : J.CoversTop X),
      ∀ i, Nonempty (L.over (X i) ≅ SheafOfModules.unit
        ((DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).over (X i)))) :
    IsInvertible O hO L := by
  obtain ⟨I', X, hX, e⟩ := h
  exact isInvertible_of_trivialization O hO L hX fun i ↦ Trivialization.ofIso O hO (e i).some

/-- A sheaf of modules that is finite locally free of rank one is invertible. -/
theorem isInvertible_of_isFiniteLocallyFreeOfRank_one
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{max u v w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
    (L : SheafOfModules.{max u v w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
      hO))
    [IsFiniteLocallyFreeOfRank L 1] :
    IsInvertible O hO L := by
  exact isInvertible_of_exists_coversTop_nonempty_iso_unit O hO L
    (Invertible.isLocallyTrivial_of_isFiniteLocallyFreeOfRank_one L).exists_trivializing_cover

end Assembly

end DCAG.SheafDescent

end
