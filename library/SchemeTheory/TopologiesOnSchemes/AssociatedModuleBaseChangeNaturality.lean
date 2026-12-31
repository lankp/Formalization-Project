/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleBaseChangeNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import SchemeTheory.Descent.Module.Amitsur
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# The associated module on affine objects is a base change

Let `S` be a scheme, `F` a quasi-coherent `𝒪_S`-module, `C` a category with a functor to `Over S`,
and `Fᵃ` the associated presheaf of `F` on `C`. For an object `T` of `C` and `Z` over `T` there is
the map `Γ(Z, 𝒪) ⊗ Fᵃ(T) ⟶ Fᵃ(Z)`, `a ⊗ m ↦ a • m|_Z`. It is natural in `Z`, and an isomorphism if
`T` and `Z` are affine.

## Main definitions

* `DCAG.Sites.gammaAlg`: the coordinate rings of the objects over `T`, as algebras over the universe
  lift of `Γ(T, 𝒪)`.
* `DCAG.Sites.tensorToSections`: the comparison, as a morphism of functors.

## Main results

* `DCAG.Sites.isIso_tensorToSectionsApp`: it is an isomorphism at the affine objects.

## Implementation notes

The rings `Γ(-, ⊤)`, `Scheme.Γ.obj (op -)` and the carrier of `DCAG.Sites.gammaAlg` agree by `rfl`,
but instance search does not see it; the module structure of `Fᵃ(X)` is registered for each.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicTopology
open scoped TensorProduct ChangeOfRings

universe u

namespace DCAG.Sites

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
  {C : Type (u + 1)} [Category.{u} C] (toOver : C ⥤ Over S) (T : C)

/-! ### The coordinate algebras of the objects over a fixed object -/

/-- The universe-lift isomorphism of a commutative ring, as a morphism of `CommRingCat`. -/
def uliftHom (R : CommRingCat.{u}) : CommRingCat.of (ULift.{u} R) ⟶ R :=
  CommRingCat.ofHom (ULift.ringEquiv (R := R)).toRingHom

/-- The coordinate rings of the objects over `T`, as rings under the coordinate ring of `T`. -/
def gammaUnder : (Over T)ᵒᵖ ⥤ Under (Scheme.Γ.obj (op (toOver.obj T).left)) :=
  (Over.post (toOver ⋙ Over.forget S)).op ⋙
    (Under.opEquivOpOver ((toOver ⋙ Over.forget S).obj T)).inverse ⋙
      Under.post Scheme.Γ

/-- The coordinate rings of the objects over `T`, as algebras over the universe lift of `Γ(T, 𝒪)`,
the base ring of `AlgebraicTopology.algebraMapArrow`. -/
def gammaAlg :
    (Over T)ᵒᵖ ⥤ CommAlgCat.{u} (ULift.{u} (Scheme.Γ.obj (op (toOver.obj T).left))) :=
  gammaUnder S toOver T ⋙ Under.map (uliftHom (Scheme.Γ.obj (op (toOver.obj T).left))) ⋙
    (commAlgCatEquivUnder
      (CommRingCat.of (ULift.{u} (Scheme.Γ.obj (op (toOver.obj T).left))))).inverse

/-! ### The coefficient comparison -/

/-- The sections of `Fᵃ` over `T`. An abbreviation, so that their module structure is found. -/
abbrev coeffModule : Type u := (associatedPresheaf S F toOver).obj (op T)

/-- The coordinate ring of `T`, in the form that `DCAG.Sites.gammaAlg` has. An abbreviation, so that
its ring structure is found. -/
abbrev coeffBase : Type u := Scheme.Γ.obj (op (toOver.obj T).left)

/-- The sections of `Fᵃ` over an object are a module over its coordinate ring, in the form
`Scheme.Γ.obj`. -/
instance instModuleCoeff (X : C) :
    Module (Scheme.Γ.obj (op (toOver.obj X).left) : Type u)
      ((associatedPresheaf S F toOver).obj (op X) : Type u) :=
  associatedPresheafModule S F toOver (op X)

/-- The sections of `Fᵃ` over an object are a module over its coordinate ring, in the form `Γ(-,
⊤)`. -/
instance instModuleCoeffSections (X : C) :
    Module (Γ((toOver.obj X).left, ⊤) : Type u)
      ((associatedPresheaf S F toOver).obj (op X) : Type u) :=
  associatedPresheafModule S F toOver (op X)

/-- The sections of `Fᵃ` over an object `Z` over `T` are a module over its coordinate algebra. -/
instance instModuleGammaAlg (Z : (Over T)ᵒᵖ) :
    Module (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u)
      ((associatedPresheaf S F toOver).obj (op Z.unop.left) : Type u) :=
  associatedPresheafModule S F toOver (op Z.unop.left)

/-- The functor `A ↦ A ⊗ Fᵃ(T)` from algebras over the lifted ring `Γ(T, 𝒪)` to abelian groups. An
abbreviation, since it is only a name for the composite. -/
abbrev coeffFunctor :
    CommAlgCat.{u} (ULift.{u} (coeffBase S toOver T)) ⥤ AddCommGrpCat.{u} :=
  tensorModuleFunctor (ULift.{u} (coeffBase S toOver T)) (coeffModule S F toOver T) ⋙
    ModuleCat.restrictScalars
        (algebraMap (coeffBase S toOver T) (ULift.{u} (coeffBase S toOver T))) ⋙
      forget₂ (ModuleCat.{u} (coeffBase S toOver T)) AddCommGrpCat.{u}

/-- The restriction `Fᵃ(T) ⟶ Fᵃ(Z)` for an object `Z` over `T`. An abbreviation, since it is only a
name for a value of `Fᵃ`. -/
abbrev coeffRestrict (Z : (Over T)ᵒᵖ) :
    (associatedPresheaf S F toOver).obj (op T) ⟶
      (associatedPresheaf S F toOver).obj (op Z.unop.left) :=
  (associatedPresheaf S F toOver).map Z.unop.hom.op

omit [F.IsQuasicoherent] in
/-- The restriction `Fᵃ(T) ⟶ Fᵃ(Z)` is semilinear over the structure map of the coordinate algebra.
-/
theorem coeffRestrict_smul (Z : (Over T)ᵒᵖ) (c : ULift.{u} (coeffBase S toOver T))
    (m : coeffModule S F toOver T) :
    coeffRestrict S F toOver T Z (c • m) =
      algebraMap (ULift.{u} (coeffBase S toOver T))
          (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u) c •
        coeffRestrict S F toOver T Z m :=
  associatedPresheaf_map_smul S F toOver Z.unop.hom.op c.down m

omit [F.IsQuasicoherent] in
/-- The restriction maps of `Fᵃ` are semilinear for the coordinate algebras. -/
theorem coeffMap_smul {Z Z' : (Over T)ᵒᵖ} (g : Z ⟶ Z')
    (a : (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
    (x : ((associatedPresheaf S F toOver).obj (op Z.unop.left) : Type u)) :
    (associatedPresheaf S F toOver).map g.unop.left.op (a • x) =
      (gammaAlg S toOver T).map g a •
        (associatedPresheaf S F toOver).map g.unop.left.op x :=
  associatedPresheaf_map_smul S F toOver g.unop.left.op a x

/-- The biadditive map `(a, m) ↦ a • m|_Z`. -/
def coeffBilin (Z : (Over T)ᵒᵖ) :
    (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u) →+
      (coeffModule S F toOver T →+
        ((associatedPresheaf S F toOver).obj (op Z.unop.left) : Type u)) where
  toFun a :=
    { toFun := fun m ↦ a • coeffRestrict S F toOver T Z m
      map_zero' := by simp only [map_zero, smul_zero]
      map_add' := fun x y ↦ by simp only [map_add, smul_add] }
  map_zero' := AddMonoidHom.ext fun m ↦ zero_smul _ _
  map_add' a b := AddMonoidHom.ext fun m ↦ add_smul _ _ _

omit [F.IsQuasicoherent] in
/-- The map `(a, m) ↦ a • m|_Z` is balanced over the base ring. -/
theorem coeffBilin_balanced (Z : (Over T)ᵒᵖ) (c : ULift.{u} (coeffBase S toOver T))
    (a : (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
    (m : coeffModule S F toOver T) :
    coeffBilin S F toOver T Z (c • a) m = coeffBilin S F toOver T Z a (c • m) := by
  change (c • a) • coeffRestrict S F toOver T Z m =
    a • coeffRestrict S F toOver T Z (c • m)
  rw [coeffRestrict_smul, Algebra.smul_def, smul_smul, mul_comm]

/-- Two additive maps out of a tensor product agree if they agree on the generators. -/
theorem addHom_ext_tmul {Rr Mm : Type u} {Nn Pp : Type*} [CommRing Rr]
    [AddCommGroup Mm] [Module Rr Mm] [AddCommGroup Nn] [Module Rr Nn] [AddCommGroup Pp]
    {f h : Mm ⊗[Rr] Nn →+ Pp} (hfh : ∀ a m, f (a ⊗ₜ[Rr] m) = h (a ⊗ₜ[Rr] m)) : f = h := by
  refine AddMonoidHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a m => exact hfh a m
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The comparison `Γ(Z, 𝒪) ⊗ Fᵃ(T) ⟶ Fᵃ(Z)` at one object `Z` over `T`. -/
def tensorToSectionsApp (Z : (Over T)ᵒᵖ) :
    (gammaAlg S toOver T ⋙ coeffFunctor S F toOver T).obj Z ⟶
      ((Over.forget T).op ⋙ associatedPresheaf S F toOver).obj Z :=
  AddCommGrpCat.ofHom (TensorProduct.liftAddHom (coeffBilin S F toOver T Z)
    (coeffBilin_balanced S F toOver T Z))

omit [F.IsQuasicoherent] in
/-- The comparison sends `a ⊗ m` to `a • m|_Z`. -/
theorem tensorToSectionsApp_tmul (Z : (Over T)ᵒᵖ)
    (a : (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
    (m : coeffModule S F toOver T) :
    tensorToSectionsApp S F toOver T Z (a ⊗ₜ[ULift.{u} (coeffBase S toOver T)] m) =
      a • coeffRestrict S F toOver T Z m :=
  rfl

omit [F.IsQuasicoherent] in
/-- The structure maps of the source of the comparison act on the first factor. -/
theorem coeffFunctor_map_tmul {Z Z' : (Over T)ᵒᵖ} (g : Z ⟶ Z')
    (a : (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
    (m : coeffModule S F toOver T) :
    (gammaAlg S toOver T ⋙ coeffFunctor S F toOver T).map g
        (a ⊗ₜ[ULift.{u} (coeffBase S toOver T)] m) =
      (gammaAlg S toOver T).map g a ⊗ₜ[ULift.{u} (coeffBase S toOver T)] m :=
  rfl

omit [F.IsQuasicoherent] in
/-- The comparison is natural, on generators. -/
theorem tensorToSectionsApp_naturality {Z Z' : (Over T)ᵒᵖ} (g : Z ⟶ Z')
    (a : (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
    (m : coeffModule S F toOver T) :
    tensorToSectionsApp S F toOver T Z'
        ((gammaAlg S toOver T).map g a ⊗ₜ[ULift.{u} (coeffBase S toOver T)] m) =
      (associatedPresheaf S F toOver).map g.unop.left.op
        (tensorToSectionsApp S F toOver T Z (a ⊗ₜ[ULift.{u} (coeffBase S toOver T)] m)) := by
  rw [tensorToSectionsApp_tmul, tensorToSectionsApp_tmul, coeffMap_smul]
  congr 1
  simp only [coeffRestrict, ← ConcreteCategory.comp_apply,
    ← (associatedPresheaf S F toOver).map_comp, ← op_comp, Over.w g.unop]

/-- The comparison `Γ(Z, 𝒪) ⊗ Fᵃ(T) ⟶ Fᵃ(Z)`, `a ⊗ m ↦ a • m|_Z`, natural in `Z`. -/
def tensorToSections :
    gammaAlg S toOver T ⋙ coeffFunctor S F toOver T ⟶
      (Over.forget T).op ⋙ associatedPresheaf S F toOver where
  app Z := tensorToSectionsApp S F toOver T Z
  naturality Z Z' g := by
    apply AddCommGrpCat.hom_ext
    refine addHom_ext_tmul (Rr := ULift.{u} (coeffBase S toOver T))
      (Mm := (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
      (Nn := coeffModule S F toOver T)
      (Pp := ((associatedPresheaf S F toOver).obj (op Z'.unop.left) : Type u))
      (fun a m ↦ ?_)
    exact (congrArg (fun y ↦ tensorToSectionsApp S F toOver T Z' y)
        (coeffFunctor_map_tmul S F toOver T g a m)).trans
      (tensorToSectionsApp_naturality S F toOver T g a m)

/-! ### The comparison is an isomorphism at an affine object -/

/-- The full open is contained in the preimage of the full open. -/
theorem top_le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤ := by simp

/-- The map of global functions induced by `f` is `f.appLE ⊤ ⊤`. -/
theorem gammaMap_eq_appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Γ.map f.op).hom = (f.appLE ⊤ ⊤ (top_le_preimage_top f)).hom :=
  congrArg CommRingCat.Hom.hom
    (((Scheme.Hom.appLE_eq_app f).trans (Scheme.Γ_map_op f).symm).symm)

/-- Tensoring over the universe lift of a ring is tensoring over the ring. The module structures
over the ring are explicit, since those over the lift have to be the induced ones. -/
def uliftBaseTensorAddEquiv (Rr : Type u) [CommRing Rr] (Aa : Type u) [AddCommGroup Aa]
    (Mm : Type*) [AddCommGroup Mm] (iA : Module Rr Aa) (iM : Module Rr Mm) :
    letI := iA
    letI := iM
    (@TensorProduct (ULift.{u} Rr) _ Aa Mm _ _ ULift.module ULift.module) ≃+
      (Aa ⊗[Rr] Mm) := by
  letI := iA
  letI := iM
  letI : Module (ULift.{u} Rr) Aa := ULift.module
  letI : Module (ULift.{u} Rr) Mm := ULift.module
  haveI : SMulCommClass Rr (ULift.{u} Rr) Aa := ⟨fun r c a ↦ smul_comm r c.down a⟩
  haveI : SMulCommClass (ULift.{u} Rr) Rr Aa := ⟨fun c r a ↦ smul_comm c.down r a⟩
  haveI : TensorProduct.CompatibleSMul Rr (ULift.{u} Rr) Aa Mm :=
    ⟨fun c a m ↦ TensorProduct.smul_tmul c.down a m⟩
  haveI : TensorProduct.CompatibleSMul (ULift.{u} Rr) Rr Aa Mm :=
    ⟨fun r a m ↦ TensorProduct.smul_tmul (ULift.up.{u} r) a m⟩
  exact (TensorProduct.equivOfCompatibleSMul Rr (ULift.{u} Rr) Rr Aa Mm).toAddEquiv

section AffineBaseChange

variable {B W : Scheme.{u}} [IsAffine B] [IsAffine W] (N : B.Modules) [N.IsQuasicoherent]
  (q : W ⟶ B)

/-- **Stacks 02KH** in degree zero: for a morphism `q : W ⟶ B` of affine schemes and a
quasi-coherent module `N` on `B`, the global sections of `q⁺ N` are the base change of those of `N`,
along any ring map equal to `q.appLE ⊤ ⊤`. -/
def affineBaseChangeIsoOfEq (φ : Γ(B, ⊤) →+* Γ(W, ⊤))
    (hφ : φ = (q.appLE ⊤ ⊤ (top_le_preimage_top q)).hom) :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of Γ(B, ⊤) Γ(N, ⊤)) ≅
      ModuleCat.of Γ(W, ⊤) Γ((Scheme.Modules.pullback q).obj N, ⊤) := by
  subst hφ
  exact affinePullbackSectionsBaseChangeIso q N (isAffineOpen_top B) (isAffineOpen_top W)
    (top_le_preimage_top q)

/-- `DCAG.Sites.affineBaseChangeIsoOfEq` sends `1 ⊗ m` to the pullback of `m`. -/
theorem affineBaseChangeIsoOfEq_one_tmul (φ : Γ(B, ⊤) →+* Γ(W, ⊤))
    (hφ : φ = (q.appLE ⊤ ⊤ (top_le_preimage_top q)).hom) (m : Γ(N, ⊤)) :
    (affineBaseChangeIsoOfEq N q φ hφ).hom ((1 : Γ(W, ⊤)) ⊗ₜ[Γ(B, ⊤), φ] m) =
      Scheme.Modules.pullbackSection q N ⊤ ⊤ (top_le_preimage_top q) m := by
  subst hφ
  exact affinePullbackSectionsBaseChangeIso_one_tmul q N (isAffineOpen_top B)
    (isAffineOpen_top W) (top_le_preimage_top q) m

/-- `DCAG.Sites.affineBaseChangeIsoOfEq` on a generator `a ⊗ m`. -/
theorem affineBaseChangeIsoOfEq_tmul (φ : Γ(B, ⊤) →+* Γ(W, ⊤))
    (hφ : φ = (q.appLE ⊤ ⊤ (top_le_preimage_top q)).hom) (a : Γ(W, ⊤)) (m : Γ(N, ⊤)) :
    (affineBaseChangeIsoOfEq N q φ hφ).hom (a ⊗ₜ[Γ(B, ⊤), φ] m) =
      a • (affineBaseChangeIsoOfEq N q φ hφ).hom ((1 : Γ(W, ⊤)) ⊗ₜ[Γ(B, ⊤), φ] m) := by
  let _ : Algebra (Γ(B, ⊤) : Type u) (Γ(W, ⊤) : Type u) := φ.toAlgebra
  have h1 : (a ⊗ₜ[Γ(B, ⊤), φ] m) = a • ((1 : Γ(W, ⊤)) ⊗ₜ[Γ(B, ⊤), φ] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (congrArg (fun y ↦ (affineBaseChangeIsoOfEq N q φ hφ).hom y) h1).trans
    ((affineBaseChangeIsoOfEq N q φ hφ).hom.hom.map_smul a
      ((1 : Γ(W, ⊤)) ⊗ₜ[Γ(B, ⊤), φ] m))

end AffineBaseChange

/-- The map of coordinate rings of the structure morphism of an object over `T`. An abbreviation,
since it is only a name for a value of `Scheme.Γ`. -/
abbrev coeffRingMap (Z : (Over T)ᵒᵖ) :
    Γ((toOver.obj T).left, ⊤) →+* Γ((toOver.obj Z.unop.left).left, ⊤) :=
  (Scheme.Γ.map (toOver.map Z.unop.hom).left.op).hom

/-- `DCAG.Sites.coeffRingMap` as a value of `appLE`. -/
theorem coeffRingMap_eq (Z : (Over T)ᵒᵖ) :
    coeffRingMap S toOver T Z =
      ((toOver.map Z.unop.hom).left.appLE ⊤ ⊤
        (top_le_preimage_top (toOver.map Z.unop.hom).left)).hom :=
  gammaMap_eq_appLE_top_top _

variable [IsAffine (toOver.obj T).left]

/-- The comparison `Γ(Z, 𝒪) ⊗ Fᵃ(T) ⟶ Fᵃ(Z)` is an isomorphism if `T` and `Z` are affine. -/
theorem isIso_tensorToSectionsApp (Z : (Over T)ᵒᵖ)
    [IsAffine (toOver.obj Z.unop.left).left] :
    IsIso (tensorToSectionsApp S F toOver T Z) := by
  classical
  let iA : Module (Γ((toOver.obj T).left, ⊤) : Type u)
      (Γ((toOver.obj Z.unop.left).left, ⊤) : Type u) :=
    Module.compHom _ (coeffRingMap S toOver T Z)
  let e := sectionsLinearEquivOfIso (pullbackSectionsComparison F (toOver.map Z.unop.hom)) ⊤
  let I := affineBaseChangeIsoOfEq ((Scheme.Modules.pullback (toOver.obj T).hom).obj F)
    (toOver.map Z.unop.hom).left (coeffRingMap S toOver T Z) (coeffRingMap_eq S toOver T Z)
  let E := uliftBaseTensorAddEquiv (Γ((toOver.obj T).left, ⊤))
    (Γ((toOver.obj Z.unop.left).left, ⊤)) (coeffModule S F toOver T) iA
    (instModuleCoeffSections S F toOver T)
  obtain ⟨Ψ, hbij, hΨ⟩ : ∃ Ψ : _ →+ _, Function.Bijective Ψ ∧
      tensorToSectionsApp S F toOver T Z = AddCommGrpCat.ofHom Ψ := by
    refine ⟨e.toLinearMap.toAddMonoidHom.comp
        (I.hom.hom.toAddMonoidHom.comp E.toAddMonoidHom), ?_, ?_⟩
    · exact e.bijective.comp
        ((ConcreteCategory.bijective_of_isIso I.hom).comp E.bijective)
    · apply AddCommGrpCat.hom_ext
      let _ : Module (ULift.{u} (coeffBase S toOver T))
          (Γ((toOver.obj Z.unop.left).left, ⊤) : Type u) :=
        inferInstanceAs (Module (ULift.{u} (coeffBase S toOver T))
          (((gammaAlg S toOver T).obj Z : CommAlgCat.{u} _) : Type u))
      refine addHom_ext_tmul (Rr := ULift.{u} (coeffBase S toOver T))
        (Mm := (Γ((toOver.obj Z.unop.left).left, ⊤) : Type u))
        (Nn := coeffModule S F toOver T)
        (Pp := (((Over.forget T).op ⋙ associatedPresheaf S F toOver).obj Z : Type u))
        (fun a m ↦ ?_)
      have h2 := affineBaseChangeIsoOfEq_tmul _ _ _ (coeffRingMap_eq S toOver T Z) a m
      have h3 := affineBaseChangeIsoOfEq_one_tmul _ _ _ (coeffRingMap_eq S toOver T Z) m
      have h4 := pullbackSectionsComparison_pullbackSection F (toOver.map Z.unop.hom)
        (top_le_preimage_top (toOver.map Z.unop.hom).left) m
      have hstep := (congrArg (fun y ↦ e y) h2).trans
        ((map_smul e a _).trans (congrArg (fun y ↦ a • y) ((congrArg (fun y ↦ e y) h3).trans h4)))
      exact (tensorToSectionsApp_tmul S F toOver T Z a m).trans hstep.symm
  rw [hΨ]
  exact (ConcreteCategory.isIso_iff_bijective _).2 hbij

end DCAG.Sites
