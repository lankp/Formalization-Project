/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/TildeTensorSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.AffineTensor

/-!
# Global sections of a tensor product of quasi-coherent modules on an affine scheme

For quasi-coherent modules `F` and `G` on `Spec R`, the map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)` is an
isomorphism.

## Main definitions

* `AlgebraicGeometry.TildeTensor.gammaTensorMap`: the map, for all modules `F` and `G`.
* `AlgebraicGeometry.TildeTensor.gammaTensorEquiv`: the isomorphism.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
open DCAG.SheafOfModules.TensorStalkRingedSpace

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

universe u

namespace DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F G : SheafOfModules.{u} (structureSheafRing X)) (U : (Opens X.carrier)ᵒᵖ)

variable {X} in
/-- The tensor product of two isomorphisms of sheaves of modules. -/
def tensorSheafMapIso {F F' G G' : SheafOfModules.{u} (structureSheafRing X)}
    (e : F ≅ F') (d : G ≅ G') :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩)).obj (F, G) ≅
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.presheaf, X.IsSheaf⟩)).obj (F', G') :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    ⟨X.presheaf, X.IsSheaf⟩)).mapIso (Iso.prod e d)

/-- The map `F(U) ⊗ G(U) ⟶ (F ⊗ G)(U)` is additive. -/
lemma toTensorSheafSection_add
    (t t' : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    toTensorSheafSection X F G U (t + t') =
      toTensorSheafSection X F G U t + toTensorSheafSection X F G U t' :=
  map_add (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).unit.app
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom t t'

/-- The map `F(U) ⊗ G(U) ⟶ (F ⊗ G)(U)` is linear over `𝒪_X(U)`. -/
lemma toTensorSheafSection_smul (c : X.presheaf.obj U)
    (t : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    toTensorSheafSection X F G U (c • t) =
      (show (DCAG.SheafOfModules.Tensor.ringSheaf
        (⟨X.presheaf, X.IsSheaf⟩ :
          Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).obj.obj U from c) •
        toTensorSheafSection X F G U t :=
  (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).unit.app
    (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom.map_smul c t

end DCAG.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry.TildeTensor

variable {R : CommRingCat.{u}}

/-- A module on `Spec R` as a sheaf of modules on the ringed space.  An abbreviation, since the two
categories agree by unfolding. -/
abbrev modSheaf (F : (Spec R).Modules) :
    SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace) := F

/-- The tensor product of two modules on `Spec R`.  An abbreviation, so that the lemmas on
`sheafTensor` apply. -/
abbrev modTensor (F G : (Spec R).Modules) : (Spec R).Modules :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨((Spec R).toRingedSpace).presheaf, ((Spec R).toRingedSpace).IsSheaf⟩).obj
      (modSheaf F)).obj (modSheaf G))

/-! ### The map on global sections -/

section Map

variable (F G : (Spec R).Modules)

/-- The global section of `F ⊗ G` of a pair of global sections. -/
def gammaTmulG (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) : Γ(modTensor F G, ⊤) :=
  toTensorSheafSection (Spec R).toRingedSpace (modSheaf F) (modSheaf G) (op ⊤)
    (s ⊗ₜ[(Spec R).presheaf.obj (op ⊤)] t)

/-- The global section of `F ⊗ G` is additive in the section of `F`. -/
lemma gammaTmul_add_left (s s' : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTmulG F G (s + s') t = gammaTmulG F G s t + gammaTmulG F G s' t :=
  (congrArg _ (TensorProduct.add_tmul (R := (Spec R).presheaf.obj (op ⊤)) s s' t)).trans
    (toTensorSheafSection_add (Spec R).toRingedSpace (modSheaf F) (modSheaf G) (op ⊤) _ _)

/-- The global section of `F ⊗ G` is additive in the section of `G`. -/
lemma gammaTmul_add_right (s : Γ(F, ⊤)) (t t' : Γ(G, ⊤)) :
    gammaTmulG F G s (t + t') = gammaTmulG F G s t + gammaTmulG F G s t' :=
  (congrArg _ (TensorProduct.tmul_add (R := (Spec R).presheaf.obj (op ⊤)) s t t')).trans
    (toTensorSheafSection_add (Spec R).toRingedSpace (modSheaf F) (modSheaf G) (op ⊤) _ _)

/-- The scalar in `Γ(Spec R, ⊤)` by which `r : R` acts on global sections. -/
private def topScalar (r : R) : (Spec R).presheaf.obj (op ⊤) :=
  ((Spec R).presheaf.map (Opens.leTop ⊤).op).hom (((Scheme.ΓSpecIso R).inv).hom r)

private lemma toTensorSheafSection_topScalar_smul (r : R) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    toTensorSheafSection (Spec R).toRingedSpace (modSheaf F) (modSheaf G) (op ⊤)
      (topScalar r • (s ⊗ₜ[(Spec R).presheaf.obj (op ⊤)] t)) = r • gammaTmulG F G s t :=
  (toTensorSheafSection_smul (Spec R).toRingedSpace (modSheaf F) (modSheaf G) (op ⊤)
    (topScalar r) _).trans
    (Scheme.Modules.smul_Spec_def (M := modTensor F G) r (gammaTmulG F G s t)).symm

/-- The global section of `F ⊗ G` is `R`-linear in the section of `F`. -/
lemma gammaTmul_smul_left (r : R) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTmulG F G (r • s) t = r • gammaTmulG F G s t :=
  (congrArg _ ((congrArg (· ⊗ₜ[(Spec R).presheaf.obj (op ⊤)] t)
    (Scheme.Modules.smul_Spec_def (M := F) r s)).trans (TensorProduct.smul_tmul' _ _ _))).trans
    (toTensorSheafSection_topScalar_smul F G r s t)

/-- The global section of `F ⊗ G` is `R`-linear in the section of `G`. -/
lemma gammaTmul_smul_right (r : R) (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTmulG F G s (r • t) = r • gammaTmulG F G s t :=
  (congrArg _ ((congrArg (s ⊗ₜ[(Spec R).presheaf.obj (op ⊤)] ·)
    (Scheme.Modules.smul_Spec_def (M := G) r t)).trans (TensorProduct.tmul_smul _ _ _))).trans
    (toTensorSheafSection_topScalar_smul F G r s t)

/-- The map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)`. -/
def gammaTensorMap : (Γ(F, ⊤) ⊗[R] Γ(G, ⊤)) →ₗ[R] Γ(modTensor F G, ⊤) :=
  TensorProduct.lift (LinearMap.mk₂ (R : Type u) (gammaTmulG F G)
    (gammaTmul_add_left F G) (gammaTmul_smul_left F G)
    (gammaTmul_add_right F G) (gammaTmul_smul_right F G))

/-- The map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)` sends `s ⊗ t` to the section `gammaTmulG F G s t`. -/
@[simp] lemma gammaTensorMap_tmul (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTensorMap F G (s ⊗ₜ[R] t) = gammaTmulG F G s t := rfl

end Map

/-- A morphism of modules on `Spec R` on global sections, as an `R`-linear map. -/
def gammaMap {F F' : (Spec R).Modules} (φ : F ⟶ F') : Γ(F, ⊤) →ₗ[R] Γ(F', ⊤) :=
  ((moduleSpecΓFunctor (R := R)).map φ).hom

/-- An isomorphism of modules is bijective on global sections. -/
lemma bijective_gammaMap {F F' : (Spec R).Modules} (φ : F ⟶ F') [IsIso φ] :
    Function.Bijective (gammaMap φ) :=
  (ConcreteCategory.isIso_iff_bijective ((moduleSpecΓFunctor (R := R)).map φ)).mp
    (Functor.map_isIso (moduleSpecΓFunctor (R := R)) φ)

/-- The map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)` is natural in `F` and `G`. -/
lemma gammaTensorMap_naturality {F F' G G' : (Spec R).Modules} (φ : F ⟶ F') (ψ : G ⟶ G')
    (x : Γ(F, ⊤) ⊗[R] Γ(G, ⊤)) :
    gammaMap ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Spec R).toRingedSpace).presheaf, ((Spec R).toRingedSpace).IsSheaf⟩)).map
        ((φ, ψ) : (_, _) ⟶ (_, _))) (gammaTensorMap F G x)
      = gammaTensorMap F' G' (TensorProduct.map (gammaMap φ) (gammaMap ψ) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s t =>
    exact tensorSheafMap_app_toTensorSheafSection (Spec R).toRingedSpace
      (modSheaf F) (modSheaf G) (modSheaf F') (modSheaf G') φ ψ ⊤ s t
  | add x y hx hy => simp only [map_add, hx, hy]

/-! ### Quasi-coherent modules -/

/-- For `R`-modules `M` and `N` the map `Γ(M̃) ⊗_R Γ(Ñ) ⟶ Γ(M̃ ⊗ Ñ)` is bijective. -/
lemma bijective_gammaTensorMap_tilde (M N : ModuleCat.{u} R) :
    Function.Bijective (gammaTensorMap (tilde M) (tilde N)) := by
  let e := TensorProduct.congr (tilde.isoTop M).toLinearEquiv (tilde.isoTop N).toLinearEquiv
  let d : ModuleCat.of R (M ⊗[R] N) ≅ (moduleSpecΓFunctor (R := R)).obj
      (modTensor (tilde M) (tilde N)) :=
    tilde.isoTop (ModuleCat.of R (M ⊗[R] N)) ≪≫
      (moduleSpecΓFunctor (R := R)).mapIso (tildeTensorIso R M N)
  have h : (gammaTensorMap (tilde M) (tilde N)).comp e.toLinearMap = d.hom.hom :=
    TensorProduct.ext' fun m n ↦ (tildeTensorIso_hom_tmul R M N m n).symm
  have h' : gammaTensorMap (tilde M) (tilde N) ∘ e = d.toLinearEquiv :=
    congrArg (fun f : _ →ₗ[R] _ ↦ ⇑f) h
  exact (Function.Bijective.of_comp_iff _ e.bijective).mp (h' ▸ d.toLinearEquiv.bijective)

/-- For quasi-coherent modules `F` and `G` on `Spec R`, the map `Γ(F) ⊗_R Γ(G) ⟶ Γ(F ⊗ G)` is
bijective. -/
theorem bijective_gammaTensorMap (F G : (Spec R).Modules) [F.IsQuasicoherent]
    [G.IsQuasicoherent] : Function.Bijective (gammaTensorMap F G) := by
  let e := asIso F.fromTildeΓ
  let d := asIso G.fromTildeΓ
  let i : modTensor _ _ ≅ modTensor F G := tensorSheafMapIso (X := (Spec R).toRingedSpace) e d
  have h : gammaTensorMap F G ∘ TensorProduct.map (gammaMap e.hom) (gammaMap d.hom) =
      gammaMap i.hom ∘ gammaTensorMap _ _ :=
    funext fun x ↦ (gammaTensorMap_naturality e.hom d.hom x).symm
  refine (Function.Bijective.of_comp_iff _ (TensorProduct.congr
    (.ofBijective _ (bijective_gammaMap e.hom))
    (.ofBijective _ (bijective_gammaMap d.hom))).bijective).mp ?_
  exact h ▸ (bijective_gammaMap i.hom).comp (bijective_gammaTensorMap_tilde _ _)

/-- For quasi-coherent modules `F` and `G` on `Spec R`, `Γ(F) ⊗_R Γ(G) ≅ Γ(F ⊗ G)`. -/
def gammaTensorEquiv (F G : (Spec R).Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (Γ(F, ⊤) ⊗[R] Γ(G, ⊤)) ≃ₗ[R] Γ(modTensor F G, ⊤) :=
  LinearEquiv.ofBijective _ (bijective_gammaTensorMap F G)

/-- The isomorphism `Γ(F) ⊗_R Γ(G) ≅ Γ(F ⊗ G)` sends `s ⊗ t` to `gammaTmulG F G s t`. -/
@[simp] lemma gammaTensorEquiv_tmul (F G : (Spec R).Modules) [F.IsQuasicoherent]
    [G.IsQuasicoherent] (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) :
    gammaTensorEquiv F G (s ⊗ₜ[R] t) = gammaTmulG F G s t := rfl

end AlgebraicGeometry.TildeTensor
