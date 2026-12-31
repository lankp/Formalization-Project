/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/TransformedDiagonal/Kunneth.lean and
SituationBoxPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHomGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.TensorPairing

/-!
# Morphisms between external tensor products of vector bundles

Let `X` and `Y` be schemes proper over a field `k`, and let `ℰ`, `ℰ'` on `X` and `𝒢`, `𝒢'` on `Y` be
finite locally free.  Then `(a, b) ↦ a ⊠ b` identifies `Hom(ℰ, ℰ') ⊗ₖ Hom(𝒢, 𝒢')` with
`Hom(ℰ ⊠ 𝒢, ℰ' ⊠ 𝒢')`.  This is the Künneth formula for global sections of
`(ℰ' ⊗ ℰ^∨) ⊠ (𝒢' ⊗ 𝒢^∨)`.

## Main definitions

* `AlgebraicGeometry.unitHomLinearEquiv`: morphisms out of `𝒪_X` are global sections, `k`-linearly.
* `AlgebraicGeometry.dualTensorHomLinearEquiv`: `Hom(P, ℱ) ≃ₗ[k] Γ(X, ℱ ⊗ P^∨)`.
* `AlgebraicGeometry.DiagonalResolution.boxPairing`: the pairing for the terms of a resolution of
  the diagonal.

## Main results

* `AlgebraicGeometry.isTensorPairing_externalTensorProductPairing`: the statement above.
* `AlgebraicGeometry.DiagonalResolution.isTensorPairing_boxPairing`: its case for the terms of a
  resolution of the diagonal.

## References

* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.FiniteLocallyFree DCAG.Cohomology.PerfectComplexes
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

/-! ### Morphisms as global sections -/

section LinearEquivs

variable (k : Type u) [Field k]

/-- Morphisms from the structure sheaf of a scheme over `k` to a module are its global sections,
`k`-linearly. -/
def unitHomLinearEquiv (X : Over (Spec (.of k))) (M : X.left.Modules) :
    letI := modulesLinear k X
    (𝟙_ X.left.Modules ⟶ M) ≃ₗ[k] ↑(globalSectionsOverField k X.hom M) :=
  letI := modulesLinear k X
  { toFun := fun φ ↦ Scheme.Modules.Hom.app φ ⊤ (1 : Γ(X.left, ⊤))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun c φ ↦ by
      rw [RingHom.id_apply]
      change Scheme.Modules.Hom.app ((baseScalar k X c).app _ ≫ φ) ⊤ (1 : Γ(X.left, ⊤)) = _
      exact (φ.val.app (op ⊤)).hom.map_smul (baseRingToSections k X (op ⊤) c)
        (1 : Γ(X.left, ⊤))
    invFun := Scheme.Modules.unitHomEquivTop M
    left_inv := fun φ ↦ (Scheme.Modules.unitHomEquivTop M).apply_symm_apply φ
    right_inv := fun x ↦ (Scheme.Modules.unitHomEquivTop M).symm_apply_apply x }

/-- `Hom(P, ℱ) ≃ₗ[k] Hom(𝒪_X, ℱ ⊗ P^∨)` for a finite locally free `P` on a scheme over `k`. -/
def dualTensorHomLinearEquivHom (X : Over (Spec (.of k))) (P F : X.left.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) P) :
    letI := modulesLinear k X
    (P ⟶ F) ≃ₗ[k] (𝟙_ X.left.Modules ⟶ F ⊗ dualSheaf P) :=
  letI := modulesLinear k X
  { dualTensorHomEquiv X.left P F hP with
    map_add' := dualTensorHomEquiv_add X.left P F hP
    map_smul' := fun c q ↦ dualTensorHomEquiv_smul k X P F hP c q }

/-- `Hom(P, ℱ) ≃ₗ[k] Γ(X, ℱ ⊗ P^∨)` for a finite locally free `P` on a scheme over `k`. -/
def dualTensorHomLinearEquiv (X : Over (Spec (.of k))) (P F : X.left.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) P) :
    letI := modulesLinear k X
    (P ⟶ F) ≃ₗ[k] ↑(globalSectionsOverField k X.hom (F ⊗ dualSheaf P)) :=
  letI := modulesLinear k X
  (dualTensorHomLinearEquivHom k X P F hP).trans (unitHomLinearEquiv k X (F ⊗ dualSheaf P))

variable (X Y : Over (Spec (.of k)))

/-- For finite locally free `ℰ` and `𝒢`, the map
`Hom(ℰ ⊠ 𝒢, ℰ' ⊠ 𝒢') ⟶ Γ(X ×ₖ Y, (ℰ' ⊗ ℰ^∨) ⊠ (𝒢' ⊗ 𝒢^∨))` given by the duality of `ℰ ⊠ 𝒢` and the
interchange of `⊠` and `⊗` is injective. -/
theorem eq_of_app_externalTensorDualTensorHomEquiv_tensorIso_eq
    (E E₂ : X.left.Modules) (G G₂ : Y.left.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.left.ringCatSheaf) G)
    (φ ψ : externalTensorProduct X.hom Y.hom E G ⟶
      externalTensorProduct X.hom Y.hom E₂ G₂)
    (h : Scheme.Modules.Hom.app (N := externalTensorProduct X.hom Y.hom
        (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G))
        (externalTensorDualTensorHomEquiv X.hom Y.hom E G
            (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG φ ≫
          (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom) ⊤
          (1 : Γ(Limits.pullback X.hom Y.hom, ⊤))
        = Scheme.Modules.Hom.app (N := externalTensorProduct X.hom Y.hom
            (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G))
        (externalTensorDualTensorHomEquiv X.hom Y.hom E G
            (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG ψ ≫
          (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom) ⊤
          (1 : Γ(Limits.pullback X.hom Y.hom, ⊤))) :
    φ = ψ := by
  have h' : externalTensorDualTensorHomEquiv X.hom Y.hom E G
          (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG φ ≫
        (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom
      = externalTensorDualTensorHomEquiv X.hom Y.hom E G
          (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG ψ ≫
        (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom :=
    injective_app_one _ _ h
  exact (externalTensorDualTensorHomEquiv X.hom Y.hom E G
      (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG).injective
    ((Iso.homToEquiv
      (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G))).injective h')

/-- That map takes `a ⊠ b` to the external product of the global sections that correspond to `a`
and `b`. -/
theorem app_externalTensorDualTensorHomEquiv_tensorIso_externalTensorProductMap
    (E E₂ : X.left.Modules) (G G₂ : Y.left.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.left.ringCatSheaf) G)
    (a : E ⟶ E₂) (b : G ⟶ G₂) :
    letI := modulesLinear k X
    letI := modulesLinear k Y
    Scheme.Modules.Hom.app (N := externalTensorProduct X.hom Y.hom
        (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G))
        (externalTensorDualTensorHomEquiv X.hom Y.hom E G
          (externalTensorProduct X.hom Y.hom E₂ G₂) hE hG
            (externalTensorProductMap X.hom Y.hom a b) ≫
        (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom) ⊤
        (1 : Γ(Limits.pullback X.hom Y.hom, ⊤))
      = globalBoxSectionMap k X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G)
        (dualTensorHomLinearEquiv k X E E₂ hE a ⊗ₜ[k]
          dualTensorHomLinearEquiv k Y G G₂ hG b) := by
  let := modulesLinear k X
  let := modulesLinear k Y
  refine Eq.trans (app_externalTensorDualTensorHomEquiv_externalTensorProductMap
    X.hom Y.hom E E₂ G G₂ hE hG a b) ?_
  exact app_box_of_unitHom X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G)
    (dualTensorHomEquiv X.left E E₂ hE a) (dualTensorHomEquiv Y.left G G₂ hG b)

end LinearEquivs

/-! ### The Künneth formula -/

/-- For finite locally free `P` and `ℱ` the module `ℱ ⊗ P^∨` is quasi-coherent. -/
private theorem isQuasicoherent_tensor_dualSheaf {X : Scheme.{u}} (P F : X.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) P)
    (hF : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F) :
    (F ⊗ dualSheaf P).IsQuasicoherent := by
  have key (M : X.Modules) (h : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
      M.IsQuasicoherent :=
    have := (isFiniteLocallyFree_iff_algebraicGeometry M).1 h
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree M
  exact @tensorSheaf_isQuasicoherent X.toRingedSpace F (dualSheaf P) (key F hF)
    (key _ (isFiniteLocallyFree_dualSheaf' P hP))

/-- For `X` and `Y` proper over a field `k` and finite locally free `ℰ`, `ℰ'` on `X` and `𝒢`, `𝒢'`
on `Y`, the pairing `(a, b) ↦ a ⊠ b` identifies `Hom(ℰ, ℰ') ⊗ₖ Hom(𝒢, 𝒢')` with `Hom(ℰ ⊠ 𝒢, ℰ' ⊠
𝒢')`. -/
theorem isTensorPairing_externalTensorProductPairing (k : Type u) [Field k]
    (X Y : Over (Spec (.of k))) [IsProper X.hom] [IsProper Y.hom]
    (E E₂ : X.left.Modules) (G G₂ : Y.left.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) E)
    (hE₂ : IsFiniteLocallyFree.{u, u, u} (R := X.left.ringCatSheaf) E₂)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.left.ringCatSheaf) G)
    (hG₂ : IsFiniteLocallyFree.{u, u, u} (R := Y.left.ringCatSheaf) G₂) :
    letI := modulesLinear k X
    letI := modulesLinear k Y
    letI : Linear k (Limits.pullback X.hom Y.hom).Modules :=
      modulesLinear k (externalTensorOver k X Y)
    IsTensorPairing k (E ⟶ E₂) (G ⟶ G₂)
      (FreeAbelianGroup.lift fun p : (E ⟶ E₂) × (G ⟶ G₂) ↦
        externalTensorProductMap X.hom Y.hom p.1 p.2) := by
  let := modulesLinear k X
  let := modulesLinear k Y
  let : Linear k (Limits.pullback X.hom Y.hom).Modules :=
    modulesLinear k (externalTensorOver k X Y)
  have := isQuasicoherent_tensor_dualSheaf E E₂ hE hE₂
  have := isQuasicoherent_tensor_dualSheaf G G₂ hG hG₂
  let e := TensorProduct.congr (dualTensorHomLinearEquiv k X E E₂ hE)
    (dualTensorHomLinearEquiv k Y G G₂ hG)
  refine .of_injective_of_bijective (fun φ ↦ Scheme.Modules.Hom.app
      (N := externalTensorProduct X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G))
      (externalTensorDualTensorHomEquiv X.hom Y.hom E G _ hE hG φ ≫
        (externalTensorProductTensorIso X.hom Y.hom E₂ (dualSheaf E) G₂ (dualSheaf G)).hom) ⊤
      (1 : Γ(Limits.pullback X.hom Y.hom, ⊤)))
    ((globalBoxSectionMap k X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G)).comp
      e.toLinearMap).toAddMonoidHom (fun φ ψ ↦ ?_) (fun φ ψ h ↦ ?_)
    ((bijective_globalBoxSectionMap_of_isProper k X.hom Y.hom
      (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G)).comp e.bijective) fun a b ↦ ?_
  · refine (congrArg (fun z : 𝟙_ (Limits.pullback X.hom Y.hom).Modules ⟶ externalTensorProduct
      X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G) ↦ Scheme.Modules.Hom.app z ⊤
        (1 : Γ(Limits.pullback X.hom Y.hom, ⊤))) ?_).trans (app_one_add _ _)
    rw [externalTensorDualTensorHomEquiv_add]
    exact Preadditive.add_comp _ _ _ _ _ _
  · exact eq_of_app_externalTensorDualTensorHomEquiv_tensorIso_eq k X Y E E₂ G G₂ hE hG φ ψ h
  · rw [FreeAbelianGroup.lift_apply_of]
    dsimp only
    refine (app_externalTensorDualTensorHomEquiv_tensorIso_externalTensorProductMap
      k X Y E E₂ G G₂ hE hG a b).trans ?_
    exact congrArg (globalBoxSectionMap k X.hom Y.hom (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G))
      (TensorProduct.congr_tmul _ _ a b).symm

/-! ### The terms of a resolution of the diagonal -/

namespace DiagonalResolution

/-- The pairs of a morphism `ℰᵢ ⟶ ℰⱼ` and a morphism `𝒢ᵢ ⟶ 𝒢ⱼ` between the factors of a resolution
of the diagonal. -/
abbrev FactorPair {A : Type u} [CommRing A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    (R : DiagonalResolution f) (i j : ℕ) : Type u :=
  (R.left i ⟶ R.left j) × (R.right i ⟶ R.right j)

/-- The additive map from the free abelian group on the pairs `(a, b)` to
`Hom(ℰᵢ ⊠ 𝒢ᵢ, ℰⱼ ⊠ 𝒢ⱼ)` that takes `(a, b)` to `a ⊠ b`. -/
def boxPairing {A : Type u} [CommRing A] {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    (R : DiagonalResolution f) (i j : ℕ) :
    FreeAbelianGroup (R.FactorPair i j) →+ (R.boxTerm i ⟶ R.boxTerm j) :=
  FreeAbelianGroup.lift fun p ↦ externalTensorProductMap f f p.1 p.2

/-- For a resolution of the diagonal of a scheme proper over a field `k`, the pairing
`(a, b) ↦ a ⊠ b` identifies `Hom(ℰᵢ, ℰⱼ) ⊗ₖ Hom(𝒢ᵢ, 𝒢ⱼ)` with `Hom(ℰᵢ ⊠ 𝒢ᵢ, ℰⱼ ⊠ 𝒢ⱼ)`. -/
theorem isTensorPairing_boxPairing {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [IsProper X.hom] (R : DiagonalResolution X.hom) (i j : ℕ) :
    letI := modulesLinear k X
    IsTensorPairing k (R.left i ⟶ R.left j) (R.right i ⟶ R.right j) (R.boxPairing i j) :=
  isTensorPairing_externalTensorProductPairing k X X (R.left i) (R.left j) (R.right i)
    (R.right j)
    ((isFiniteLocallyFree_iff_algebraicGeometry (R.left i)).2 (R.left_finiteLocallyFree i))
    ((isFiniteLocallyFree_iff_algebraicGeometry (R.left j)).2 (R.left_finiteLocallyFree j))
    ((isFiniteLocallyFree_iff_algebraicGeometry (R.right i)).2 (R.right_finiteLocallyFree i))
    ((isFiniteLocallyFree_iff_algebraicGeometry (R.right j)).2 (R.right_finiteLocallyFree j))

end DiagonalResolution

end AlgebraicGeometry
