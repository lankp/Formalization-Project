/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/ProjPoly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# `Proj` of a polynomial ring, and reindexing the variables

A bijection of index types induces an isomorphism of the `Proj`s of the polynomial rings, graded by
total degree.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial

universe t w v u

/-- If `g ∘ f` is the identity of a graded ring, then so is the composite of the induced morphisms
of its `Proj`. -/
theorem AlgebraicGeometry.Proj.map_comp_map_eq_id {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] {f : 𝒜 →+*ᵍ ℬ} {g : ℬ →+*ᵍ 𝒜}
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (h : g.comp f = GradedRingHom.id 𝒜) :
    Proj.map g hg ≫ Proj.map f hf = 𝟙 _ := by
  rw [← Proj.map_comp]
  simp only [h, Proj.map_id]

namespace DCAG.AlgebraicGeometry.ProjPoly

/-! ### Renaming the variables -/

section General

variable (R : Type u) [CommRing R] {ι : Type v} {κ : Type w}

/-- `MvPolynomial.rename` as a homomorphism of graded rings. -/
noncomputable def renameGradedHom (e : ι → κ) :
    MvPolynomial.homogeneousSubmodule ι R →+*ᵍ MvPolynomial.homogeneousSubmodule κ R where
  toRingHom := (MvPolynomial.rename e).toRingHom
  map_mem hx := MvPolynomial.IsHomogeneous.rename_isHomogeneous hx

/-- `renameGradedHom R e` acts as `MvPolynomial.rename e`. -/
@[simp] theorem renameGradedHom_apply (e : ι → κ) (p : MvPolynomial ι R) :
    renameGradedHom R e p = MvPolynomial.rename e p :=
  rfl

/-- Renaming along `e` and then along `f` is renaming along `f ∘ e`. -/
theorem renameGradedHom_comp {μ : Type t} (e : ι → κ) (f : κ → μ) :
    (renameGradedHom R f).comp (renameGradedHom R e) = renameGradedHom R (f ∘ e) :=
  GradedRingHom.ext fun p ↦ by simp [MvPolynomial.rename_rename]

/-- Renaming along the identity is the identity graded ring homomorphism. -/
theorem renameGradedHom_id :
    renameGradedHom R (id : ι → ι) = GradedRingHom.id _ :=
  GradedRingHom.ext fun p ↦ by simp

variable [GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule κ R)]

/-- For a bijection of index types, the irrelevant ideal of the target lies in the image of that of
the source. -/
theorem irrelevant_le_map_renameGradedHom (e : ι ≃ κ) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule κ R) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)).map
        (renameGradedHom R (e : ι → κ)) := by
  apply (HomogeneousIdeal.irrelevant_le _).2
  intro i hi x hx
  have hy : MvPolynomial.rename (e.symm : κ → ι) x ∈
      MvPolynomial.homogeneousSubmodule ι R i :=
    MvPolynomial.IsHomogeneous.rename_isHomogeneous hx
  have hxy : renameGradedHom R (e : ι → κ) (MvPolynomial.rename (e.symm : κ → ι) x) = x := by
    rw [renameGradedHom_apply, MvPolynomial.rename_rename]
    simp
  rw [← hxy]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ hi hy)

end General

section OneUniverse

variable (R : Type u) [CommRing R] {ι κ : Type v}
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule κ R)]

/-- A bijection of index types induces an isomorphism of the two `Proj`s. -/
noncomputable def projIsoOfEquiv (e : ι ≃ κ) :
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι R) ≅
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule κ R) := by
  refine ⟨AlgebraicGeometry.Proj.map (renameGradedHom R (e.symm : κ → ι))
      (irrelevant_le_map_renameGradedHom R e.symm),
    AlgebraicGeometry.Proj.map (renameGradedHom R (e : ι → κ))
      (irrelevant_le_map_renameGradedHom R e),
    AlgebraicGeometry.Proj.map_comp_map_eq_id _ _ ?_,
    AlgebraicGeometry.Proj.map_comp_map_eq_id _ _ ?_⟩ <;>
    rw [renameGradedHom_comp]
  · exact (congrArg _ (funext e.symm_apply_apply)).trans (renameGradedHom_id R)
  · exact (congrArg _ (funext e.apply_symm_apply)).trans (renameGradedHom_id R)

end OneUniverse

/-! ### Reindexing across universes: stripping a `ULift` from the index type -/

section ULiftIndex

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `Proj` of the polynomial ring with the variables indexed by `ULift.{u} (Fin (n + 1))` is
isomorphic to that with the variables indexed by `Fin (n + 1)`. -/
noncomputable def projIsoULiftIndex :
    AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) R) ≅
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  refine ⟨AlgebraicGeometry.Proj.map
      (renameGradedHom R ((Equiv.ulift.{u, 0}).symm : Fin (n + 1) → ULift.{u} (Fin (n + 1))))
      (irrelevant_le_map_renameGradedHom R (Equiv.ulift.{u, 0}).symm),
    AlgebraicGeometry.Proj.map
      (renameGradedHom R (Equiv.ulift.{u, 0} : ULift.{u} (Fin (n + 1)) → Fin (n + 1)))
      (irrelevant_le_map_renameGradedHom R Equiv.ulift.{u, 0}),
    AlgebraicGeometry.Proj.map_comp_map_eq_id _ _ ?_,
    AlgebraicGeometry.Proj.map_comp_map_eq_id _ _ ?_⟩ <;>
    rw [renameGradedHom_comp]
  · exact (congrArg _ (funext Equiv.ulift.{u, 0}.symm_apply_apply)).trans (renameGradedHom_id R)
  · exact (congrArg _ (funext Equiv.ulift.{u, 0}.apply_symm_apply)).trans (renameGradedHom_id R)

/-- The forward map of `projIsoULiftIndex` is induced by renaming along `Equiv.ulift.symm`. -/
@[simp] theorem projIsoULiftIndex_hom :
    (projIsoULiftIndex R n).hom = AlgebraicGeometry.Proj.map
      (renameGradedHom R ((Equiv.ulift.{u, 0}).symm : Fin (n + 1) → ULift.{u} (Fin (n + 1))))
      (irrelevant_le_map_renameGradedHom R (Equiv.ulift.{u, 0}).symm) :=
  rfl

/-- The inverse map of `projIsoULiftIndex` is induced by renaming along `Equiv.ulift`. -/
@[simp] theorem projIsoULiftIndex_inv :
    (projIsoULiftIndex R n).inv = AlgebraicGeometry.Proj.map
      (renameGradedHom R (Equiv.ulift.{u, 0} : ULift.{u} (Fin (n + 1)) → Fin (n + 1)))
      (irrelevant_le_map_renameGradedHom R Equiv.ulift.{u, 0}) :=
  rfl

end ULiftIndex

/-! ### The named `Proj`, and the reindexing the Segre embedding needs -/

variable (R : Type u) [CommRing R]

/-- `Proj` of the polynomial ring on the index type `ι`, graded by total degree. -/
noncomputable def projPoly (ι : Type v) : Scheme.{max v u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R) := MvPolynomial.gradedAlgebra
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule ι R)

/-- For the coefficients `ULift ℤ` and the variables indexed by `Fin (k + 1)`, this is the integral
model of projective `k`-space. -/
theorem projPoly_fin (k : ℕ) :
    projPoly (ULift.{u} ℤ) (Fin (k + 1)) = projectiveSpaceAtUniverse.{u} k :=
  rfl

/-- The pairs in `Fin (n + 1) × Fin (m + 1)`, indexed by `Fin (n * m + n + m + 1)`. -/
noncomputable def finProdEquiv (n m : ℕ) :
    Fin (n + 1) × Fin (m + 1) ≃ Fin (n * m + n + m + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

/-- Reindexing the Segre presentation's variables. -/
noncomputable def projPolyProdIso (n m : ℕ) :
    projPoly R (Fin (n + 1) × Fin (m + 1)) ≅ projPoly R (Fin (n * m + n + m + 1)) :=
  letI : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1) × Fin (m + 1)) R) :=
    MvPolynomial.gradedAlgebra
  letI : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n * m + n + m + 1)) R) :=
    MvPolynomial.gradedAlgebra
  projIsoOfEquiv R (finProdEquiv n m)

/-- `Proj` of the polynomial ring on the pairs `(i, j)` is isomorphic to the integral model of
projective `(n * m + n + m)`-space. -/
noncomputable def segreTargetIso (n m : ℕ) :
    projPoly (ULift.{u} ℤ) (Fin (n + 1) × Fin (m + 1)) ≅
      projectiveSpaceAtUniverse.{u} (n * m + n + m) :=
  projPolyProdIso (ULift.{u} ℤ) n m ≪≫ eqToIso (projPoly_fin (n * m + n + m))

end DCAG.AlgebraicGeometry.ProjPoly
