/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Toric.Scheme.Affine
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The toric scheme of a fan

For a rational cone `σ` and a commutative ring `R`, the monoid algebra $R[S_σ]$ gives the affine
scheme $U_σ$ over `R`.  A face of `σ` gives an open subscheme.  The toric scheme $X_Δ$ of a fan `Δ`
is glued from the schemes $U_σ$ with $σ ∈ Δ$ along the common faces.

## Main definitions

* `FourierMukai.Toric.toricScheme`: the toric scheme $X_Δ$.
* `FourierMukai.Toric.toricScheme.ι`: the open immersion $U_σ → X_Δ$.
* `FourierMukai.Toric.toricScheme.desc`: morphisms from $X_Δ$.
* `FourierMukai.Toric.toricScheme.toSpec`: the structure morphism $X_Δ → \mathrm{Spec}\,R$.

## Implementation notes

The gluing is Mathlib's: the schemes $U_σ$ form a diagram of open immersions indexed by the ordered
set `Δ`, which is locally directed because $U_σ ∩ U_τ = U_{σ ∩ τ}$ for the faces of a cone, and
$X_Δ$ is its colimit.  The source takes $R = ℤ$; the formation of the toric scheme commutes with the
change of the ring (`FourierMukai.Toric.toricScheme.isPullback_baseChange`).

## References

* [Lan26m] P. Lank, Reminder B.1.
* [Fred Rohrer, *The geometry of toric schemes*, arXiv:1207.0605v2]

## Tags

toric scheme, fan, monoid algebra, gluing
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace FourierMukai.Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M]

variable (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)))

/-- The schemes $U_σ$ for the cones `σ` of a set `Δ`, as a functor on the ordered set `Δ`. -/
@[simps]
noncomputable def affineToricFunctor : Δ ⥤ Scheme.{u} where
  obj σ := affineToricScheme R σ.1
  map f := affineToricMap R (leOfHom f)
  map_id σ := affineToricMap_refl R σ.1
  map_comp f g := (affineToricMap_comp R (leOfHom f) (leOfHom g)).symm

variable [Module.Free ℤ M] [Module.Finite ℤ M]

variable [IsFan Δ]

instance isOpenImmersion_affineToricFunctor_map {σ τ : Δ} (f : τ ⟶ σ) :
    IsOpenImmersion ((affineToricFunctor R Δ).map f) :=
  (IsFan.isRationalCone σ.1 σ.2).isOpenImmersion_affineToricMap R
    (IsFan.isFaceOf_of_le τ.2 σ.2 (leOfHom f))

instance isLocallyDirected_affineToricFunctor :
    (affineToricFunctor R Δ ⋙ Scheme.forget).IsLocallyDirected where
  cond {σ τ ρ} f g x y h := by
    obtain ⟨z, hz, hz'⟩ := (IsFan.isRationalCone ρ.1 ρ.2).exists_affineToricMap_eq
      (IsFan.isFaceOf_of_le σ.2 ρ.2 (leOfHom f)) (IsFan.isFaceOf_of_le τ.2 ρ.2 (leOfHom g)) h
    exact ⟨⟨σ.1 ⊓ τ.1, IsFan.inf_mem σ.2 τ.2⟩, homOfLE (Subtype.coe_le_coe.1 inf_le_left),
      homOfLE (Subtype.coe_le_coe.1 inf_le_right), z, hz, hz'⟩

instance small_of_isFan : Small.{u} Δ :=
  have := (IsFan.finite (Δ := Δ)).to_subtype
  inferInstance

/-- **Reminder B.1** (`remind:cd2-toric`), toric schemes: the toric scheme $X_Δ$ of a fan `Δ` over a
commutative ring `R`, glued from the schemes $U_σ = \mathrm{Spec}\,R[S_σ]$ for $σ ∈ Δ$ along the
open immersions $U_τ → U_σ$ for the faces `τ` of `σ`.

Source statement: "Let $\Delta$ be a fan. The toric scheme $X_\Delta$ is the scheme obtained by
gluing $U_\sigma$ for $\sigma \in \Delta$ along these open immersions."

The source has $R = ℤ$. -/
@[paper Lan26m "remind:cd2-toric" "(toric scheme)"]
noncomputable def toricScheme : Scheme.{u} :=
  colimit (affineToricFunctor R Δ)

namespace toricScheme

/-- The open immersion $U_σ → X_Δ$ for a cone `σ` of the fan `Δ`. -/
noncomputable def ι (σ : Δ) : affineToricScheme R σ.1 ⟶ toricScheme R Δ :=
  colimit.ι (affineToricFunctor R Δ) σ

instance isOpenImmersion_ι (σ : Δ) : IsOpenImmersion (ι R Δ σ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (affineToricFunctor R Δ) σ))

variable {R Δ} in
/-- The morphism from a toric scheme given by morphisms on the open subschemes $U_σ$ that are
compatible with the inclusions of the faces. -/
noncomputable def desc {Y : Scheme.{u}} (f : ∀ σ : Δ, affineToricScheme R σ.1 ⟶ Y)
    (hf : ∀ (σ τ : Δ) (h : τ.1 ≤ σ.1), affineToricMap R h ≫ f σ = f τ) : toricScheme R Δ ⟶ Y :=
  colimit.desc (affineToricFunctor R Δ)
    ⟨Y, { app := f
          naturality := fun τ σ g ↦ (hf σ τ (leOfHom g)).trans (Category.comp_id _).symm }⟩

/-- The structure morphism $X_Δ → \mathrm{Spec}\,R$ of a toric scheme. -/
noncomputable def toSpec : toricScheme R Δ ⟶ Spec (.of R) :=
  desc (fun σ ↦ Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (dualMonoid σ.1)))))
    fun σ τ h ↦ by
      rw [affineToricMap, ← Spec.map_comp]
      congr 1
      ext r
      simp

end toricScheme

end FourierMukai.Toric
