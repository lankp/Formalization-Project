/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The residue field under a local homomorphism with trivial closed fibre

Let $f \colon R \to S$ be a local homomorphism of local rings with residue fields $k_R$, $k_S$.
The residue field map $k_R \to k_S$ is $R$-linear; if $\mathfrak m_R S = \mathfrak m_S$, then
$S \otimes_R k_R \cong k_S$ as $S$-modules, and if $k_R \to k_S$ is surjective, then $k_S$,
as an $R$-module, is isomorphic to $k_R$.

## Main definitions

* `IsLocalRing.extendScalarsResidueFieldIso`: $S \otimes_R k_R \cong k_S$.
* `IsLocalRing.restrictScalarsResidueFieldIso`: $k_S \cong k_R$ over $R$.

## Tags

local ring, residue field, base change
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings

namespace IsLocalRing

variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  (f : R →+* S) [IsLocalHom f]

/-- The map of residue fields $k_R \to k_S$ induced by a local homomorphism `f : R →+* S`, as a
morphism of `R`-modules. -/
noncomputable def residueFieldMapRestrictScalars :
    ModuleCat.of R (ResidueField R) ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ResidueField S)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ResidueField S)))
    { toFun := fun x ↦ ResidueField.map f x
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        obtain ⟨x, rfl⟩ := residue_surjective x
        change ResidueField.map f (residue R (r * x)) = residue S (f r * f x)
        rw [ResidueField.map_residue, map_mul] }

/-- The morphism of $R$-modules $k_R \to k_S$ of a local homomorphism $f \colon R \to S$ is the map
of residue fields induced by $f$. -/
@[simp]
theorem residueFieldMapRestrictScalars_apply (x : ResidueField R) :
    (residueFieldMapRestrictScalars f).hom x = ResidueField.map f x := rfl

/-- For a local homomorphism `f : R →+* S` inducing a surjection of residue fields, the residue
field of `S`, as an `R`-module, is isomorphic to the residue field of `R`. -/
noncomputable def restrictScalarsResidueFieldIso (hk : Function.Surjective (ResidueField.map f)) :
    (ModuleCat.restrictScalars f).obj (ModuleCat.of S (ResidueField S)) ≅
      ModuleCat.of R (ResidueField R) :=
  have : IsIso (residueFieldMapRestrictScalars f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(ResidueField.map f).injective, hk⟩
  (asIso (residueFieldMapRestrictScalars f)).symm

/-- The morphism of `S`-modules $S \otimes_R k_R \to k_S$, $s \otimes x \mapsto s x$, for a local
homomorphism `f : R →+* S`. -/
noncomputable def extendScalarsResidueFieldHom :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)) ⟶
      ModuleCat.of S (ResidueField S) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm (residueFieldMapRestrictScalars f)

/-- The morphism $S \otimes_R k_R \to k_S$ of a local homomorphism $f \colon R \to S$ sends
$1 \otimes x$ to the image of $x$ under the map of residue fields. -/
theorem extendScalarsResidueFieldHom_one_tmul (x : ResidueField R) :
    (extendScalarsResidueFieldHom f).hom ((1 : S) ⊗ₜ[R,f] x) = ResidueField.map f x := by
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := f)
    (φ := extendScalarsResidueFieldHom f) x
  rw [extendScalarsResidueFieldHom, Equiv.apply_symm_apply] at h
  exact h.symm

omit [IsLocalRing S] [IsLocalHom f] in
/-- For a ring homomorphism $f \colon R \to S$ from a local ring, the element $s \otimes \bar r$ of
$S \otimes_R k_R$ is $s f(r) \otimes 1$, for $s \in S$ and $r \in R$ with class $\bar r$ in
$k_R$. -/
theorem tmul_residue_eq_mul_tmul_one (s : S) (r : R) :
    (s ⊗ₜ[R,f] residue R r : (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R))) =
      (s * f r) ⊗ₜ[R,f] (1 : ResidueField R) := by
  let := f.toAlgebra
  have h := TensorProduct.smul_tmul (R := R) (R' := R) r s (1 : ResidueField R)
  have h1 : r • (1 : ResidueField R) = residue R r :=
    (Algebra.algebraMap_eq_smul_one r).symm
  rw [h1] at h
  rw [mul_comm]
  exact h.symm

/-- The morphism $S \otimes_R k_R \to k_S$ of a local homomorphism $f \colon R \to S$ sends
$s \otimes x$ to the product of the class of $s$ and the image of $x$ under the map of residue
fields. -/
@[simp]
theorem extendScalarsResidueFieldHom_tmul (s : S) (x : ResidueField R) :
    (extendScalarsResidueFieldHom f).hom (s ⊗ₜ[R,f] x) =
      residue S s * ResidueField.map f x := by
  have h := ModuleCat.ExtendScalars.smul_tmul f (M := ModuleCat.of R (ResidueField R)) s 1 x
  rw [mul_one] at h
  exact (congrArg (extendScalarsResidueFieldHom f).hom h.symm).trans
    (((extendScalarsResidueFieldHom f).hom.map_smul s _).trans
      (congrArg (s • ·) (extendScalarsResidueFieldHom_one_tmul f x)))

/-- The `S`-linear map $S \to S \otimes_R k_R$, $s \mapsto s \otimes 1$. -/
noncomputable def toExtendScalarsResidueField :
    S →ₗ[S] (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)) :=
  LinearMap.toSpanSingleton S _ ((1 : S) ⊗ₜ[R,f] (1 : ResidueField R))

omit [IsLocalRing S] [IsLocalHom f] in
/-- The $S$-linear map $S \to S \otimes_R k_R$ sends $s$ to $s \otimes 1$. -/
@[simp]
theorem toExtendScalarsResidueField_apply (s : S) :
    toExtendScalarsResidueField f s = s ⊗ₜ[R,f] (1 : ResidueField R) := by
  have h := ModuleCat.ExtendScalars.smul_tmul f (M := ModuleCat.of R (ResidueField R))
    s 1 (1 : ResidueField R)
  rw [mul_one] at h
  exact h

/-- The morphism of `S`-modules $k_S \to S \otimes_R k_R$, $\bar s \mapsto s \otimes 1$, for a
local homomorphism `f : R →+* S` with $\mathfrak m_R S = \mathfrak m_S$. -/
noncomputable def residueFieldToExtendScalars
    (hm : (maximalIdeal R).map f = maximalIdeal S) :
    ModuleCat.of S (ResidueField S) ⟶
      (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)) :=
  ModuleCat.ofHom (X := ModuleCat.of S (ResidueField S))
    (Y := (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)))
    ((maximalIdeal S).liftQ (toExtendScalarsResidueField f) (by
        rw [← hm, Ideal.map_le_iff_le_comap]
        intro r hr
        have h := tmul_residue_eq_mul_tmul_one f 1 r
        rw [one_mul, (residue_eq_zero_iff r).mpr hr] at h
        exact (toExtendScalarsResidueField_apply f (f r)).trans
          (h.symm.trans (TensorProduct.tmul_zero _ _))))

omit [IsLocalHom f] in
/-- If $\mathfrak m_R S = \mathfrak m_S$, the morphism $k_S \to S \otimes_R k_R$ sends the class of
$s \in S$ to $s \otimes 1$. -/
@[simp]
theorem residueFieldToExtendScalars_residue (hm : (maximalIdeal R).map f = maximalIdeal S)
    (s : S) : (residueFieldToExtendScalars f hm).hom (residue S s) =
      s ⊗ₜ[R,f] (1 : ResidueField R) :=
  toExtendScalarsResidueField_apply f s

/-- For a local homomorphism `f : R →+* S` with $\mathfrak m_R S = \mathfrak m_S$, the
`S`-module $S \otimes_R k_R$ is isomorphic to the residue field of `S`. -/
@[simps hom inv]
noncomputable def extendScalarsResidueFieldIso (hm : (maximalIdeal R).map f = maximalIdeal S) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (ResidueField R)) ≅
      ModuleCat.of S (ResidueField S) where
  hom := extendScalarsResidueFieldHom f
  inv := residueFieldToExtendScalars f hm
  hom_inv_id := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    obtain ⟨r, rfl⟩ := residue_surjective x
    have h1 := extendScalarsResidueFieldHom_one_tmul f (residue R r)
    rw [ResidueField.map_residue] at h1
    have h2 := tmul_residue_eq_mul_tmul_one f 1 r
    rw [one_mul] at h2
    exact (congrArg (residueFieldToExtendScalars f hm).hom h1).trans
      ((residueFieldToExtendScalars_residue f hm (f r)).trans h2.symm)
  inv_hom_id := by
    ext x
    obtain ⟨s, rfl⟩ := residue_surjective x
    have h1 := extendScalarsResidueFieldHom_tmul f s (1 : ResidueField R)
    rw [map_one, mul_one] at h1
    exact (congrArg (extendScalarsResidueFieldHom f).hom
      (residueFieldToExtendScalars_residue f hm s)).trans h1

end IsLocalRing
