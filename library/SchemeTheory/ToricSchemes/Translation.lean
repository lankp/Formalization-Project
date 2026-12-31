/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.Translation
public import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Characters
public import SchemeTheory.Schemes.SpecRestriction
public import SchemeTheory.ToricSchemes.Fans.Basic
public import SchemeTheory.ToricSchemes.Variety.Basic

/-!
# The translations of a toric variety

A homomorphism `t` from the lattice `M` to the multiplicative group of `k` is a point of the split
torus with character lattice `M`.  The translation by this point multiplies the character `m` by
$t(m)$, and for a stable open subscheme `W` of a toric variety the functions on `W`, restricted to
the torus, form a subalgebra of $k[M]$ that is stable under these translations.

## Main definitions

* `DCAG.Toric.torusPoint`: the point of the split torus given by a homomorphism.
* `DCAG.Toric.restrictTorus`: the restriction of functions from an open subscheme that
  contains the torus to the torus.

## Main results

* `DCAG.Toric.translate_torusPoint_left`: the translation of the torus by a point.
* `DCAG.Toric.IsStable.translate_preimage`: a stable open subscheme is mapped to itself by
  the translations.
* `DCAG.Toric.rescale_mem_range_restrictTorus`: the functions on a stable open subscheme
  are stable under the translations.

## Tags

torus, toric variety, translation
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k]

section Stable

variable {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- A stable open subscheme is its own inverse image under the translations. -/
theorem IsStable.translate_preimage {W : Z.left.Opens} (hW : IsStable T W)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ T) : (ModObj.translate Z t).left ⁻¹ᵁ W = W := by
  have h1 : (ModObj.translate Z t).left ⁻¹ᵁ W = (lift (toUnit Z ≫ t) (𝟙 Z)).left ⁻¹ᵁ
      ((ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W) := by
    rw [← ModObj.lift_smul, Over.comp_left, Scheme.Hom.comp_preimage]
  rw [h1, hW, ← Scheme.Hom.comp_preimage, ← Over.comp_left, lift_snd]
  rfl

end Stable

/-- The open immersion of the torus into a toric variety commutes with the translations. -/
@[reassoc]
theorem mul_id_comp_eq_comp_translate {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]
    (i : T ⟶ Z) [IsToricVariety i] (t : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    ((toUnit T ≫ t) * 𝟙 T) ≫ i = i ≫ ModObj.translate Z t := by
  rw [Hom.mul_def, Category.assoc, IsToricVariety.mul_comp, lift_whiskerLeft_assoc,
    ModObj.comp_translate, Hom.smul_def, Category.id_comp]

variable {M : Type u} [AddCommGroup M]

/-- The point of the split torus with character lattice `M` that is given by a homomorphism `t`
from `M` to the multiplicative monoid of `k`: the value of the character `m` at it is $t(m)$. -/
noncomputable def torusPoint (t : Multiplicative M →* k) :
    𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k M t).toRingHom)) <| by
    refine (Spec.map_comp _ _).symm.trans ?_
    rw [← CommRingCat.ofHom_comp]
    exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
      (AddMonoidAlgebra.lift k k M t).comp_algebraMap).trans (Spec.map_id _)

/-- The translation of the split torus by the point `t` is given by the endomorphism of $k[M]$ that
multiplies the character `m` by $t(m)$. -/
theorem mul_id_torusPoint_left (t : Multiplicative M →* k) :
    ((toUnit (splitTorus k M) ≫ torusPoint t) * 𝟙 (splitTorus k M)).left =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.rescale t).toRingHom) := by
  let a : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
    (Algebra.ofId k _).comp (AddMonoidAlgebra.lift k k M t)
  have h1 : toUnit (splitTorus k M) ≫ torusPoint t = Spec.mapMulEquiv (.toConv a) := by
    ext1
    exact (Spec.map_comp _ _).symm
  have h2 : 𝟙 (splitTorus k M) =
      Spec.mapMulEquiv (.toConv (AlgHom.id k (AddMonoidAlgebra k M))) := by
    ext1
    exact (Spec.map_id _).symm
  have h3 : WithConv.toConv a * .toConv (AlgHom.id k (AddMonoidAlgebra k M)) =
      .toConv (AddMonoidAlgebra.rescale t) := by
    apply WithConv.ofConv_injective
    ext m
    simp [a, AlgHom.convMul_def]
  rw [h1, h2, ← map_mul, h3]
  rfl

variable {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]

/-- The restriction of functions from an open subscheme `W` of `Z` that contains the torus to the
torus. -/
noncomputable def restrictTorus (i : splitTorus k M ⟶ Z) (W : Z.left.Opens)
    (h : ⊤ ≤ i.left ⁻¹ᵁ W) : Γ(Z.left, W) →+* AddMonoidAlgebra k M :=
  (Scheme.Hom.appSpec (A := .of (AddMonoidAlgebra k M)) i.left W h).hom

/-- The open immersion of the torus commutes with the rescaling of the characters on the torus and
the translation of the toric variety. -/
theorem spec_rescale_comp (i : splitTorus k M ⟶ Z) [IsToricVariety i]
    (t : Multiplicative M →* k) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.rescale (k := k) t).toRingHom) ≫ i.left =
      i.left ≫ (ModObj.translate Z (torusPoint t)).left :=
  (congrArg (· ≫ i.left) (mul_id_torusPoint_left t)).symm.trans
    (congrArg (·.left) (mul_id_comp_eq_comp_translate i (torusPoint t)))

/-- The functions on a stable open subscheme that contains the torus are stable under the
translations, as functions on the torus. -/
theorem rescale_mem_range_restrictTorus (i : splitTorus k M ⟶ Z) [IsToricVariety i]
    {W : Z.left.Opens} (hW : IsStable (splitTorus k M) W) (h : ⊤ ≤ i.left ⁻¹ᵁ W)
    (t : Multiplicative M →* k) {f : AddMonoidAlgebra k M}
    (hf : f ∈ (restrictTorus i W h).range) :
    AddMonoidAlgebra.rescale t f ∈ (restrictTorus i W h).range := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨_, congr($(Scheme.Hom.appLE_comp_appSpec (A := .of (AddMonoidAlgebra k M)) i.left h
    (spec_rescale_comp i t) (hW.translate_preimage _).ge) s)⟩

end DCAG.Toric
