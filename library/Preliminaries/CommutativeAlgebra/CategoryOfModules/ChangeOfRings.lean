/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Extension and restriction of scalars of modules

Complements to `Mathlib.Algebra.Category.ModuleCat.ChangeOfRings` for a homomorphism
`f : S₀ →+* S` of commutative rings: extension of scalars is additive and preserves projective
objects, the counit of the adjunction with restriction of scalars is `s ⊗ y ↦ s • y`, and
`P ↦ S ⊗[S₀] P`, as a functor to `S₀`-modules, preserves projective objects when `S` is
projective over `S₀`.

## Main definitions

* `ModuleCat.ExtendScalars.mk`: the pure tensor `s ⊗ m` of `S ⊗[S₀] M`, with the lemmas that
  compute with it, so that proofs do not unfold the tensor product.

## Main results

* `ModuleCat.ExtendScalars.mk_mul_map`: `(s * f r) ⊗ m = s ⊗ (r • m)`.
* `ModuleCat.ExtendScalars.counit_app_mk`: the counit on pure tensors.
* `ModuleCat.ExtendScalars.homEquiv_symm_mk`: the morphism `S ⊗[S₀] X ⟶ Y` adjoint to
  `g : X ⟶ Y` is `s ⊗ x ↦ s • g x`.
* `ModuleCat.ExtendScalars.isIso_homEquiv_symm_of_surjective`: for `f` surjective, a criterion
  for `S ⊗[S₀] M ⟶ N` to be an isomorphism.
* `ModuleCat.preservesProjectiveObjects_restrictScalars`,
  `ModuleCat.preservesProjectiveObjects_extendScalars_comp_restrictScalars`: restriction of
  scalars, and extension followed by restriction, preserve projective objects when `S` is
  projective over `S₀`.
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings TensorProduct

universe u

namespace ModuleCat

variable {S₀ S : Type u} [CommRing S₀] [CommRing S] (f : S₀ →+* S)

/-- Extension of scalars is an additive functor.  AxiomMath has this as `extendScalars_additive`
(`Preliminaries.MoreOnAlgebra.ExtendScalars.Flat`), which the modules on Mathlib alone cannot
import. -/
instance instAdditiveExtendScalars : (extendScalars.{u, u, u} f).Additive :=
  (extendRestrictScalarsAdj f).left_adjoint_additive

/-- Extension of scalars preserves projective objects.  AxiomMath proves this as a private
lemma of `Preliminaries.MoreOnAlgebra.Tor.ChangeOfRingsSystem`, which the modules on Mathlib alone
cannot import. -/
instance instPreservesProjectiveObjectsExtendScalars :
    (extendScalars.{u, u, u} f).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (extendRestrictScalarsAdj.{u, u, u} f)

/-! ### Pure tensors -/

namespace ExtendScalars

variable {M : ModuleCat.{u} S₀}

/-- The pure tensor `s ⊗ m` of `S ⊗[S₀] M`, additive in `m`. -/
noncomputable def mk (s : S) : M →+ (extendScalars.{u, u, u} f).obj M where
  toFun m := s ⊗ₜ[S₀, f] m
  map_zero' := TensorProduct.tmul_zero _ _
  map_add' := TensorProduct.tmul_add _

/-- The map `m ↦ 1 ⊗ m` from `M` to `S ⊗[S₀] M`.  For a ring `S` with several instances for its
unit, such as a tensor product of algebras, it fixes the one of the commutative ring `S`. -/
noncomputable def mkOne : M →+ (extendScalars.{u, u, u} f).obj M :=
  mk f 1

/-- The additive map `M → S ⊗[S₀] M`, `m ↦ 1 ⊗ m`, has the value `mk f 1 m` at `m`. -/
lemma mkOne_apply (m : M) : mkOne f m = mk f 1 m :=
  rfl

/-- The element `mk f s m` of `S ⊗[S₀] M` is the pure tensor `s ⊗ m`. -/
lemma mk_apply (s : S) (m : M) : mk f s m = s ⊗ₜ[S₀, f] m :=
  rfl

/-- The pure tensor `s ⊗ m` of `S ⊗[S₀] M` is additive in `s`. -/
lemma add_mk (s s' : S) (m : M) : mk f (s + s') m = mk f s m + mk f s' m :=
  TensorProduct.add_tmul _ _ _

/-- The pure tensor `0 ⊗ m` of `S ⊗[S₀] M` is zero. -/
@[simp]
lemma zero_mk (m : M) : mk f 0 m = 0 :=
  TensorProduct.zero_tmul _ _

/-- The pure tensor `s ⊗ m` of `S ⊗[S₀] M` is compatible with differences in `s`. -/
lemma sub_mk (s s' : S) (m : M) : mk f (s - s') m = mk f s m - mk f s' m :=
  TensorProduct.sub_tmul _ _ _

/-- The ring `S` acts on the pure tensors of `S ⊗[S₀] M` through the first factor:
`s • (s' ⊗ m) = (s * s') ⊗ m`. -/
@[simp]
lemma smul_mk (s s' : S) (m : M) : s • mk f s' m = mk f (s * s') m :=
  ExtendScalars.smul_tmul f s s' m

/-- Every element of `S ⊗[S₀] M` is a sum of pure tensors. -/
@[elab_as_elim]
lemma induction_on {motive : (extendScalars.{u, u, u} f).obj M → Prop}
    (z : (extendScalars.{u, u, u} f).obj M) (mk : ∀ s m, motive (mk f s m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z mk add

/-- The map `S ⊗[S₀] M ⟶ S ⊗[S₀] M'` induced by a linear map `g : M ⟶ M'` sends `s ⊗ m` to
`s ⊗ g m`. -/
@[simp]
lemma map_mk {M' : ModuleCat.{u} S₀} (g : M ⟶ M') (s : S) (m : M) :
    (extendScalars.{u, u, u} f).map g (mk f s m) = mk f s (g m) :=
  ExtendScalars.map_tmul f g s m

/-- The unit of the adjunction between extension and restriction of scalars is `m ↦ 1 ⊗ m`. -/
lemma unit_app_apply (m : M) :
    (extendRestrictScalarsAdj.{u, u, u} f).unit.app M m = mk f 1 m :=
  rfl

/-- A scalar of `S₀` moves across the tensor product: `(s * f r) ⊗ m = s ⊗ (r • m)`. -/
lemma mk_mul_map (s : S) (r : S₀) (m : M) : mk f (s * f r) m = mk f s (r • m) := by
  have h := map_smul ((extendRestrictScalarsAdj.{u, u, u} f).unit.app M).hom r m
  have A := smul_mk f (f r) 1 m
  have B := smul_mk f s 1 (r • m)
  rw [mul_one] at A B
  exact (smul_mk f s (f r) m).symm.trans
    ((congrArg (fun x : (extendScalars.{u, u, u} f).obj M ↦ s • x) (A.symm.trans h.symm)).trans B)

/-- The counit of the adjunction between extension and restriction of scalars is
`s ⊗ y ↦ s • y`. -/
lemma counit_app_mk (Y : ModuleCat.{u} S) (s : S) (y : (restrictScalars.{u, u, u} f).obj Y) :
    (extendRestrictScalarsAdj.{u, u, u} f).counit.app Y (mk f s y) = s • (show Y from y) := by
  have h := smul_mk f s 1 y
  rw [mul_one] at h
  exact (congrArg ((extendRestrictScalarsAdj.{u, u, u} f).counit.app Y).hom h.symm).trans
    ((map_smul ((extendRestrictScalarsAdj.{u, u, u} f).counit.app Y).hom s _).trans
      (congrArg (s • ·) (extendRestrictScalarsAdj_counit_app_apply_one_tmul f Y y)))

/-- The morphism `S ⊗[S₀] X ⟶ Y` adjoint to `g : X ⟶ Y` is `s ⊗ x ↦ s • g x`. -/
lemma homEquiv_symm_mk {Y : ModuleCat.{u} S} (g : M ⟶ (restrictScalars.{u, u, u} f).obj Y)
    (s : S) (m : M) :
    ((extendRestrictScalarsAdj.{u, u, u} f).homEquiv M Y).symm g (mk f s m) =
      s • (show Y from g m) := by
  rw [Adjunction.homEquiv_counit]
  exact (congrArg ((extendRestrictScalarsAdj.{u, u, u} f).counit.app Y).hom
    (map_mk f g s m)).trans (counit_app_mk f Y s (g m))

/-- If `f` is surjective, every element of `S ⊗[S₀] M` is a pure tensor `1 ⊗ m`. -/
lemma exists_eq_mk_one (hf : Function.Surjective f) (z : (extendScalars.{u, u, u} f).obj M) :
    ∃ m, z = mk f 1 m := by
  induction z using induction_on with
  | mk s m =>
    obtain ⟨r, rfl⟩ := hf s
    exact ⟨r • m, by rw [← mk_mul_map, one_mul]⟩
  | add x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', (map_add _ _ _).symm⟩

/-- For `f : S₀ →+* S` surjective and `p : M ⟶ N` a surjective `S₀`-linear map to an `S`-module
such that every element of its kernel is a product `r • m'` with `f r = 0`, the adjoint morphism
`S ⊗[S₀] M ⟶ N` is an isomorphism. -/
theorem isIso_homEquiv_symm_of_surjective (hf : Function.Surjective f) {N : ModuleCat.{u} S}
    (p : M ⟶ (restrictScalars.{u, u, u} f).obj N) (hp : Function.Surjective p)
    (hker : ∀ m, p m = 0 → ∃ r m', f r = 0 ∧ r • m' = m) :
    IsIso (((extendRestrictScalarsAdj.{u, u, u} f).homEquiv M N).symm p) := by
  have h : ∀ m, ((extendRestrictScalarsAdj.{u, u, u} f).homEquiv M N).symm p (mk f 1 m) =
      (show N from p m) := fun m ↦ (homEquiv_symm_mk f p 1 m).trans (one_smul _ _)
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero
    (((extendRestrictScalarsAdj.{u, u, u} f).homEquiv M N).symm p).hom).2 fun z hz ↦ ?_,
    fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := exists_eq_mk_one f hf z
    obtain ⟨r, m', hr, rfl⟩ := hker m ((h m).symm.trans hz)
    rw [← mk_mul_map, hr, mul_zero, zero_mk]
  · obtain ⟨m, rfl⟩ := hp n
    exact ⟨mk f 1 m, h m⟩

end ExtendScalars

/-! ### Composition -/

section Composition

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃)

/-- The isomorphism between the extension of scalars along a composite and the composite of the
extensions sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
lemma extendScalarsComp_inv_app_mk_one (M : ModuleCat.{u} R₁) (m : M) :
    (extendScalarsComp f₁₂ f₂₃).inv.app M
        (ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m)) =
      ExtendScalars.mk (f₂₃.comp f₁₂) 1 m :=
  (congrArg ((extendScalarsComp f₁₂ f₂₃).inv.app M)
    (extendScalarsComp_hom_app_one_tmul f₁₂ f₂₃ M m).symm).trans
      (congrArg (fun φ : (extendScalars.{u, u, u} (f₂₃.comp f₁₂)).obj M ⟶ _ ↦
        φ (ExtendScalars.mk (f₂₃.comp f₁₂) 1 m))
          ((extendScalarsComp f₁₂ f₂₃).app M).hom_inv_id)

/-- For equal ring homomorphisms `f = f'`, the canonical identification of the extensions of
scalars along `f` and `f'` sends `s ⊗ m` to `s ⊗ m`. -/
lemma eqToHom_extendScalars_app_mk {f f' : R₁ →+* R₂} (hf : f = f') (M : ModuleCat.{u} R₁)
    (s : R₂) (m : M) :
    (eqToHom (congrArg extendScalars.{u, u, u} hf)).app M (ExtendScalars.mk f s m) =
      ExtendScalars.mk f' s m := by
  subst hf
  rfl

variable {f₁₂ f₂₃} in
/-- For ring homomorphisms with `f₂₃ ∘ f₁₂ = f₁₃`, the isomorphism `R₃ ⊗ (R₂ ⊗ M) ≅ R₃ ⊗ M` of
extensions of scalars, natural in the `R₁`-module `M`. -/
noncomputable def extendScalarsComp' {f₁₃ : R₁ →+* R₃} (h : f₂₃.comp f₁₂ = f₁₃) :
    extendScalars.{u, u, u} f₁₂ ⋙ extendScalars.{u, u, u} f₂₃ ≅ extendScalars.{u, u, u} f₁₃ :=
  (extendScalarsComp f₁₂ f₂₃).symm ≪≫ eqToIso (congrArg extendScalars.{u, u, u} h)

variable {f₁₂ f₂₃} in
/-- The isomorphism `R₃ ⊗ (R₂ ⊗ M) ≅ R₃ ⊗ M` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`. -/
lemma extendScalarsComp'_hom_app_mk_one {f₁₃ : R₁ →+* R₃} (h : f₂₃.comp f₁₂ = f₁₃)
    (M : ModuleCat.{u} R₁) (m : M) :
    (extendScalarsComp' h).hom.app M (ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m)) =
      ExtendScalars.mk f₁₃ 1 m := by
  subst h
  have h : (extendScalarsComp' (f₁₂ := f₁₂) (f₂₃ := f₂₃) rfl).hom.app M =
      (extendScalarsComp f₁₂ f₂₃).inv.app M := by
    simp [extendScalarsComp']
  exact (congrArg (fun q ↦ q (ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m))) h).trans
    (extendScalarsComp_inv_app_mk_one f₁₂ f₂₃ M m)

/-- Two morphisms out of `R₃ ⊗ (R₂ ⊗ M)` are equal if they agree on the tensors
`1 ⊗ (1 ⊗ m)`. -/
lemma extendScalars_extendScalars_hom_ext {M : ModuleCat.{u} R₁} {N : ModuleCat.{u} R₃}
    {p q : (extendScalars.{u, u, u} f₂₃).obj ((extendScalars.{u, u, u} f₁₂).obj M) ⟶ N}
    (h : ∀ m : M, p (ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m)) =
      q (ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m))) : p = q := by
  have h₁ : ∀ x : (extendScalars.{u, u, u} f₁₂).obj M,
      p (ExtendScalars.mk f₂₃ 1 x) = q (ExtendScalars.mk f₂₃ 1 x) := by
    intro x
    induction x using ExtendScalars.induction_on with
    | mk s m =>
      have hs : ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ s m) =
          f₂₃ s • ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m) := by
        rw [ExtendScalars.smul_mk, mul_one, ← one_mul (f₂₃ s), ExtendScalars.mk_mul_map,
          ExtendScalars.smul_mk, mul_one]
      rw [hs, map_smul, map_smul, h]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  induction z using ExtendScalars.induction_on with
  | mk s x =>
    have hs : ExtendScalars.mk f₂₃ s x = s • ExtendScalars.mk f₂₃ 1 x := by
      rw [ExtendScalars.smul_mk, mul_one]
    rw [hs, map_smul, map_smul]
    exact congrArg (s • ·) (h₁ x)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Composition

/-! ### Projective objects -/

/-- If `S` is projective as an `S₀`-module, then `Hom_{S₀}(S, -)` preserves epimorphisms of
`S₀`-modules. -/
lemma preservesEpimorphisms_coextendScalars_comp_restrictScalars
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] :
    (coextendScalars.{u, u, u} f ⋙ restrictScalars.{u, u, u} f).PreservesEpimorphisms where
  preserves {N N'} g hg := by
    rw [ModuleCat.epi_iff_surjective]
    intro φ
    let ψ : (restrictScalars.{u, u, u} f).obj (ModuleCat.of S S) ⟶ N' :=
      ModuleCat.ofHom (X := (restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))
        (CoextendScalars.equiv f N' φ)
    refine ⟨(CoextendScalars.equiv f N).symm (Projective.factorThru ψ g).hom, ?_⟩
    apply CoextendScalars.ext
    ext s
    exact congrArg (fun h ↦ h.hom s) (Projective.factorThru_comp ψ g)

/-- If `S` is projective as an `S₀`-module, then `P ↦ S ⊗[S₀] P`, as a functor to `S₀`-modules,
preserves projective objects. -/
lemma preservesProjectiveObjects_extendScalars_comp_restrictScalars
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] :
    (extendScalars.{u, u, u} f ⋙ restrictScalars.{u, u, u} f).PreservesProjectiveObjects :=
  have := preservesEpimorphisms_coextendScalars_comp_restrictScalars f
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    ((extendRestrictScalarsAdj.{u, u, u} f).comp (restrictCoextendScalarsAdj.{u, u, u} f))

/-- If `S` is projective as an `S₀`-module, then restriction of scalars from `S` to `S₀`
preserves projective objects. -/
lemma preservesProjectiveObjects_restrictScalars
    [Projective ((restrictScalars.{u, u, u} f).obj (ModuleCat.of S S))] :
    (restrictScalars.{u, u, u} f).PreservesProjectiveObjects :=
  have := preservesEpimorphisms_coextendScalars_comp_restrictScalars f
  have : (coextendScalars.{u, u, u} f).PreservesEpimorphisms :=
    ⟨fun g _ ↦ (restrictScalars.{u, u, u} f).epi_of_epi_map
      (inferInstanceAs (Epi ((coextendScalars.{u, u, u} f ⋙ restrictScalars.{u, u, u} f).map g)))⟩
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (restrictCoextendScalarsAdj.{u, u, u} f)

end ModuleCat
