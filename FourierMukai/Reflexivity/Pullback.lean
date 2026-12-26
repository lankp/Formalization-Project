/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.InternalHom.Pullback
public import FourierMukai.Mates.MonoidalPull
public import FourierMukai.Reflexivity.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseBaseChangeTensorRight
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso

/-!
# The canonical morphism of GL26 Definition 8.1 commutes with derived pullback

For a morphism `f : Y ⟶ X` of algebraic spaces and `E, A ∈ D(X)`, write `D = R𝓗om(E, A)`,
`δ_E : E ⟶ R𝓗om(D, A)` for the canonical morphism (`reflexMap`) and
`ρ_f : Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` for the map of Stacks 08I3
(`AlgebraicSpace.sheafHomPullbackMap`).  The square

```
Lf^*E ──Lf^*δ_E──> Lf^*R𝓗om(D, A) ──ρ_f──> R𝓗om(Lf^*D, Lf^*A)
  ‖                                                ^
  ‖                                                │ R𝓗om(ρ_f(E, A), Lf^*A)
Lf^*E ─────────δ_{Lf^*E}────────> R𝓗om(R𝓗om(Lf^*E, Lf^*A), Lf^*A)
```

commutes (`pull_map_reflexMap_comp`).  This is the compatibility used in the proof of Lemma 8.3
(`lem:derived_reflexive_by_covers`): it identifies the pullback of the cone of the canonical
morphism with the cone of the canonical morphism of the pullbacks.

## Main definitions

* `FourierMukai.Reflexivity.pullTensor`: the comparison `μ : Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` of
  Stacks 07A4 at `(K, L)`.

## Main results

* `FourierMukai.Reflexivity.pullTensor_hom`.
* `FourierMukai.Reflexivity.pullTensor_inv`.
* `FourierMukai.Reflexivity.transpose_eq_homEquiv_symm`.
* `FourierMukai.Reflexivity.transpose_sheafHomPullbackMap`: the transpose of `ρ_f(K, L)` is `μ⁻¹`
  followed by the pullback of the evaluation (AxiomMath's
  `smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap`).
* `FourierMukai.Reflexivity.transpose_pull_map_comp`: the transpose of `Lf^*φ ≫ ρ_f(K, L)` is
  `μ⁻¹` followed by `Lf^*` of the transpose of `φ`.
* `FourierMukai.Reflexivity.isIso_pull_map_reflexMap_iff`: for `f` étale, `Lf^*δ_E` is an
  isomorphism iff `δ_{Lf^*E}` is (Stacks 08JB via 04LX: `ρ_f` is invertible).

## Implementation notes

### Proof

On transposes under `- ⊗^L Lf^*D ⊣ R𝓗om(Lf^*D, -)` (Stacks 08J8): the transpose of `ρ_f` is the
comparison `μ` of Stacks 07A4 followed by the pullback of the evaluation (AxiomMath's
`smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap`); the dinaturality of 08J8 in the
internal-Hom variable, the naturality of `μ` (`Mates.pullTensorIso_naturality_left`) and of the
symmetry reduce the claim to the compatibility of `μ` with the symmetries (AxiomMath's
`smallEtaleDerivedPullbackTensorIso_braiding`).

### Consequence

For `f` étale, `ρ_f` is invertible
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`, Stacks 08JB via
04LX), so `Lf^*δ_E` is invertible iff `δ_{Lf^*E}` is (`isIso_pull_map_reflexMap_iff`).

The proofs use AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`
and, for the consequence,
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale`.

## References

* [GL26] Definition 8.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08I3, 08J8, 08JB.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Reflexivity

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- The comparison `μ : Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` of Stacks 07A4 at `(K, L)`. -/
def pullTensor (f : Y ⟶ X) (K L : D B S hS X) :
    (pull f).obj (tensorObj K L) ≅ tensorObj ((pull f).obj K) ((pull f).obj L) :=
  (smallEtaleDerivedPullbackTensorIso f).app (K, L)

lemma pullTensor_hom (f : Y ⟶ X) (K L : D B S hS X) :
    (pullTensor f K L).hom = (smallEtaleDerivedPullbackTensorIso f).hom.app (K, L) :=
  rfl

lemma pullTensor_inv (f : Y ⟶ X) (K L : D B S hS X) :
    (pullTensor f K L).inv = (smallEtaleDerivedPullbackTensorIso f).inv.app (K, L) :=
  rfl

/-- The transpose of a map into `R𝓗om(P, C)` under Stacks 08J8. -/
def transpose {Z : AlgebraicSpaces B S hS} {A P C : D B S hS Z}
    (φ : A ⟶ sheafHomObj P C) : tensorObj A P ⟶ C :=
  ((tensorSheafHomAdj P).homEquiv A C).symm φ

lemma transpose_eq_homEquiv_symm {Z : AlgebraicSpaces B S hS} {A P C : D B S hS Z}
    (φ : A ⟶ sheafHomObj P C) : transpose φ = ((tensorSheafHomAdj P).homEquiv A C).symm φ :=
  rfl

/-- `smallEtaleTensorHomEquiv` (AxiomMath's bijection of Stacks 08J8) is `transpose`. -/
theorem smallEtaleTensorHomEquiv_eq {Z : AlgebraicSpaces B S hS} {A P C : D B S hS Z}
    (φ : A ⟶ sheafHomObj P C) : smallEtaleTensorHomEquiv B S hS Z A P C φ = transpose φ :=
  rfl

/-- The evaluation is the transpose of the identity. -/
theorem transpose_id (K L : D B S hS X) : transpose (𝟙 (sheafHomObj K L)) = evalMap K L := by
  rw [transpose, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp,
    evalMap]

/-- The transpose of `ρ_f(K, L)` is `μ⁻¹` followed by the pullback of the evaluation (AxiomMath's
`smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap`). -/
theorem transpose_sheafHomPullbackMap (f : Y ⟶ X) (K L : D B S hS X) :
    transpose (sheafHomPullbackMap f K L) =
      (pullTensor f (sheafHomObj K L) K).inv ≫ (pull f).map (evalMap K L) := by
  have h := smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap f K L
  rw [smallEtaleTensorHomEquiv_eq, smallEtaleTensorHomEquiv_eq, transpose_id] at h
  rw [h, pullTensor_inv]

/-- The transpose of `Lf^*φ ≫ ρ_f(K, L)` is `μ⁻¹` followed by `Lf^*` of the transpose of `φ`. -/
theorem transpose_pull_map_comp (f : Y ⟶ X) {M K L : D B S hS X}
    (φ : M ⟶ sheafHomObj K L) :
    transpose ((pull f).map φ ≫ sheafHomPullbackMap f K L) =
      (pullTensor f M K).inv ≫ (pull f).map (transpose φ) := by
  rw [transpose, Adjunction.homEquiv_naturality_left_symm, Functor.flip_obj_map, ← transpose,
    transpose_sheafHomPullbackMap]
  have h1 := Mates.pullTensorIso_naturality_left f φ K
  have h2 : ((tensor Y).map ((pull f).map φ)).app ((pull f).obj K) ≫
      (pullTensor f (sheafHomObj K L) K).inv =
      (pullTensor f M K).inv ≫ (pull f).map (((tensor X).map φ).app K) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h1
  rw [← Category.assoc, h2, Category.assoc, ← Functor.map_comp]
  congr 2

/-- The comparison `μ` of Stacks 07A4 is compatible with the symmetry (AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`). -/
theorem map_braid_hom_comp_pullTensor_hom (f : Y ⟶ X) (K L : D B S hS X) :
    (pull f).map (braid K L).hom ≫ (pullTensor f L K).hom =
      (pullTensor f K L).hom ≫ (braid ((pull f).obj K) ((pull f).obj L)).hom :=
  smallEtaleDerivedPullbackTensorIso_braiding f K L

/-- **The canonical morphism commutes with derived pullback** (module docstring): for
`f : Y ⟶ X` and `E, A ∈ D(X)`,
`Lf^*δ_E ≫ ρ_f(R𝓗om(E, A), A) = δ_{Lf^*E} ≫ R𝓗om(ρ_f(E, A), Lf^*A)`. -/
theorem pull_map_reflexMap_comp (f : Y ⟶ X) (E A : D B S hS X) :
    (pull f).map (reflexMap E A) ≫ sheafHomPullbackMap f (sheafHomObj E A) A =
      reflexMap ((pull f).obj E) ((pull f).obj A) ≫
        ((AlgebraicSpace.sheafHom Y).map (sheafHomPullbackMap f E A).op).app ((pull f).obj A) := by
  apply ((tensorSheafHomAdj ((pull f).obj (sheafHomObj E A))).homEquiv _ _).symm.injective
  change transpose _ = transpose _
  -- left-hand side
  rw [transpose_pull_map_comp, transpose, homEquiv_symm_reflexMap]
  -- right-hand side: dinaturality of 08J8 in the internal-Hom variable
  rw [transpose, homEquiv_symm_comp_sheafHom_map, homEquiv_symm_reflexMap]
  rw [map_comp_braid_hom_assoc]
  change _ = _ ≫ transpose (sheafHomPullbackMap f E A)
  rw [transpose_sheafHomPullbackMap, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  -- the symmetries and `μ`
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_braid_hom_comp_pullTensor_hom f E (sheafHomObj E A)

/-- For `f` étale, `Lf^*δ_E` is an isomorphism iff `δ_{Lf^*E}` is (Stacks 08JB via 04LX:
`ρ_f` is invertible). -/
theorem isIso_pull_map_reflexMap_iff (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)
    (E A : D B S hS X) :
    IsIso ((pull f).map (reflexMap E A)) ↔ IsIso (reflexMap ((pull f).obj E) ((pull f).obj A)) := by
  have h₁ : IsIso (sheafHomPullbackMap f (sheafHomObj E A) A) :=
    Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale f hf _ _
  have h₂ : IsIso (((AlgebraicSpace.sheafHom Y).map (sheafHomPullbackMap f E A).op).app
    ((pull f).obj A)) := by
    have : IsIso (sheafHomPullbackMap f E A) :=
      Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale f hf _ _
    infer_instance
  have key := pull_map_reflexMap_comp f E A
  constructor
  · intro h
    have : IsIso (reflexMap ((pull f).obj E) ((pull f).obj A) ≫
        ((AlgebraicSpace.sheafHom Y).map (sheafHomPullbackMap f E A).op).app ((pull f).obj A)) := by
      rw [← key]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (((AlgebraicSpace.sheafHom Y).map (sheafHomPullbackMap f E A).op).app _)
  · intro h
    have : IsIso ((pull f).map (reflexMap E A) ≫ sheafHomPullbackMap f (sheafHomObj E A) A) := by
      rw [key]; infer_instance
    exact IsIso.of_isIso_comp_right _ (sheafHomPullbackMap f (sheafHomObj E A) A)

end FourierMukai.Reflexivity
