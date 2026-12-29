/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.HomComplex.Composition
public import Preliminaries.MoreOnAlgebra.HomComplex.Currying
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedTensorHom
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHom
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.LeftDual
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse
public import Preliminaries.MoreOnAlgebra.TorAmplitude.KFlatRepresentative
public import Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase
import Preliminaries.Tags.EgaSgaAttribute
import all Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedTheta
import all Preliminaries.MoreOnAlgebra.HomComplex.Evaluation.TensorHom.BoundedBelowCase

/-!
# The derived tensor--Hom diagonal: perfect cases and the currying law

Let `R` be a commutative ring and let `K`, `L`, `M` be objects of the derived category `D(R)`.
This file completes the proof that the canonical derived tensor--Hom diagonal
`K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is an isomorphism when `M` is perfect, when `K` is perfect,
or when `M` is pseudo-coherent, `L` is bounded below and `K` has Tor amplitude in `[a, ∞]`, by
treating the two perfect cases. It also transposes composition of derived internal Homs through
the derived tensor--Hom adjunction.

## Main results

* `DCAG.DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal` ([stacks 0ATK]): the derived
  tensor--Hom diagonal is invertible under any of the three hypotheses above.

## Implementation notes

The source statement is for arbitrary rings; the available symmetric derived tensor product is
formulated for commutative rings. Membership of `L` in `D⁺(R)` is expressed by the existence of a
lower cohomological bound. Tor amplitude in `[a, ∞]` is expressed by vanishing of the homology of
`K ⊗ᴸ N[0]` in degrees below `a` for every module `N`, the derived tensor product being the
canonical one of [stacks 0BYI].

## References

* [Stacks Project, Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pretriangulated ZeroObject

attribute [local instance] HasDerivedCategory.standard

universe u v w w'

set_option maxRecDepth 4096

namespace DCAG.DerivedTensorHomDiagonal

open DCAG.DerivedHom

variable {R : Type u} [CommRing R]

open CochainComplex HomComplex HomologicalComplex TensorProduct

section PerfectComplexes

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- The explicit tensor–Hom diagonal is the transpose of evaluation after associating. -/
private theorem theta_eq_tensorHomStrength (K L M : CochainComplex (ModuleCat R) ℤ) :
    DCAG.HomComplex.TensorHomComparison.theta K L M = tensorHomStrength (chainTensorHomAdjunction
      M) K L := by
  apply (chainTensorHomEquiv (K ⊗ HomComplexR R M L) M (K ⊗ L)).injective
  rw [transpose_theta]
  dsimp only [tensorHomStrength]
  rw [chainTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change _ = chainTensorHomEquiv _ _ _ ((chainTensorHomEquiv _ _ _).symm
    ((α_ K (HomComplexR R M L) M).hom ≫
      K ◁ chainTensorHomEquiv (HomComplexR R M L) M L (𝟙 _)))
  rw [Equiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- A bounded finite-projective complex has a bounded projective left dual. -/
private theorem exists_exactPairing_of_perfect (K : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] :
    ∃ (N : CochainComplex (ModuleCat R) ℤ) (_ : ExactPairing K N),
      (∃ d, N.IsStrictlyLE d) ∧ ∀ i, Module.Projective R (N.X i) := by
  obtain ⟨N, p, hN⟩ := (CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).2 K
    ⟨a, b, inferInstance, inferInstance⟩ (fun _ ↦ ⟨inferInstance, inferInstance⟩)
  obtain ⟨_, ⟨c, d, hNc, hNd⟩, _, hN, _⟩ :=
    (CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective R).1 K N p
  exact ⟨N, p, ⟨d, hNd⟩, fun i ↦ (hN i).2⟩

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- A bounded finite-projective Hom source makes the chain diagonal invertible. -/
private theorem isIso_theta_of_perfect_source
    (K L M : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    [M.IsStrictlyGE a] [M.IsStrictlyLE b]
    [∀ i, Module.Finite R (M.X i)] [∀ i, Module.Projective R (M.X i)] :
    IsIso (DCAG.HomComplex.TensorHomComparison.theta K L M) := by
  obtain ⟨N, p, -⟩ := exists_exactPairing_of_perfect M a b
  let := p
  rw [theta_eq_tensorHomStrength]
  exact isIso_tensorHomStrength_of_source_dual (N := N) (chainTensorHomAdjunction M) K L

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- A bounded finite-projective tensor factor makes the chain diagonal invertible. -/
private theorem isIso_theta_of_perfect_tensor
    (K L M : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] :
    IsIso (DCAG.HomComplex.TensorHomComparison.theta K L M) := by
  obtain ⟨N, p, -⟩ := exists_exactPairing_of_perfect K a b
  let := p
  rw [theta_eq_tensorHomStrength]
  exact isIso_tensorHomStrength_of_tensor_dual (N := N) (chainTensorHomAdjunction M) L

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- Tensoring a K-injective complex by a bounded finite-projective complex preserves
K-injectivity. -/
private theorem isKInjective_tensor_of_perfect
    (K I : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    [I.IsKInjective] : (K ⊗ I).IsKInjective := by
  obtain ⟨N, p, ⟨d, hNd⟩, hN⟩ := exists_exactPairing_of_perfect K a b
  let := p
  let := CochainComplex.Koszul.koszulSymmetric R
  let := BraidedCategory.exactPairing_swap K N
  let := hNd
  let := hN
  have hNf : N.KFlat := CochainComplex.KFlat.kFlat_of_flat N d
  have := DCAG.DerivedHom.homComplex_isKInjective_of_kFlat N I hNf
  let e : K ⊗ I ≅ HomComplexR R N I := (β_ K I) ≪≫
    ((tensorRightAdjunction N K).rightAdjointUniq (chainTensorHomAdjunction N)).app I
  exact CochainComplex.isKInjective_of_iso e.symm

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- Every derived object has a K-flat representative. -/
private theorem exists_kFlat_model [HasDerivedCategory (ModuleCat R)]
    (X : DerivedCategory (ModuleCat R)) :
    ∃ E : CochainComplex (ModuleCat R) ℤ, E.KFlat ∧ Nonempty (X ≅ DerivedCategory.Q.obj E) := by
  obtain ⟨E, f, hE, _, hf, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage X)
  have := hf
  exact ⟨E, hE, ⟨(asIso (DerivedCategory.Q.map f) ≪≫
    DerivedCategory.Q.objObjPreimageIso X).symm⟩⟩

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- Perfectness of the Hom source makes the canonical derived diagonal invertible. -/
private theorem isIso_diagonal_of_perfect_source
    (K L M : DerivedCategory (ModuleCat R)) (hM : DCAG.Perfect.IsPerfect M) :
    IsIso (DerivedInternalHom.Model.diagonal K L M) := by
  obtain ⟨P, a, b, hPa, hPb, hPf, hPp, ⟨eM⟩⟩ := hM
  obtain ⟨E, hE, ⟨eK⟩⟩ := exists_kFlat_model K
  let F := DerivedCategory.Q.objPreimage L
  let := hPa
  let := hPb
  let := hPf
  let := hPp
  have := isIso_theta_of_perfect_source E F P a b
  have := isIso_diagonal_of_projective_quasiIso_theta E F P b hE
  exact isIso_diagonal_of_iso eK (DerivedCategory.Q.objObjPreimageIso L).symm eM

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- A chain isomorphism computes the derived diagonal on K-flat source representatives
and K-injective target representatives. -/
private theorem isIso_diagonal_of_injective_theta
    (K I M : CochainComplex (ModuleCat R) ℤ) (hK : K.KFlat) (hM : M.KFlat)
    [I.IsKInjective] [(K ⊗ I).IsKInjective] [IsIso (DCAG.HomComplex.TensorHomComparison.theta K I
      M)] :
    IsIso (DerivedInternalHom.Model.diagonal (DerivedCategory.Q.obj K)
      (DerivedCategory.Q.obj I) (DerivedCategory.Q.obj M)) := by
  let T := DerivedInternalHom.Model.tensor R
  let H := DerivedInternalHom.Model.hom R
  let D := DerivedInternalHom.Model.adjunction R
  let e := DerivedInternalHom.Model.tensorLeftIso K I hK
  have : IsIso (𝟙 (Opposite.op (DerivedCategory.Q.obj M)),
      e.hom ≫ DerivedCategory.Q.map (𝟙 (K ⊗ I))) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (𝟙 (DerivedCategory.Q.obj K), (D.homIso M I).hom) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have hc := DerivedInternalHom.Model.diagonal_injective_model K I M (K ⊗ I) hK hM (𝟙 _)
  rw [DerivedInternalHom.Model.postcomp_id, Category.comp_id] at hc
  have : IsIso (DerivedInternalHom.Model.diagonal (DerivedCategory.Q.obj K)
      (DerivedCategory.Q.obj I) (DerivedCategory.Q.obj M) ≫
      H.map (show (Opposite.op (DerivedCategory.Q.obj M),
          T.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj I)) ⟶
            (Opposite.op (DerivedCategory.Q.obj M), DerivedCategory.Q.obj (K ⊗ I)) from
        (𝟙 (Opposite.op (DerivedCategory.Q.obj M)),
          e.hom ≫ DerivedCategory.Q.map (𝟙 (K ⊗ I))))) := by
    rw [hc]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (H.map (show (Opposite.op (DerivedCategory.Q.obj M),
        T.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj I)) ⟶
          (Opposite.op (DerivedCategory.Q.obj M), DerivedCategory.Q.obj (K ⊗ I)) from
      (𝟙 (Opposite.op (DerivedCategory.Q.obj M)),
        e.hom ≫ DerivedCategory.Q.map (𝟙 (K ⊗ I)))))

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- Perfectness of the tensor factor makes the canonical derived diagonal invertible. -/
private theorem isIso_diagonal_of_perfect_tensor
    (K L M : DerivedCategory (ModuleCat R)) (hK : DCAG.Perfect.IsPerfect K) :
    IsIso (DerivedInternalHom.Model.diagonal K L M) := by
  obtain ⟨E, a, b, hEa, hEb, hEf, hEp, ⟨eK⟩⟩ := hK
  obtain ⟨P, hP, ⟨eM⟩⟩ := exists_kFlat_model M
  obtain ⟨I, f, hf, hI⟩ :=
    CochainComplex.exists_quasiIso_isKInjective (DerivedCategory.Q.objPreimage L)
  have := hf
  let := hI
  let := hEa
  let := hEb
  let := hEf
  let := hEp
  have hE : E.KFlat := CochainComplex.KFlat.kFlat_of_flat E b
  have := isKInjective_tensor_of_perfect E I a b
  have := isIso_theta_of_perfect_tensor E I P a b
  have := isIso_diagonal_of_injective_theta E I P hE hP
  exact isIso_diagonal_of_iso eK
    ((DerivedCategory.Q.objObjPreimageIso L).symm ≪≫ asIso (DerivedCategory.Q.map f)) eM

end PerfectComplexes

/-! ### A relative K-flat tensor factor

The Tor-amplitude hypothesis of the third case is used for one purpose only: to produce a
representative of the tensor factor that is at once K-flat and bounded below. A tensor factor
may admit no such representative over `R` and still be a base change: if `φ : A →+* R` is a ring
map and `K` is represented by `R ⊗_A P` for a complex `P` of `A`-modules which is bounded below
and K-flat *over `A`*, then `R ⊗_A P` is bounded below, and K-flat over `R` by [stacks 06Y1].
The conjunction is therefore available again, and the third case applies with the K-flatness
demanded only relative to `A`. -/

set_option synthInstance.maxHeartbeats 200000 in
-- was file-wide: instance search over derived categories of complexes of modules
/-- **Stacks 0ATK.** The canonical derived tensor--Hom diagonal
`K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is an isomorphism if `M` is perfect, if `K` is perfect, or
if `M` is pseudo-coherent, `L` is bounded below and `K` has Tor amplitude in `[a, ∞]`. -/
@[stacks 0ATK, sga "6 I 7.6" "affine case, E perfect"]
public theorem isIso_derivedTensorHomDiagonal
    {R : Type u} [CommRing R]
    (K L M : DerivedCategory (ModuleCat.{u} R)) (a : ℤ)
    (h : DCAG.Perfect.IsPerfect M ∨ DCAG.Perfect.IsPerfect K ∨
      (DCAG.PseudoCoherence.IsPseudoCoherent M ∧
        (∃ b : ℤ, DerivedCategory.IsGE L b) ∧
        ∀ (N : ModuleCat.{u} R) (i : ℤ), i < a →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
            ((((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj K).obj
              ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)))))) :
    IsIso (DCAG.DerivedHom.derivedTensorHomDiagonal K L M) := by
  rcases h with hM | hK | ⟨hM, ⟨b, hb⟩, hK⟩
  · exact isIso_diagonal_of_perfect_source K L M hM
  · exact isIso_diagonal_of_perfect_tensor K L M hK
  · let := hb
    exact isIso_diagonal_of_boundedBelow K L M a b hM hK

end DCAG.DerivedTensorHomDiagonal

/-! ### Transposing composition of derived internal Homs

The canonical currying isomorphism of Tag 0A65 is pinned down on K-flat/K-injective
representatives and, on degree-zero cohomology, by the derived tensor--Hom adjunction. Neither
description transposes `DerivedInternalHom.Model.composition` through the adjunction, which
needs the currying law at an *arbitrary* test object: the statement that, for every `X`, the
double transpose of `X ⟶ RHom(K, RHom(L, M))` agrees with the transpose of its currying
`X ⟶ RHom(K ⊗ᴸ L, M)` after reassociating the tensor product. That law is proved here by
computing both of its sides on representatives, where currying is the Hom-complex currying map
of Tag 0A5Y and the derived associator is the associator of complexes, and then transporting
the resulting equation along isomorphisms in each of its four variables.

The consequence recorded for later use is `DerivedInternalHom.Model.homEquiv_composition`:
composition of derived internal Homs uncurries to evaluating twice. It identifies the
coevaluation-and-compose diagonal of Tag 0BYN with the transpose-of-evaluation diagonal used by
the base-change criterion of Tag 0E2A. -/

end
