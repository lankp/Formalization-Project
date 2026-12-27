/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.RelativelyQuasiPerfect.Involution

/-!
# Natural isomorphisms of `⊗^L` on `D_qc`, and `𝐑𝓗om(K, f^×𝒪) ⊗^L Lf^*(-) ≅ 𝐑𝓗om(K, f^×(-))`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §5
(`sec:quasi-perfect`): the natural isomorphisms through which Proposition 5.12
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`) is used at
`G = 𝒪_X`, in the proofs of Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`,
`FourierMukai/RelativelyQuasiPerfect/Adjoint.lean`) and of GL26 §9
(`FourierMukai/BaseChange/Adjoints/Transform.lean`).

## Main definitions

* `tensorQcStructureIso`: `𝒪_X ⊗^L - ≅ id` on `D_qc(X)` (the left unitor of `Mates.monoidalDqc`).
* `tensorQcMapIso`, `tensorQcRightMapIso`: `K ⊗^L - ≅ K' ⊗^L -` and `- ⊗^L K ≅ - ⊗^L K'` for an
  isomorphism `K ≅ K'`.
* `qcHomUpperTimesIso`: `𝐑𝓗om(K, f^×𝒪_X) ⊗^L Lf^*A ≅ 𝐑𝓗om(K, f^×A)`, naturally in `A`, when the
  canonical morphism of Proposition 5.12 for `(f, K)` at `G = 𝒪_X` is invertible at every `A`.

## References

* [GL26] Proposition 5.12, Theorem 5.18.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

open FourierMukai.Duality FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `𝒪_X ⊗^L - ≅ id` on `D_qc(X)`: the left unitor of `Mates.monoidalDqc`. -/
def tensorQcStructureIso (X : AlgebraicSpaces B S hS) :
    tensorQc (structureQcObj X) ≅ 𝟭 (Dqc X).FullSubcategory :=
  letI := monoidalDqc X
  leftUnitorNatIso (Dqc X).FullSubcategory

/-- `K ⊗^L - ≅ K' ⊗^L -` on `D_qc(X)` for an isomorphism `K ≅ K'`. -/
def tensorQcMapIso {X : AlgebraicSpaces B S hS} {K K' : (Dqc X).FullSubcategory} (e : K ≅ K') :
    tensorQc K ≅ tensorQc K' :=
  letI := monoidalDqc X
  (curriedTensor (Dqc X).FullSubcategory).mapIso e

/-- `- ⊗^L K ≅ - ⊗^L K'` on `D_qc(X)` for an isomorphism `K ≅ K'`. -/
def tensorQcRightMapIso {X : AlgebraicSpaces B S hS} {K K' : (Dqc X).FullSubcategory}
    (e : K ≅ K') : tensorQcRight K ≅ tensorQcRight K' :=
  letI := monoidalDqc X
  (curriedTensor (Dqc X).FullSubcategory).flip.mapIso e

variable {Z Y₂ : AlgebraicSpaces B S hS} (p₂ : Z ⟶ Y₂) {hp₂ : IsQcqsHom p₂}
  {Q : D B S hS Z ⥤ (Dqc Z).FullSubcategory} (adjZ : (Dqc Z).ι ⊣ Q) (K : (Dqc Z).FullSubcategory)

/-- **`𝐑𝓗om(K, p₂^×𝒪) ⊗^L L(p₂)^*A ≅ 𝐑𝓗om(K, p₂^×A)`, naturally in `A`**, when the canonical
morphism of Proposition 5.12 for `(p₂, K)` at `G = 𝒪`
(`RelativelyQuasiPerfect.tensorComparisonQc`) is invertible at every `A` (`h512`): that morphism
followed by `𝒪 ⊗^L A ≅ A`. -/
def qcHomUpperTimesIso
    (h512 : ∀ A : (Dqc Y₂).FullSubcategory, IsIso (tensorComparisonQc
      p₂ hp₂ adjZ K (structureQcObj Y₂) A)) :
    pullQc p₂ ⋙ tensorQc
        ((qcHom adjZ K).obj ((Duality.upperTimes p₂ hp₂).obj (structureQcObj Y₂))) ≅
      Duality.upperTimes p₂ hp₂ ⋙ qcHom adjZ K :=
  haveI : IsIso (tensorComparisonQcNatTrans p₂ hp₂
      adjZ K (structureQcObj Y₂)) := by
    have hA A : IsIso ((tensorComparisonQcNatTrans p₂ hp₂ adjZ K (structureQcObj Y₂)).app A) := by
      rw [tensorComparisonQcNatTrans_app]
      exact h512 A
    exact NatIso.isIso_of_isIso_app _
  asIso (tensorComparisonQcNatTrans p₂ hp₂ adjZ K
      (structureQcObj Y₂)) ≪≫
    isoWhiskerRight (tensorQcStructureIso Y₂) (Duality.upperTimes p₂ hp₂ ⋙ qcHom adjZ K)

end FourierMukai.RelativelyQuasiPerfect
