/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberEffectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDatumSheaf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairCompatFromReading

/-!
# A criterion for effective descent data

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isEtaleEffective_of_memberReading`: a descent datum
  is effective if its modules are the restrictions of a quasi-coherent module, compatibly with the
  transition isomorphisms on sections.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- A descent datum is effective if its modules are isomorphic to the restrictions of a
quasi-coherent module `M`, compatibly with the transition isomorphisms on sections over the charts
of the `Yᵢ ×_X Yⱼ` ([Stacks, Tag 04W6]). -/
theorem isEtaleEffective_of_memberReading (D : DescentDatum B S hS Yi f)
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (τ : ∀ i, (etaleModulePullback.{u, u} B S hS (f i) (hf i)).obj M ≅ D.F i)
    (hT : ∀ (i j : I) (Z : SmallEtale B S hS (pair B S hS Yi f i j).1)
        (σ : M.val.obj (.op ((smallEtalePostcomp B S hS (f i) (hf i)).obj
          ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
            (isEtale_pairFst B S hS Yi f hf i j)).obj Z)))),
      (τ j).hom.val.app
          (.op ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))
          (M.val.map (pairChartConnect B S hS Yi f hf Z).op σ) =
        etaleSect B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j) (D.F j) Z
          ((D.transition i j).hom.val.app (.op Z)
            (etaleSectInv B S hS (pairFst B S hS Yi f i j)
              (isEtale_pairFst B S hS Yi f hf i j) (D.F i) Z
              ((τ i).hom.val.app
                (.op ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
                  (isEtale_pairFst B S hS Yi f hf i j)).obj Z)) σ)))) :
    IsEtaleEffective B S hS Yi f hf D :=
  let θ := fun i ↦ (τ i).symm ≪≫
    ((modulePullbackIsoEtaleModulePullback B S hS (f i) (hf i)).app M).symm
  isEtaleEffective_of_forall_iso B S hS Yi f hf D M hM θ
    (transition_naturality_of_pairReading B S hS Yi f hf D M τ θ (fun _ ↦ rfl) hT)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
