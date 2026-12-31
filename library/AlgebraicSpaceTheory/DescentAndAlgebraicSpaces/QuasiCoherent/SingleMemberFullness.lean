/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/SingleMemberFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite

/-!
# Morphisms of modules descend along a surjective étale morphism

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_modulePullback_map_eq_single`: a morphism
  between the pullbacks of two modules along a surjective étale morphism is a pullback if it
  commutes with all restrictions between charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- Let `g : Y ⟶ X` be a surjective étale morphism. A morphism `g^*M ⟶ g^*N` whose étale form
commutes with the restrictions along all morphisms between the charts of `X` given by charts of `Y`
is the inverse image of a morphism `M ⟶ N`. -/
theorem exists_modulePullback_map_eq_single {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom)
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ Y.1) (fun _ ↦ g.hom))
    {M N : Modules.{u, u} B S hS X.1 X.2}
    (ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (hnat : ∀ (V V' : SmallEtale B S hS Y.1)
        (k : (smallEtalePostcomp B S hS g hg).obj V' ⟶
          (smallEtalePostcomp B S hS g hg).obj V)
        (t : M.val.obj (Opposite.op ((smallEtalePostcomp B S hS g hg).obj V))),
      (etaleForm B S hS g hg ψ).val.app (.op V') (M.val.map k.op t) =
        N.val.map k.op ((etaleForm B S hS g hg ψ).val.app (.op V) t)) :
    ∃ χ : M ⟶ N, (modulePullback B S hS g).map χ = ψ := by
  have := isCoverDense_memberFunctor B S hS (fun _ : Unit ↦ Y) (fun _ ↦ g) (fun _ ↦ hg) hcov
  have hform := memberChartForm_apply B S hS (fun _ : Unit ↦ Y) (fun _ ↦ g) (fun _ ↦ hg)
    (fun _ ↦ ψ)
  obtain ⟨χ, hχ⟩ := exists_modulePullback_map_eq_of_naturality B S hS (fun _ : Unit ↦ Y)
    (fun _ ↦ g) (fun _ ↦ hg) hcov (fun _ ↦ ψ)
    fun i j V V' k t ↦
      (hform j V' (M.val.map k.op t)).trans
        ((hnat V V' k t).trans (congrArg (fun z ↦ N.val.map k.op z) (hform i V t).symm))
  exact ⟨χ, hχ ()⟩

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
