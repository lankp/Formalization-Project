/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Equivalence.Generation
public import FourierMukai.IntegralTransform.Kernels.Composition
public import FourierMukai.IntegralTransform.SchemeTransform

/-!
# Example: the kernel of the diagonal between spaces represented by schemes

For a proper morphism `f : X ⟶ Z` of algebraic spaces the transform with kernel `RΔ_*𝒪_X` on
`X ×_Z X` is isomorphic to the identity on `D_qc(X)` ([GL26, Lemma 2.25]), so it is an equivalence
on `D^b_coh(X)`. The hypotheses of
`FourierMukai.IntegralTransform.exists_linear_equivalence_boundedCoherentDerived` are therefore
satisfied by the space represented by a Noetherian scheme proper over `Z`.

## Main results

* `FourierMukai.Examples.isEquivalenceOn_transformOver_diagKernel`: for `f : X ⟶ Z` proper, the
  transform with kernel `RΔ_*𝒪_X` is an equivalence on `D^b_coh(X)`.

## References

* [GL26] Lemma 2.25.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.BaseChange FourierMukai.Equivalence
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

namespace FourierMukai.Examples

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For `f : X ⟶ Z` proper, the transform with kernel `RΔ_*𝒪_X` is an equivalence on
`D^b_coh(X)`. -/
theorem isEquivalenceOn_transformOver_diagKernel {X Z : AlgebraicSpaces B S hS} (f : X ⟶ Z)
    (hf : IsProperHom f) :
    IsEquivalenceOn (DbCoh X) (DbCoh X) (transformOver f f (diagKernel f)) := by
  obtain ⟨i⟩ := IntegralTransform.nonempty_transformOver_diagKernel_iso f hf
  refine (isEquivalenceOn_iff_of_iso (F' := 𝟭 _) (Functor.leftUnitor _ ≪≫ i.symm) dbCoh_le_dqc
    dbCoh_le_dqc).2 (isEquivalenceOn_iff.2
    ⟨CategoricalPreliminaries.fullyFaithfulOn_iff_exists.2
      ⟨fun _ hE ↦ hE, inferInstance, inferInstance⟩,
      fun N hN ↦ ⟨N, hN, ⟨Iso.refl _⟩⟩⟩)

/-- The hypotheses of `exists_linear_equivalence_boundedCoherentDerived` hold for a Noetherian
scheme `T` proper over a scheme `P` over `Spec k`, taken twice, with the kernel of the diagonal. -/
example (k : Type u) [CommRing k] {P T : BigFppfOver B S hS}
    (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k))
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)] (q : T ⟶ P)
    (hq : IsProperHom (schemeSpaceMap q)) :=
  exists_linear_equivalence_boundedCoherentDerived k p q q (schemeSpaceMap q) (schemeSpaceMap q)
    (𝟙 _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) _
    (isEquivalenceOn_transformOver_diagKernel (schemeSpaceMap q) hq)

end FourierMukai.Examples
