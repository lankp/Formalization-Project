/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineOpenSideCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import SchemeTheory.Schemes.Zariski.StandardOpenCover
public import Preliminaries.MoreOnAlgebra.RelativePseudoCoherentPolynomial
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.StandardOpenSideCondition
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.Composition

/-!
# Closed immersions of an affine space over an affine open

Let `V` be an affine open of an affine scheme `S` and `p : 𝔸ⁿ_V ⟶ 𝔸ᴺ_S` a closed immersion over `S`.
Then `p_*𝒪` is pseudo-coherent, because `Γ(S) → Γ(V)[y₁, …, yₙ]` is pseudo-coherent.

## Main results

* `AlgebraicGeometry.pseudoCoherent_of_isOpenImmersion`
*
  `Scheme.Modules.pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_relative`

## References

* [Stacks Project, Tag 067D](https://stacks.math.columbia.edu/tag/067D)
* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Tag 09VD](https://stacks.math.columbia.edu/tag/09VD)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace RingHom

/-- The identity ring map is pseudo-coherent. -/
public theorem pseudoCoherent_containsIdentities : ContainsIdentities @PseudoCoherent :=
  fun R _ ↦ pseudoCoherent_algebraMap.mpr (Algebra.PseudoCoherent.of_ringEquiv (RingEquiv.refl R))

end RingHom

namespace AlgebraicGeometry

/-- An open immersion of schemes is pseudo-coherent. -/
public instance (priority := 900) pseudoCoherent_of_isOpenImmersion {X S : Scheme.{u}}
    (f : X ⟶ S) [IsOpenImmersion f] : PseudoCoherent f :=
  HasRingHomProperty.of_isOpenImmersion (Q := @RingHom.PseudoCoherent)
    RingHom.pseudoCoherent_containsIdentities

/-- The restriction of a pseudo-coherent morphism over an open of the target is pseudo-coherent. -/
public instance pseudoCoherent_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)
    [PseudoCoherent f] : PseudoCoherent (f ∣_ V) :=
  IsZariskiLocalAtTarget.restrict ‹_› V

/-- The restriction `U ⟶ V` of a pseudo-coherent morphism to opens is pseudo-coherent. -/
public instance pseudoCoherent_resLE {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (e : U ≤ f ⁻¹ᵁ V) [PseudoCoherent f] : PseudoCoherent (f.resLE V U e) := by
  delta Scheme.Hom.resLE
  infer_instance

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

/-- Let `q : V ⟶ W` be a morphism of affine schemes such that `Γ(V)` is pseudo-coherent relative to
`Γ(W)`. Then `p_*𝒪` is pseudo-coherent for every closed immersion `p : 𝔸ⁿ_V ⟶ 𝔸ᴺ_W` over `W`. -/
public theorem pushforwardStructureSheafPseudoCoherentOver_affineSpace_of_relative (n : ℕ)
    {W V : Scheme.{u}} [IsAffine W] [IsAffine V] (q : V ⟶ W) [Algebra Γ(W, ⊤) Γ(V, ⊤)]
    (halg : algebraMap Γ(W, ⊤) Γ(V, ⊤) = q.appTop.hom)
    [Algebra.FiniteType Γ(W, ⊤) Γ(V, ⊤)]
    (hV : PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := Γ(W, ⊤)) (A := Γ(V, ⊤))
      Γ(V, ⊤)) :
    PushforwardStructureSheafPseudoCoherentOver W (AffineSpace (ULift.{u} (Fin n)) V)
      ((AffineSpace.over (ULift.{u} (Fin n)) V).hom ≫ q) := by
  let algVC : Algebra Γ(V, ⊤) Γ(AffineSpace (ULift.{u} (Fin n)) V, ⊤) :=
    ((AffineSpace.over (ULift.{u} (Fin n)) V).hom.appTop).hom.toAlgebra
  have halgVC : algebraMap Γ(V, ⊤) Γ(AffineSpace (ULift.{u} (Fin n)) V, ⊤) =
      ((AffineSpace.over (ULift.{u} (Fin n)) V).hom.appTop).hom := rfl
  let algWC : Algebra Γ(W, ⊤) Γ(AffineSpace (ULift.{u} (Fin n)) V, ⊤) :=
    (((AffineSpace.over (ULift.{u} (Fin n)) V).hom ≫ q).appTop).hom.toAlgebra
  have htow : IsScalarTower Γ(W, ⊤) Γ(V, ⊤) Γ(AffineSpace (ULift.{u} (Fin n)) V, ⊤) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [halg]
    exact congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop _ q)
  have hFTP : Algebra.FiniteType Γ(W, ⊤) (MvPolynomial (Fin n) Γ(V, ⊤)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType Γ(W, ⊤) Γ(V, ⊤))
      (inferInstance : Algebra.FiniteType Γ(V, ⊤) (MvPolynomial (Fin n) Γ(V, ⊤)))
  have e' := (AffineSpace.algEquivMvPolynomialFin n V halgVC).restrictScalars Γ(W, ⊤)
  have hFTC : Algebra.FiniteType Γ(W, ⊤) Γ(AffineSpace (ULift.{u} (Fin n)) V, ⊤) :=
    Algebra.FiniteType.of_surjective e'.toAlgHom e'.surjective
  exact pushforwardStructureSheafPseudoCoherentOver_of_relative _ rfl
    (PseudoCoherence.isModuleRelativelyPseudoCoherent_of_algEquiv e'
      (PseudoCoherence.isModuleRelativelyPseudoCoherent_mvPolynomial_of_relative n hV))

end Scheme.Modules

end AlgebraicGeometry

end
