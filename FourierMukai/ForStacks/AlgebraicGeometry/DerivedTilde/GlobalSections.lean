/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.AlgebraicGeometry.DerivedGlobalSectionsLinear
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineDerivedEquivalenceStandard
import StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.SchemeCoherentDerivedHom

/-!
# Derived global sections and derived sheafification on an affine scheme

For a commutative ring $R$, the adjoint equivalence
$\widetilde{(-)} \colon D(R) \leftrightarrows D_{\mathrm{qc}}(\operatorname{Spec} R) \colon
R\Gamma(\operatorname{Spec} R, -)$ of [Stacks, Tag 06Z0], in the form of isomorphisms of objects,
and its restriction to bounded complexes with coherent cohomology.

## Main definitions

* `AlgebraicGeometry.derivedGlobalSectionsTildeIso`: $R\Gamma(\operatorname{Spec} R, \widetilde M)
  \cong M$ for $M \in D(R)$.
* `AlgebraicGeometry.tildeDerivedGlobalSectionsIso`: $\widetilde{R\Gamma(\operatorname{Spec} R, A)}
  \cong A$ for $A$ with quasi-coherent cohomology.
* `AlgebraicGeometry.derivedGlobalSectionsHomShiftLinearEquiv`: $\operatorname{Hom}(E, F[n]) \cong
  \operatorname{Hom}_{D(R)}(R\Gamma(E), R\Gamma(F)[n])$ for $E$, $F$ with quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.derivedGlobalSectionsOver_map_tildeDerivedGlobalSectionsIso_hom`: the
  compatibility of the first two isomorphisms.
* `AlgebraicGeometry.derivedCategoryBBounded_finite_derivedGlobalSectionsOver`: $R\Gamma$ carries
  $D^b_{\mathrm{coh}}(\operatorname{Spec} R)$ into $D^b_{\mathrm{coh}}(R)$.
* `AlgebraicGeometry.isPseudoCoherent_of_derivedCategoryBBounded_finite`: over a Noetherian ring,
  an object of $D^b_{\mathrm{coh}}(R)$ is pseudo-coherent.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.

## References

* [Stacks, Tags 06Z0, 066E]
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable (R : CommRingCat.{u})

/-- For every object $M$ of $D(R)$, the derived global sections of its derived sheafification
are $M$: the inverse of the unit of the adjoint equivalence of [Stacks, Tag 06Z0]
(`AlgebraicGeometry.StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_unit`). -/
def derivedGlobalSectionsTildeIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).obj ((tilde.functor R).mapDerivedCategory.obj M) ≅
      M :=
  have := StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_unit R
  ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso ((derivedTildeCompι R).app M)).symm ≪≫
    (asIso ((derivedTildeGlobalSectionsAdjunction R).val.unit.app M)).symm

/-- For every object $A$ of $D(\mathcal{O}_{\operatorname{Spec} R})$ with quasi-coherent
cohomology sheaves, the derived sheafification of its derived global sections is $A$: the counit
of the adjoint equivalence of [Stacks, Tag 06Z0]
(`AlgebraicGeometry.StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_counit_app`). -/
def tildeDerivedGlobalSectionsIso (A : DerivedCategory (Spec R).Modules)
    (hA : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj A).IsQuasicoherent) :
    (tilde.functor R).mapDerivedCategory.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A) ≅
      A :=
  have : IsIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app A) :=
    StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_counit_app R ⟨A, hA⟩
  ((derivedTildeCompι R).app ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A)).symm ≪≫
    asIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app A)

variable {R}

/-- The cohomology sheaves of an object of $D_{\mathrm{coh}}(\mathcal{O}_X)$ are
quasi-coherent. -/
theorem isQuasicoherent_homology_of_derivedCategoryB_isCoherent {X : Scheme.{u}}
    {A : DerivedCategory X.Modules}
    (hA : DerivedCategoryB.derivedCategoryB (fun M : X.Modules ↦ M.IsCoherent) A) (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj A).IsQuasicoherent :=
  have := hA n
  isQuasicoherent_of_isCoherent _

/-- The derived global sections of an object of
$D^b_{\mathrm{coh}}(\mathcal{O}_{\operatorname{Spec} R})$ lie in $D^b_{\mathrm{coh}}(R)$: they
are cohomologically bounded with finite cohomology modules. -/
theorem derivedCategoryBBounded_finite_derivedGlobalSectionsOver
    {A : DerivedCategory (Spec R).Modules}
    (hA : DerivedCategoryB.derivedCategoryBBounded (fun M : (Spec R).Modules ↦ M.IsCoherent) A) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : ModuleCat.{u} R ↦ Module.Finite R N)
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A) := by
  let e := tildeDerivedGlobalSectionsIso R A
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent hA.2)
  obtain ⟨⟨a, ha⟩, hb⟩ := hA.1
  refine ⟨⟨⟨a, fun i hi ↦ ?_⟩, ?_⟩, fun n ↦ ?_⟩
  · exact (StandardModel.isZero_homology_mapDerivedCategory_obj_iff R _ i).1
      ((ha i hi).of_iso ((DerivedCategory.homologyFunctor (Spec R).Modules i).mapIso e))
  · exact (isBoundedAbove_tilde_mapDerivedCategory_obj_iff R _).1
      (DerivedCategoryB.isBoundedAbove_of_iso e.symm hb)
  · exact finite_homology_of_isCoherent_homology_tilde R _ n (isCoherent_of_modulesIso
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso e).symm (hA.2 n))

/-- Over a Noetherian ring, an object of $D^b_{\mathrm{coh}}(R)$ is pseudo-coherent
([Stacks, Tag 066E]). -/
theorem isPseudoCoherent_of_derivedCategoryBBounded_finite [IsNoetherianRing R]
    {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun N : ModuleCat.{u} R ↦ Module.Finite R N) K) :
    StacksDraft.PseudoCoherence.IsPseudoCoherent K :=
  ((StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    K 0 (R : Type u)).2.1).2 ⟨hK.1.2, hK.2⟩

/-- If the cohomology sheaves of an object $F$ of $D(\mathcal{O}_X)$ are quasi-coherent, so are
those of its translates. -/
theorem isQuasicoherent_homology_shift {X : Scheme.{u}} {F : DerivedCategory X.Modules}
    (hF : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj F).IsQuasicoherent)
    (m n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj (F⟦m⟧)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso m n (m + n) rfl).app F).symm (hF _)

variable (R)

/-- The two isomorphisms of [Stacks, Tag 06Z0] are compatible: derived global sections carry
$\widetilde{R\Gamma(A)} \cong A$ to $R\Gamma(\widetilde{R\Gamma(A)}) \cong R\Gamma(A)$.  This is a
triangle identity of the adjunction. -/
theorem derivedGlobalSectionsOver_map_tildeDerivedGlobalSectionsIso_hom
    (A : DerivedCategory (Spec R).Modules)
    (hA : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj A).IsQuasicoherent) :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).map (tildeDerivedGlobalSectionsIso R A hA).hom =
      (derivedGlobalSectionsTildeIso R ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A)).hom := by
  have hc : IsIso ((derivedTildeGlobalSectionsAdjunction R).val.counit.app A) :=
    StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_counit_app R ⟨A, hA⟩
  have hu := StandardModel.isIso_derivedTildeGlobalSectionsAdjunction_unit R
  have h := (derivedTildeGlobalSectionsAdjunction R).val.right_triangle_components A
  refine ((derivedGlobalSectionsOver (𝟙 (Spec R))).map_comp _ _).trans ?_
  refine congrArg (fun y ↦ (derivedGlobalSectionsOver (𝟙 (Spec R))).map
    ((derivedTildeCompι R).app ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A)).inv ≫ y) ?_
  exact IsIso.eq_inv_of_hom_inv_id h

/-- Derived global sections on $\operatorname{Spec} R$ are bijective on the morphisms between
objects with quasi-coherent cohomology sheaves, being an equivalence on these
(`AlgebraicGeometry.StandardModel.derivedGlobalSectionsQuasicoherent_isEquivalence`,
[Stacks, Tag 06Z0]). -/
theorem bijective_derivedGlobalSectionsOver_map (E F : DerivedCategory (Spec R).Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent)
    (hF : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent) :
    Function.Bijective (fun u : E ⟶ F ↦ (derivedGlobalSectionsOver (𝟙 (Spec R))).map u) := by
  have := StandardModel.derivedGlobalSectionsQuasicoherent_isEquivalence R
  let P := StandardModel.derivedQuasicoherent R
  have h1 := (Functor.FullyFaithful.ofFullyFaithful
    (derivedGlobalSectionsQuasicoherent R)).map_bijective (X := ⟨E, hE⟩) (Y := ⟨F, hF⟩)
  have h2 := P.fullyFaithfulι.map_bijective (X := ⟨E, hE⟩) (Y := ⟨F, hF⟩)
  exact (Function.Bijective.of_comp_iff _ h2).1 h1

/-- For $E$, $F$ in $D(\mathcal{O}_{\operatorname{Spec} R})$ with quasi-coherent cohomology sheaves,
derived global sections give an $R$-linear isomorphism
$\operatorname{Hom}(E, F[n]) \cong \operatorname{Hom}_{D(R)}(R\Gamma(E), R\Gamma(F)[n])$
([Stacks, Tag 06Z0]). -/
def derivedGlobalSectionsHomShiftLinearEquiv (E F : DerivedCategory (Spec R).Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent)
    (hF : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent)
    (n : ℤ) :
    letI := Scheme.linearOver (A := R) (𝟙 (Spec R))
    (E ⟶ F⟦n⟧) ≃ₗ[R] ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj E ⟶
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj F)⟦n⟧) :=
  letI := Scheme.linearOver (A := R) (𝟙 (Spec R))
  haveI := globalSectionsOver_linearOver (A := R) (𝟙 (Spec R))
  haveI : (derivedGlobalSectionsOver (𝟙 (Spec R))).Linear R :=
    Functor.IsRightDerivedFunctor.linear R (derivedGlobalSectionsOver (𝟙 (Spec R)))
      (derivedGlobalSectionsOverUnit (𝟙 (Spec R)))
      (HomotopyCategory.quasiIso (Spec R).Modules (ComplexShape.up ℤ))
  (LinearEquiv.ofBijective ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapLinearMap R)
    (bijective_derivedGlobalSectionsOver_map R E (F⟦n⟧) hE
      (isQuasicoherent_homology_shift hF n))).trans
    (Linear.homCongr R (Iso.refl _)
      (((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso n).app F))

/-- The isomorphism `derivedGlobalSectionsHomShiftLinearEquiv` applies the functor $R\Gamma$. -/
theorem derivedGlobalSectionsHomShiftLinearEquiv_apply
    (E F : DerivedCategory (Spec R).Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj E).IsQuasicoherent)
    (hF : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent)
    (n : ℤ) (u : E ⟶ F⟦n⟧) :
    derivedGlobalSectionsHomShiftLinearEquiv R E F hE hF n u =
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map u ≫
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso n).hom.app F :=
  (Linear.homCongr_apply R (Iso.refl _)
      (((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso n).app F) _).trans
    (eq_whisker (Category.id_comp _) _)

end AlgebraicGeometry
