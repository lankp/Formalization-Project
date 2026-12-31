/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyAffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseChangePushforwardTensor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperCohomologyFiniteAlgebra
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyNaturality
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward

/-!
# The cohomology of `ℱ ⊗_A R` over an affine base

Let `q : W ⟶ V` be a morphism of affine schemes, `A = Γ(V)`, `R = Γ(W)`, `X` an algebraic space over
`V`, `X' = W ×_V X` and `ℱ'` the inverse image of a quasi-coherent module `ℱ` on `X`. Then
`H^i(X, ℱ ⊗_A R) ≅ H^i(X', ℱ')`, since `X' ⟶ X` is affine.

## References

* [Stacks Project, Tag 08B1](https://stacks.math.columbia.edu/tag/08B1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules
open scoped IsMulCommutative

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cohomology of an abelian sheaf isomorphic to a module -/

section Comparison

variable {X : AlgebraicSpaces B S hS}

/-- An isomorphism of a sheaf of abelian groups `𝒢` with a module `M` gives `H^i(X, 𝒢) ≅ H^i(X, M)`.
-/
def cohomologyIsoOfAbelianSheafIso
    {𝒢 : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}}
    {M : Modules.{u, u} B S hS X.1 X.2} (e : 𝒢 ≅ (moduleToAbelianSheaf B S hS X).obj M) (i : ℕ) :
    ((Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived i).obj 𝒢 ≅
      (forget₂ _ AddCommGrpCat.{u + 1}).obj ((spaceCohomology B S hS X i).obj M) :=
  ((Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived i).mapIso e ≪≫
    ((moduleCohomologyForgetIso B S hS X i).app M).symm

/-- A composite `e₁ ≪≫ e₂.symm` commutes with endomorphisms if `e₁` and `e₂` do. -/
private theorem trans_symm_hom_naturality {C : Type*} [Category C] {P Q R : C} (e₁ : P ≅ Q)
    (e₂ : R ≅ Q) (w : P ⟶ P) (m : Q ⟶ Q) (n : R ⟶ R) (h₁ : w ≫ e₁.hom = e₁.hom ≫ m)
    (h₂ : n ≫ e₂.hom = e₂.hom ≫ m) : w ≫ (e₁ ≪≫ e₂.symm).hom = (e₁ ≪≫ e₂.symm).hom ≫ n := by
  have h₂' : m ≫ e₂.inv = e₂.inv ≫ n := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% h₁, h₂', Category.assoc]

/-- The isomorphism `H^i(X, 𝒢) ≅ H^i(X, M)` commutes with corresponding endomorphisms of `𝒢` and
`M`. -/
theorem cohomologyIsoOfAbelianSheafIso_hom_naturality
    {𝒢 : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}}
    {M : Modules.{u, u} B S hS X.1 X.2} (e : 𝒢 ≅ (moduleToAbelianSheaf B S hS X).obj M) (i : ℕ)
    (w : 𝒢 ⟶ 𝒢) (g : M ⟶ M) (h : w ≫ e.hom = e.hom ≫ (moduleToAbelianSheaf B S hS X).map g) :
    ((Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived i).map w ≫
        (cohomologyIsoOfAbelianSheafIso B S hS e i).hom =
      (cohomologyIsoOfAbelianSheafIso B S hS e i).hom ≫
        (forget₂ _ AddCommGrpCat.{u + 1}).map ((spaceCohomology B S hS X i).map g) := by
  have h1 := congrArg ((Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived
    i).map h
  rw [Functor.map_comp, Functor.map_comp] at h1
  exact trans_symm_hom_naturality _ _ _ _ _ h1
    ((moduleCohomologyForgetIso B S hS X i).hom.naturality g)

/-- Multiplication by a global function on a module induces multiplication by it on the cohomology.
-/
theorem spaceCohomology_map_globalSmul_apply (i : ℕ) (M : Modules.{u, u} B S hS X.1 X.2)
    (s : GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (y : (spaceCohomology B S hS X i).obj M) :
    ((spaceCohomology B S hS X i).map (globalSmul _ s M)).hom y = s • y :=
  congrArg (fun m ↦ m.hom y) (spaceCohomology_map_globalSmul B S hS X s M i)

end Comparison

/-! ### The comparison over an affine base -/

section Affine

variable {V W : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] (q : W ⟶ V) {X : AlgebraicSpaces B S hS}
  (p : X ⟶ schemeSpace V) (F : Modules.{u, u} B S hS X.1 X.2)

/-- The projection `W ×_V X ⟶ X` is affine. -/
theorem isAffineHom_pullback_snd_schemeSpaceMap :
    IsAffineHom B S hS (pullback.snd (schemeSpaceMap q) p).hom :=
  IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _
    (IsPullback.of_hasPullback (schemeSpaceMap q) p)) (isAffineHom_yoneda_map B S hS q)

/-- The isomorphism `H^i(X, ℱ ⊗_A R) ≅ H^i(X', ℱ')` for a quasi-coherent `ℱ`. -/
abbrev cohomologySectionsTensorBaseChangeIso (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    (cohomologySectionsTensor B S hS X (baseFunctionsToGlobalSections B S hS p) F i).obj
        (baseChangeTensorModule B S hS q) ≅
      (forget₂ _ AddCommGrpCat.{u + 1}).obj ((spaceCohomology B S hS (pullback (schemeSpaceMap q) p)
        i).obj ((modulePullback B S hS (pullback.snd (schemeSpaceMap q) p)).obj F)) :=
  cohomologyIsoOfAbelianSheafIso B S hS (sectionsTensorPushforwardPullbackIso B S hS p q
      (pullback.fst _ _) (IsPullback.of_hasPullback (schemeSpaceMap q) p)
      (relativelyRepresentable_of_isAffineHom B S hS _
        (isAffineHom_pullback_snd_schemeSpaceMap B S hS q p)) F hF) i ≪≫
    (cohomologyIsoOfIsAffineHom B S hS _ (isAffineHom_pullback_snd_schemeSpaceMap B S hS q p) _
      (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS _ F hF) i).symm

/-- The isomorphism `H^i(X, ℱ ⊗_A R) ≅ H^i(X', ℱ')` commutes with the actions of `R`. -/
theorem cohomologySectionsTensorBaseChangeIso_hom_naturality (hF : F.IsQuasicoherentOnSite)
    (i : ℕ) (r : Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) :
    (cohomologySectionsTensor B S hS X (baseFunctionsToGlobalSections B S hS p) F i).map
        (baseChangeTensorModuleMul B S hS q r) ≫
        (cohomologySectionsTensorBaseChangeIso B S hS q p F hF i).hom =
      (cohomologySectionsTensorBaseChangeIso B S hS q p F hF i).hom ≫
        (forget₂ _ AddCommGrpCat.{u + 1}).map
          ((spaceCohomology B S hS (pullback (schemeSpaceMap q) p) i).map
            (globalSmul _ (pullbackFunction B S hS (pullback.fst (schemeSpaceMap q) p) r)
              ((modulePullback B S hS (pullback.snd (schemeSpaceMap q) p)).obj F))) := by
  have hpr := isAffineHom_pullback_snd_schemeSpaceMap B S hS q p
  have hF' := isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
    (pullback.snd (schemeSpaceMap q) p) F hF
  have h1 := cohomologyIsoOfAbelianSheafIso_hom_naturality B S hS
    (sectionsTensorPushforwardPullbackIso B S hS p q
      (pullback.fst _ _) (IsPullback.of_hasPullback (schemeSpaceMap q) p)
      (relativelyRepresentable_of_isAffineHom B S hS _ hpr) F hF) i _ _
    (sectionsTensorPushforwardPullbackIso_hom_naturality B S hS p q (pullback.fst _ _)
      (IsPullback.of_hasPullback (schemeSpaceMap q) p)
      (relativelyRepresentable_of_isAffineHom B S hS _ hpr) F hF r)
  have h2 := cohomologyIsoOfIsAffineHom_hom_naturality B S hS _ hpr
    (globalSmul _ (pullbackFunction B S hS (pullback.fst (schemeSpaceMap q) p) r)
      ((modulePullback B S hS (pullback.snd (schemeSpaceMap q) p)).obj F)) hF' hF' i
  exact trans_symm_hom_naturality _ _ _ _ _ h1
    (by convert h2 using 2)

end Affine

end AlgebraicGeometry.Space
