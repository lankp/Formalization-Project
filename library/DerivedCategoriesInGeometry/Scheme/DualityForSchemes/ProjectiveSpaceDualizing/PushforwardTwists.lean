/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceDualizing/PushforwardTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedDirectSums
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import SchemeTheory.CohomologyOfSchemes.Trace

/-!
# Derived direct images of a module placed in one degree

Let `f : X ⟶ Y` be a morphism of schemes and `ℱ` a sheaf of modules on `X`, placed in degree `a`.
The cohomology of its derived direct image in degree `q` is `R^{q-a} f_* ℱ` for `q ≥ a` and zero for
`q < a`. An object of a derived category whose cohomology is concentrated in one degree is its
cohomology object placed in that degree.

## Main results

* `DCAG.Duality.ProjectiveSpaceDualizing.isZero_homology_derivedPushforward_single`: the vanishing
  of the cohomology in degree `q` if `R^{q-a} f_* ℱ = 0`.
* `DCAG.Duality.ProjectiveSpaceDualizing.isoSingleOfConcentrated`: an object with cohomology in one
  degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver twistZeroIsoUnit)
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

universe w u

namespace DCAG.Duality.ProjectiveSpaceDualizing

variable (m : ℕ) (S : Scheme.{u})

/-! ### The derived direct image -/

variable [HasDerivedCategory.{w} (projectiveSpaceOver (m + 1) S).Modules]
  [HasDerivedCategory.{w} S.Modules]

/-- Let `ℱ` be placed in degree `a`. The cohomology of its derived direct image in a degree `q`
vanishes when `R^{q-a} f_* ℱ` does, and below degree `a` it always vanishes; for an arbitrary
morphism of schemes `f`. -/
theorem isZero_homology_derivedPushforward_single {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules] (F : X.Modules)
    (a q : ℤ)
    (h : ∀ k : ℕ, q - a = k → IsZero (((Scheme.Modules.pushforward f).rightDerived k).obj F)) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules q).obj
      ((derivedPushforward f).obj ((DerivedCategory.singleFunctor _ a).obj F))) := by
  rcases lt_or_ge q a with hlt | hle
  · have : ((derivedPushforward f).obj ((DerivedCategory.singleFunctor _ a).obj F)).IsGE a :=
      DCAG.DerivedFunctor.isGE_totalRightDerived_obj _ _ a
    exact DerivedCategory.isZero_of_isGE _ a q hlt
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, q - a = (k : ℤ) := ⟨(q - a).toNat, by lia⟩
    exact IsZero.of_iso (h k hk)
      ((DCAG.Duality.DerivedPushforward.singleCompDerivedPushforwardHomologyIso f a q k hk).app F)

/-- An object of the derived category whose cohomology is concentrated in degree `b`, where it is
isomorphic to `M`, is isomorphic to `M` placed in degree `b`. -/
def isoSingleOfConcentrated {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    (K : DerivedCategory 𝒜) (b : ℤ) (M : 𝒜)
    (h : ∀ q, q ≠ b → IsZero ((DerivedCategory.homologyFunctor 𝒜 q).obj K))
    (e : (DerivedCategory.homologyFunctor 𝒜 b).obj K ≅ M) :
    K ≅ (DerivedCategory.singleFunctor 𝒜 b).obj M :=
  haveI : K.IsGE b := (DerivedCategory.isGE_iff K b).2 fun q hq => h q (by lia)
  haveI : K.IsLE b := (DerivedCategory.isLE_iff K b).2 fun q hq => h q (by lia)
  let Y := (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K b).choose
  let e₁ : K ≅ (DerivedCategory.singleFunctor 𝒜 b).obj Y :=
    (DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K b).choose_spec.some
  e₁ ≪≫ (DerivedCategory.singleFunctor 𝒜 b).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso 𝒜 b).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor 𝒜 b).mapIso e₁.symm ≪≫ e)

end DCAG.Duality.ProjectiveSpaceDualizing

end
