/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/SectionsComplete.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.AlgebraicAndFormalGeometry.QuotientComparison.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackGlobalSections
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Affine
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Schemes.IdealSheafComapMul
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction

/-!
# The quotient `F / I ^ n F` as a direct image

## Main definitions

* `DCAG.Algebraization.idealQuotientPushforwardIso`: `F / I ^ n F ≅ v_* v^* F` for a quasi-coherent
  module `F` and a closed immersion `v` with ideal sheaf `I ^ n`.

## References

* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

section Comparison

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)

/-- Let `v` be a closed immersion with ideal sheaf `I ^ n`. Then `I ^ n` annihilates direct images
along `v`. -/
theorem idealPower_smul_pushforward_eq_bot_of_ker {V : Scheme.{u}} (v : V ⟶ X)
    [IsClosedImmersion v] (hv : v.ker = I ^ n) (M : V.Modules) (U : X.affineOpens) :
    I.ideal U ^ n •
        (⊤ : Submodule Γ(X, U) Γ((Scheme.Modules.pushforward v).obj M, U)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.mpr fun a ha t _ ↦ ?_) bot_le
  have ha' : a ∈ v.ker.ideal U := by
    rwa [hv, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  exact (Submodule.mem_bot _).mpr (pushforward_smul_eq_zero v
    (RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le v U ha')) t)

variable (F : X.Modules) {V : Scheme.{u}} (v : V ⟶ X) [IsClosedImmersion v]
  (hv : v.ker = I ^ n)

include hv

/-- Let `v` be a closed immersion with ideal sheaf `I ^ n`. Every morphism `F ⟶ v_* M` is zero on `I
^ n F`. -/
theorem idealPowerMultiple_ι_comp_eq_zero_of_ker {M : V.Modules}
    (u : F ⟶ (Scheme.Modules.pushforward v).obj M) :
    ((idealPowerMultiple I n F).ι :
        ((idealPowerMultiple I n F).toSheafOfModules : X.Modules) ⟶ F) ≫ u =
      (0 : ((idealPowerMultiple I n F).toSheafOfModules : X.Modules) ⟶ _) :=
  comp_eq_zero_of_idealPowerMultiple_eq_bot I n u
    ((idealPowerMultiple_eq_bot_iff_affine_smul_top I n _).2
      (idealPower_smul_pushforward_eq_bot_of_ker I n v hv M))

/-- The morphism `F / I ^ n F ⟶ v_* v^* F` for a closed immersion `v` with ideal sheaf `I ^ n`. -/
def idealQuotientPushforwardMap :
    idealPowerQuotient I n F ⟶ (Scheme.Modules.pushforward v).obj
      ((Scheme.Modules.pullback v).obj F) :=
  cokernel.desc (C := X.Modules) (idealPowerMultiple I n F).ι
    ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F)
    (idealPowerMultiple_ι_comp_eq_zero_of_ker I n F v hv _)

/-- The composition `F ⟶ F / I ^ n F ⟶ v_* v^* F` is the unit of the adjunction. -/
@[simp]
theorem idealQuotientPushforwardMap_π :
    cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι ≫
        idealQuotientPushforwardMap I n F v hv =
      (Scheme.Modules.pullbackPushforwardAdjunction v).unit.app F :=
  cokernel.π_desc _ _ _

/-- The pullback of `F ⟶ F / I ^ n F` along `v` is an isomorphism. -/
theorem isIso_pullback_map_cokernel_π_of_ker :
    IsIso ((Scheme.Modules.pullback v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) :=
  isIso_map_of_unit_fac (Scheme.Modules.pullbackPushforwardAdjunction v) _
    (idealQuotientPushforwardMap I n F v hv) (idealQuotientPushforwardMap_π I n F v hv)

/-- For a quasi-coherent module `F`, the unit `F / I ^ n F ⟶ v_* v^*(F / I ^ n F)` is an
isomorphism. -/
theorem isIso_unit_app_idealPowerQuotient_of_ker [F.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app
      (idealPowerQuotient I n F)) :=
  DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero v (idealPowerQuotient I n F)
    ((DCAG.ClosedImmersion.annihilatedByKer_iff_ker_ideal v
      (idealPowerQuotient I n F)).mpr fun U a ha m ↦ by
        rw [hv, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply] at ha
        exact affine_sections_annihilated_of_idealPowerMultiple_eq_bot
          (idealPowerMultiple_idealPowerQuotient_eq_bot I n F) U ha m)

/-- For a quasi-coherent module `F`, the morphism `F / I ^ n F ⟶ v_* v^* F` is an isomorphism. -/
theorem isIso_idealQuotientPushforwardMap [F.IsQuasicoherent] :
    IsIso (idealQuotientPushforwardMap I n F v hv) := by
  have hunit := isIso_unit_app_idealPowerQuotient_of_ker I n F v hv
  have hpull := isIso_pullback_map_cokernel_π_of_ker I n F v hv
  have hmap : IsIso ((Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) := by
    dsimp only [CategoryTheory.Functor.comp_map]
    infer_instance
  have key : idealQuotientPushforwardMap I n F v hv ≫
      (Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι) =
      (Scheme.Modules.pullbackPushforwardAdjunction v).unit.app
        (idealPowerQuotient I n F) := by
    rw [← cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι),
      ← Category.assoc, idealQuotientPushforwardMap_π]
    exact ((Scheme.Modules.pullbackPushforwardAdjunction v).unit.naturality
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)).symm
  have h2 : IsIso (idealQuotientPushforwardMap I n F v hv ≫
      (Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι)) := by
    rwa [key]
  exact IsIso.of_isIso_comp_right (idealQuotientPushforwardMap I n F v hv)
    ((Scheme.Modules.pullback v ⋙ Scheme.Modules.pushforward v).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n F).ι))

/-- For a quasi-coherent module `F` and a closed immersion `v` with ideal sheaf `I ^ n`,
`F / I ^ n F ≅ v_* v^* F`. -/
def idealQuotientPushforwardIso [F.IsQuasicoherent] :
    idealPowerQuotient I n F ≅
      (Scheme.Modules.pushforward v).obj ((Scheme.Modules.pullback v).obj F) :=
  haveI := isIso_idealQuotientPushforwardMap I n F v hv
  asIso (idealQuotientPushforwardMap I n F v hv)

/-- The isomorphism `idealQuotientPushforwardIso` is `idealQuotientPushforwardMap`. -/
@[simp]
theorem idealQuotientPushforwardIso_hom [F.IsQuasicoherent] :
    (idealQuotientPushforwardIso I n F v hv).hom = idealQuotientPushforwardMap I n F v hv :=
  rfl

end Comparison

end DCAG.Algebraization
