/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/Linear.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionPerfect
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.BifunctorLinear
public import Preliminaries.DerivedCategories.Linear
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic

/-!
# Derived functors of schemes over a ring are linear

Let `R` be a commutative ring. For schemes over `Spec R` the derived direct image, the derived
pullback, the derived tensor product with a fixed complex, and therefore the Fourier-Mukai
functors, are `R`-linear for the structure `AlgebraicGeometry.modulesLinear`.

## Main definitions

* `AlgebraicGeometry.overPullback`: `A ×_R B` as a scheme over `Spec R`.

## Main results

* `AlgebraicGeometry.derivedPushforward_linear`: `Rf_*` is `R`-linear.
* `AlgebraicGeometry.derivedPullback_linear`: `Lf^*` is `R`-linear.
* `AlgebraicGeometry.derivedTensor_flip_obj_linear`: `- ⊗^𝐋 K` is `R`-linear.
* `AlgebraicGeometry.fourierMukai_linear`: the Fourier-Mukai functor of a kernel on `A ×_R B` is
  `R`-linear.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable (R : Type u) [CommRing R] {X Y : Over (Spec (.of R))} (f : X ⟶ Y)

/-- The derived direct image along a morphism of schemes over `Spec R` is `R`-linear. -/
theorem derivedPushforward_linear :
    letI : Linear R (SheafOfModules (structureSheafRing X.left.toRingedSpace)) :=
      modulesLinear R X
    letI : Linear R (SheafOfModules (structureSheafRing Y.left.toRingedSpace)) :=
      modulesLinear R Y
    (derivedPushforward f.left.toLRSHom.toShHom).Linear R := by
  let : Linear R (SheafOfModules (structureSheafRing X.left.toRingedSpace)) :=
    modulesLinear R X
  let : Linear R (SheafOfModules (structureSheafRing Y.left.toRingedSpace)) :=
    modulesLinear R Y
  have : (RingedSpaceModuleAdjunction.modulePushforward f.left.toLRSHom.toShHom).Linear R :=
    over_pushforward_linear R f
  exact Functor.IsRightDerivedFunctor.linear R
    (derivedPushforward f.left.toLRSHom.toShHom)
    ((pushforwardToDerivedCategory f.left.toLRSHom.toShHom).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

/-- The derived pullback along a morphism of schemes over `Spec R` is `R`-linear. -/
theorem derivedPullback_linear :
    letI : Linear R (SheafOfModules (structureSheafRing X.left.toRingedSpace)) :=
      modulesLinear R X
    letI : Linear R (SheafOfModules (structureSheafRing Y.left.toRingedSpace)) :=
      modulesLinear R Y
    (derivedPullback f.left.toLRSHom.toShHom).Linear R := by
  let : Linear R (SheafOfModules (structureSheafRing X.left.toRingedSpace)) :=
    modulesLinear R X
  let : Linear R (SheafOfModules (structureSheafRing Y.left.toRingedSpace)) :=
    modulesLinear R Y
  have : (RingedSpaceModuleAdjunction.modulePullback f.left.toLRSHom.toShHom).Linear R :=
    over_pullback_linear R f
  exact Functor.linear_of_isLeftDerivedFunctor R
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
    (derivedPullback f.left.toLRSHom.toShHom)
    ((pullbackOnHomotopy f.left.toLRSHom.toShHom).totalLeftDerivedCounit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))

/-! ### The derived tensor product -/

section Tensor

variable (Z : Over (Spec (.of R)))

/-- The functor `- ⊗ M` on the modules on a scheme over `Spec R` is `R`-linear. -/
theorem sheafTensor_flip_obj_linear (M : SheafOfModules.{u} (ringSheaf Z.left)) :
    letI := modulesLinear R Z
    (show Z.left.Modules ⥤ Z.left.Modules from
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Z.left.presheaf, Z.left.IsSheaf⟩).flip.obj M).Linear R := by
  let := modulesLinear R Z
  have := tensorLeft_linear R Z M
  exact Functor.linear_of_iso _
    ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding
      (⟨Z.left.presheaf, Z.left.IsSheaf⟩ :
        Sheaf (Opens.grothendieckTopology Z.left) CommRingCat)).app
        (show SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf
          (⟨Z.left.presheaf, Z.left.IsSheaf⟩ : Sheaf (Opens.grothendieckTopology Z.left)
            CommRingCat)) from M))

/-- The functor `- ⊗^𝐋 L` on `D(𝒪_Z)` is `R`-linear for a K-flat complex `L` on a scheme `Z` over
`Spec R`. -/
private theorem derivedTensor_flip_obj_Q_linear
    (L : CochainComplex (DCAG.DerivedTensor.RingedSite.Modules Z.left.toRingedSpace.sheaf) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat Z.left.toRingedSpace.sheaf L) :
    letI : Linear R (DCAG.DerivedTensor.RingedSite.Modules Z.left.toRingedSpace.sheaf) :=
      modulesLinear R Z
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      Z.left.toRingedSpace.sheaf).flip.obj (DerivedCategory.Q.obj L)).Linear R := by
  let : Linear R (DCAG.DerivedTensor.RingedSite.Modules Z.left.toRingedSpace.sheaf) :=
    modulesLinear R Z
  let T := DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    Z.left.toRingedSpace.sheaf
  let F₀ := DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.left.toRingedSpace.sheaf
  have : ∀ M, (F₀.flip.obj M).Linear R := fun M ↦ sheafTensor_flip_obj_linear R Z M
  let F := (F₀.map₂HomologicalComplex (ComplexShape.up ℤ)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj L ⋙ DerivedCategory.Q
  have := HomologicalComplex.linear_map₂HomologicalComplex_flip_obj R
    (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ) F₀ (ComplexShape.up ℤ) L
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) F
      (T.tensor.flip.obj (DerivedCategory.Q.obj L)) :=
    ⟨NatIso.ofComponents (fun K' ↦ T.comparisonRight K' L hL) (fun {K' K''} f ↦ by
      have h := T.comparisonRight_naturality f (𝟙 L) hL hL
      simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
      exact h)⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) R F
    (T.tensor.flip.obj (DerivedCategory.Q.obj L))).1 inferInstance

/-- The functor `- ⊗^𝐋 K` on `D(𝒪_Z)` is `R`-linear for a scheme `Z` over `Spec R`. -/
theorem derivedTensor_flip_obj_linear (K : DerivedCategory Z.left.Modules) :
    letI : Linear R (DCAG.DerivedTensor.RingedSite.Modules Z.left.toRingedSpace.sheaf) :=
      modulesLinear R Z
    ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      Z.left.toRingedSpace.sheaf).flip.obj K).Linear R := by
  let : Linear R (DCAG.DerivedTensor.RingedSite.Modules Z.left.toRingedSpace.sheaf) :=
    modulesLinear R Z
  obtain ⟨L, p, hL, -, hp, -⟩ := DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution
    Z.left.toRingedSpace.sheaf (DerivedCategory.Q.objPreimage K)
  have : IsIso (DerivedCategory.Q.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  let e : DerivedCategory.Q.obj L ≅ K :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  have := derivedTensor_flip_obj_Q_linear R Z L hL
  exact Functor.linear_of_iso _ ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
    Z.left.toRingedSpace.sheaf).flip.mapIso e)

end Tensor

/-! ### The Fourier-Mukai functor -/

/-- The fibre product `A ×_R B` of two schemes over `Spec R`, as a scheme over `Spec R`. An
abbreviation, so that its underlying scheme is seen to be the fibre product. -/
abbrev overPullback (A B : Over (Spec (.of R))) : Over (Spec (.of R)) :=
  Over.mk (pullback.fst A.hom B.hom ≫ A.hom)

/-- The Fourier-Mukai functor of a kernel on `A ×_R B` is `R`-linear, for schemes `A` and `B` over
`Spec R`. -/
theorem fourierMukai_linear (A B : Over (Spec (.of R)))
    (M : DerivedCategory (pullback A.hom B.hom).Modules) :
    letI : Linear R A.left.Modules := modulesLinear R A
    letI : Linear R B.left.Modules := modulesLinear R B
    (fourierMukai A.hom B.hom M).Linear R := by
  let : Linear R A.left.Modules := modulesLinear R A
  let : Linear R B.left.Modules := modulesLinear R B
  let : Linear R (pullback A.hom B.hom).Modules := modulesLinear R (overPullback R A B)
  have h₁ : (fourierMukaiPullback A.hom B.hom).Linear R := derivedPullback_linear R
    (Over.homMk (pullback.fst A.hom B.hom) rfl : overPullback R A B ⟶ A)
  have h₃ : (fourierMukaiPushforward A.hom B.hom).Linear R := derivedPushforward_linear R
    (Over.homMk (pullback.snd A.hom B.hom) pullback.condition.symm : overPullback R A B ⟶ B)
  have h₂ : (fourierMukaiTensor A.hom B.hom M).Linear R :=
    derivedTensor_flip_obj_linear R (overPullback R A B) M
  exact Functor.instLinearComp (F := fourierMukaiPullback A.hom B.hom)
    (G := fourierMukaiTensor A.hom B.hom M ⋙ fourierMukaiPushforward A.hom B.hom)

end AlgebraicGeometry
