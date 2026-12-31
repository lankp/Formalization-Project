/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCoherentImage/Basic.lean,
StacksFrontier/Topology/Sheaves/Cohomology/LocalCohomology/PushforwardCoherence/
RestrictPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering

/-!
# Restriction of higher direct images to an open subscheme

Let $f : X \to S$ be a morphism of schemes and $V \subseteq S$ an open subset.  For an $\mathcal
O_X$-module $\mathcal F$, $(R^p f_* \mathcal F)|_V \cong R^p (f|_{f^{-1}(V)})_* (\mathcal
F|_{f^{-1}(V)})$.  This is the statement for ringed spaces, for the restriction functors and the
restricted morphism of Mathlib.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pushforwardRestrictIso`: the case of $f_*$.
* `AlgebraicGeometry.Scheme.Modules.higherDirectImageRestrictIso`: the case of $R^p f_*$, as the
  $p$-th right derived functor.
* `AlgebraicGeometry.Scheme.Modules.higherDirectImagePlusRestrictIso`: the same for the cohomology
  in degree $p$ of the derived functor on bounded below complexes.

## Main results

* `AlgebraicGeometry.Scheme.restrictedMorphism_toShHom`: the restriction of a morphism of ringed
  spaces is Mathlib's `f ∣_ V`.
* `AlgebraicGeometry.Scheme.Modules.restrictFunctor_eq_moduleRestriction`: the two restriction
  functors are equal.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The restriction $f^{-1}(V) \to V$ of a morphism of schemes, as a morphism of ringed spaces, is
the restriction of the morphism of ringed spaces. -/
theorem restrictedMorphism_toShHom (f : X ⟶ S) (V : S.Opens) :
    restrictedMorphism f.toLRSHom.toShHom V = (f ∣_ V).toLRSHom.toShHom := by
  have hmono : Mono (openSubspaceInclusion S.toRingedSpace V) := by
    change Mono V.ι.toLRSHom.toShHom
    infer_instance
  refine (cancel_mono (openSubspaceInclusion S.toRingedSpace V)).1 ?_
  rw [← restrictedMorphism_comp_openSubspaceInclusion]
  exact congrArg (fun g ↦ g.toLRSHom.toShHom) (morphismRestrict_ι f V).symm

namespace Modules

/-- The two restriction functors to an open subscheme are isomorphic: on sections the isomorphism is
the identity. -/
def restrictFunctorIsoModuleRestriction (X : Scheme.{u}) (V : X.Opens) :
    restrictFunctor V.ι ≅ moduleRestriction X.toRingedSpace V :=
  SheafOfModules.pushforwardCongr (by
    ext W x
    exact congrArg
      (fun e : _ ≅ _ ↦ ConcreteCategory.hom ((forget₂ CommRingCat RingCat).map e.inv) x)
      (Scheme.Opens.ι_appIso V W.unop))

/-- The two restriction functors to an open subscheme are equal. -/
theorem restrictFunctor_eq_moduleRestriction (X : Scheme.{u}) (V : X.Opens) :
    restrictFunctor V.ι = moduleRestriction X.toRingedSpace V := by
  change restrictFunctor V.ι = restMod (asRingSheafedSpace X.toRingedSpace) V
  unfold restrictFunctor restMod
  congr 1
  ext W x
  exact congrArg (fun e : _ ≅ _ ↦ ConcreteCategory.hom ((forget₂ CommRingCat RingCat).map e.inv) x)
    (Scheme.Opens.ι_appIso V W.unop)

/-- The direct image along $f^{-1}(V) \to V$ is the direct image for the morphism of ringed spaces.
-/
theorem pushforward_morphismRestrict_eq (f : X ⟶ S) (V : S.Opens) :
    pushforward (f ∣_ V) = modulePushforward (restrictedMorphism f.toLRSHom.toShHom V) :=
  congrArg (fun g ↦ modulePushforward g) (restrictedMorphism_toShHom f V).symm

/-- $(f|_{f^{-1}(V)})_* (\mathcal F|_{f^{-1}(V)}) \cong (f_* \mathcal F)|_V$, naturally in
$\mathcal F$. -/
def pushforwardRestrictIso (f : X ⟶ S) (V : S.Opens) :
    restrictFunctor (f ⁻¹ᵁ V).ι ⋙ pushforward (f ∣_ V) ≅
      pushforward f ⋙ restrictFunctor V.ι := by
  rw [restrictFunctor_eq_moduleRestriction X (f ⁻¹ᵁ V), restrictFunctor_eq_moduleRestriction S V,
    pushforward_morphismRestrict_eq f V]
  exact modulePushforwardRestrictIso f.toLRSHom.toShHom V

/-- $R^p (f|_{f^{-1}(V)})_* (\mathcal F|_{f^{-1}(V)}) \cong (R^p f_* \mathcal F)|_V$, naturally in
$\mathcal F$. -/
def higherDirectImageRestrictIso (f : X ⟶ S) (V : S.Opens) (p : ℕ) :
    restrictFunctor (f ⁻¹ᵁ V).ι ⋙ (pushforward (f ∣_ V)).rightDerived p ≅
      (pushforward f).rightDerived p ⋙ restrictFunctor V.ι := by
  simp only [pushforward_morphismRestrict_eq f V]
  exact Functor.isoWhiskerRight (restrictFunctorIsoModuleRestriction X (f ⁻¹ᵁ V)) _ ≪≫
    DCAG.Cohomology.HigherDirectImage.higherDirectImageRestrictIso f.toLRSHom.toShHom V p ≪≫
    Functor.isoWhiskerLeft _ (restrictFunctorIsoModuleRestriction S V).symm

attribute [local instance] HasDerivedCategory.standard

/-- The isomorphism `higherDirectImageRestrictIso` for the cohomology in degree $p$ of the derived
functor on bounded below complexes. -/
def higherDirectImagePlusRestrictIso (f : X ⟶ S) (V : S.Opens) (p : ℕ) :
    restrictFunctor (f ⁻¹ᵁ V).ι ⋙ (pushforward (f ∣_ V)).rightDerivedPlus (p : ℤ) ≅
      (pushforward f).rightDerivedPlus (p : ℤ) ⋙ restrictFunctor V.ι :=
  Functor.isoWhiskerLeft _
      (DCAG.DerivedIndexing.rightDerivedIso (pushforward (f ∣_ V)) p).symm ≪≫
    higherDirectImageRestrictIso f V p ≪≫
    Functor.isoWhiskerRight (DCAG.DerivedIndexing.rightDerivedIso (pushforward f) p) _

end Modules

end AlgebraicGeometry.Scheme

end
