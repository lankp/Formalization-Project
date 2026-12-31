/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import Preliminaries.Topology.Separation.IsolatedPoint
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of the conormal sheaf over an affine open of a factorization

Let an immersion `i : Z ⟶ X` factor through a closed immersion `i'` into an open `U`, and let `V` be
an affine open of `U` with `i'⁻¹V ≅ Spec (Γ(U, V) ⧸ I)`. The sections over `V` of the direct image
of the conormal sheaf along `i'` are `I / I²`.

## Main definitions

* `DCAG.Conormal.pushforwardConormalIsoCotangent`: this isomorphism.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction Opposite

universe u

namespace DCAG.Conormal

/-- Let `i'` be a closed immersion into an open `U` that factors `i`, and `V` an affine open of `U`
with affine preimage such that `Γ(U, V) ⟶ Γ(Z, i'⁻¹V)` is surjective with kernel `I`. The sections
over `V` of `i'_* 𝒞_{Z/X}` are `I / I²`. -/
noncomputable def factoredPushforwardConormalIsoCotangent {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) (V : U.toScheme.Opens) (hV : IsAffineOpen V)
    (hVpre : IsAffineOpen (i' ⁻¹ᵁ V)) (hsurj : Function.Surjective (i'.app V).hom)
    (I : Ideal Γ(U.toScheme, V)) (hker : RingHom.ker (i'.app V).hom = I) :
    ((modulePushforward i'.toLRSHom.toShHom).obj (conormalSheaf i)).val.obj (op V) ≅
      ModuleCat.of Γ(U.toScheme, V) I.Cotangent :=
  (_root_.SheafOfModules.evaluation _ (op V)).mapIso
      ((modulePushforward i'.toLRSHom.toShHom).mapIso
        (conormalSheafIsoPullbackIdealSheaf i U i' hfac)) ≪≫
    affineIdealPullbackIsoCotangent i' V hV hVpre hsurj ≪≫
    (Ideal.Cotangent.equivOfEq _ _ hker).toModuleIso

/-- Let `i'` be a closed immersion into an open `U` that factors `i`, and `V` an affine open of `U`
with `i'⁻¹V ≅ Spec (Γ(U, V) ⧸ I)`. The sections over `V` of `i'_* 𝒞_{Z/X}` are `I / I²` ([Stacks,
Tag 01R3], part (1)). -/
@[stacks 01R3 "part (1): pushforward is the ideal modulo its square"]
noncomputable def pushforwardConormalIsoCotangent {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) (V : U.toScheme.Opens) (hV : IsAffineOpen V)
    (I : Ideal Γ(U.toScheme, V))
    (e : CategoryTheory.Limits.pullback i' V.ι ≅ Spec (.of (Γ(U.toScheme, V) ⧸ I)))
    (he : CategoryTheory.Limits.pullback.snd i' V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ((modulePushforward i'.toLRSHom.toShHom).obj (conormalSheaf i)).val.obj (op V) ≅
      ModuleCat.of Γ(U.toScheme, V) I.Cotangent :=
  factoredPushforwardConormalIsoCotangent i U i' hfac V hV
    (isAffineOpen_preimage_of_affineModel i' V I e)
    (by rw [← Scheme.Hom.appLE_eq_app i' (U := V)]
        exact surjective_appLE_of_affineModel i' V hV I e he) I
    (by rw [← Scheme.Hom.appLE_eq_app i' (U := V)]
        exact ker_appLE_eq_of_affineModel i' V hV I e he)

end DCAG.Conormal
