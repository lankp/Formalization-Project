/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.NormalSheaf
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tag 01R3 (1): the conormal sheaf is the pullback of the ideal sheaf of any factorization

[Stacks, Tag 01R2] defines the conormal sheaf of an immersion `i : Z ⟶ X` using one particular
closed-immersion factorization, the canonical one
`i = i.liftCoborder ≫ i.coborderRange.ι` through `AlgebraicGeometry.Scheme.Hom.coborderRange`.
Part (1) of [Stacks, Tag 01R3] says that *every* factorization `i = i' ≫ U.ι` of `i` as a closed
immersion into an open subscheme computes the same sheaf: `𝒞_{Z/X} = (i')^* ℐ`, where
`ℐ = Ker((i')^♯)`.  That comparison is
`DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf`, which this file takes from
`SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison`; what is proved here is
the affine form `i'_* 𝒞_{Z/X} = ℐ/ℐ²` of part (1) and the surjectivity and kernel of the
canonical quotient map.

The geometric input is that `U` is then contained in `i.coborderRange` — the coborder is the
*largest* open in which the image of `i` is closed — so that the two factorizations are related
by the open immersion `X.homOfLE : U.toScheme ⟶ i.coborderRange.toScheme`.

## Main definitions

* `DCAG.Conormal.pushforwardConormalIsoCotangent`: **Tag 01R3 (1)**, on an affine open `V` of
  the subscheme `U` through which the immersion factors, the sections over `V` of the direct
  image of the conormal sheaf are `I/I²`.  This is the `i'_* 𝒞_{Z/X} = ℐ/ℐ²` half of part (1),
  read on affine opens.

## Implementation notes

`DCAG.Conormal.le_coborderRange_of_isClosedImmersion_morphismRestrict` already states the
geometric fact for the *restriction* `i ∣_ U`, so the only work here is to see that `i ∣_ U` is
a closed immersion: `i ⁻¹ᵁ U = ⊤` because `i` factors through `U`, hence `(i ⁻¹ᵁ U).ι` is an
isomorphism, and `i ∣_ U = (i ⁻¹ᵁ U).ι ≫ i'` by cancelling the monomorphism `U.ι`.

`DCAG.Conormal.pushforwardConormalIsoCotangent` is obtained by transporting the sections
along part (1) and then applying `DCAG.Conormal.affineIdealPullbackIsoCotangent`, the affine
computation for a closed immersion, to `i'` directly.  No second factorization is compared:
once part (1) has replaced `i.liftCoborder` by `i'`, the ambient scheme is `U.toScheme` and `i'`
is a closed immersion into it, so the affine computation applies on the nose.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction Opposite

universe u

namespace DCAG.SheafOfModules

/-- The sections over a fixed open of an isomorphism of sheaves of modules.

This is no new notion: it is `rfl`-equal to
`(CategoryTheory.SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.val W).mapIso e`.
It exists only to keep the transport proofs below readable, where the isomorphism appears four
times inside a single `change`. -/
def valObjIso {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : _root_.SheafOfModules.{u} R} (e : M ≅ N) (W : Cᵒᵖ) :
    M.val.obj W ≅ N.val.obj W where
  hom := e.hom.val.app W
  inv := e.inv.val.app W
  hom_inv_id := by
    change (e.hom ≫ e.inv).val.app W = _
    rw [e.hom_inv_id]; rfl
  inv_hom_id := by
    change (e.inv ≫ e.hom).val.app W = _
    rw [e.inv_hom_id]; rfl

end DCAG.SheafOfModules

namespace DCAG.Conormal

/-! ### Tag 01R3, part (1) -/

/-- **The affine form of `i'_* 𝒞_{Z/X} = ℐ/ℐ²`**, with the ring-level data of the affine open
supplied directly instead of through an affine model.  Part (1) replaces the conormal sheaf by
`(i')^* ℐ`, after which this is `DCAG.Conormal.affineIdealPullbackIsoCotangent` for the closed
immersion `i'`. -/
noncomputable def factoredPushforwardConormalIsoCotangent {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) (V : U.toScheme.Opens) (hV : IsAffineOpen V)
    (hVpre : IsAffineOpen (i' ⁻¹ᵁ V)) (hsurj : Function.Surjective (i'.app V).hom)
    (I : Ideal Γ(U.toScheme, V)) (hker : RingHom.ker (i'.app V).hom = I) :
    ((modulePushforward i'.toLRSHom.toShHom).obj (conormalSheaf i)).val.obj (op V) ≅
      ModuleCat.of Γ(U.toScheme, V) I.Cotangent :=
  DCAG.SheafOfModules.valObjIso
      ((modulePushforward i'.toLRSHom.toShHom).mapIso
        (conormalSheafIsoPullbackIdealSheaf i U i' hfac)) (op V) ≪≫
    affineIdealPullbackIsoCotangent i' V hV hVpre hsurj ≪≫
    (Ideal.Cotangent.equivOfEq _ _ hker).toModuleIso

/-- **[Stacks, Tag 01R3] (1), the affine form of `i'_* 𝒞_{Z/X} = ℐ/ℐ²`.**  Let `i : Z ⟶ X` be an
immersion factored as a closed immersion `i' : Z ⟶ U` into an open subscheme, let `V ⊆ U` be an
affine open, and suppose `Z ∩ V = Spec (Γ(U, V) ⧸ I)` over `V`.  Then the sections over `V` of
the direct image along `i'` of the conormal sheaf are canonically `I/I²`.

Part (1) identifies the conormal sheaf with `(i')^* ℐ`, after which this is
`DCAG.Conormal.affineIdealPullbackIsoCotangent` for the closed immersion `i'` — the
ring-theoretic content `I ⊗_R R/I = I/I²` — with the kernel of the map on sections identified
with `I` by the affine model. -/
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
    (by rw [← Scheme.Hom.appLE_preimage_self i' V]
        exact surjective_appLE_of_affineModel i' V hV I e he) I
    (by rw [← Scheme.Hom.appLE_preimage_self i' V]
        exact ker_appLE_eq_of_affineModel i' V hV I e he)

end DCAG.Conormal
