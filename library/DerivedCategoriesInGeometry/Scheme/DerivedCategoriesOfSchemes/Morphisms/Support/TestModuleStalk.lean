/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/TestModuleStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Preliminaries.CohomologyOfSheaves.StalkAdicHomologyBridge
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier

/-!
# The stalk of the ideal-power test module, and its pullback

`AlgebraicGeometry.pointTestModule x t` is the `𝒪_X`-module `𝒪_X/𝔪_x^t`, built as the direct
image of the structure sheaf of the closed subscheme cut out by the `t`-th power of the
vanishing ideal sheaf of `closure {x}`. This file computes its stalk and the stalk of its
pullback, and packages the result as the system of ideal-power quotients that the adic
machinery of [Stacks, Tag 0EGV] consumes.

The stalk at a point of the closed subscheme cut out by an ideal sheaf `ℐ` is the quotient of
the local ring of the ambient scheme by the stalk of `ℐ`, so the stalk of `𝒪_X/ℐ^t` is
`𝒪_{X,x}/(ℐ_x)^t`; at a closed point and for the vanishing ideal sheaf of that point the stalk
of the ideal sheaf is the maximal ideal, giving `𝒪_{X,x}/𝔪_x^t`. Along a morphism `g : W ⟶ X`
the stalk of a pullback is the base change of the stalk, and base change carries `R/𝔪^t` to
`S/(𝔪 S)^t`, so the stalk at `z` of `g^*(𝒪_X/𝔪_{g z}^t)` is `𝒪_{W,z}/(𝔪_{g z} · 𝒪_{W,z})^t`.
That ideal is proper, the map on local rings being local.

## Main definitions

* `AlgebraicGeometry.IdealSheafData.subschemePoint`: the point of the closed subscheme cut out
  by an ideal sheaf over a point of the support.
* `AlgebraicGeometry.IdealSheafData.subschemeStalkQuotEquiv` and
  `subschemeStalkQuotLinearEquiv`: `𝒪_{X,x}/ℐ_x ≅ 𝒪_{Z,z}` for `Z` that subscheme.
* `AlgebraicGeometry.IdealSheafData.stalkPushforwardSubschemeQuotEquiv`: the stalk of
  `ι_* 𝒪_Z` is `𝒪_{X,x}/ℐ_x`.

## Main results

* `AlgebraicGeometry.IdealSheafData.ker_stalkMap_subschemeι`: the kernel of the map on local
  rings induced by `ℐ.subschemeι` is `ℐ_x`.
* `AlgebraicGeometry.idealPowQuotientStalkEquivOfMemSupport`: the stalk of `𝒪_X/ℐ^t` at a point
  of the support of `ℐ` is `𝒪_{X,x}/(ℐ_x)^t`.
* `AlgebraicGeometry.pointTestModuleStalkEquiv`: the stalk of `𝒪_X/𝔪_x^t` at a closed point `x`
  is `𝒪_{X,x}/𝔪_x^t`.
* `AlgebraicGeometry.finite_modulesStalk_of_isFiniteType` and its corollaries for coherent
  modules and for the cohomology sheaves of a pseudo-coherent or perfect object: finiteness of
  the stalk in the `DCAG.ModuleSkyscraper.modulesStalkFunctor` spelling.

## Implementation notes

No comparison between the `CommRingCat`-valued and the `RingCat`-valued stalk of the structure
sheaf is used. Mathlib's `PresheafOfModules` carries a `Module (R.stalk x)` instance on the
stalk of a presheaf of modules over `R ⋙ forget₂ CommRingCat RingCat`, with `R.stalk` the
`CommRingCat` colimit, and `DCAG.ModuleSkyscraper.modulesStalkFunctor` is valued in modules
over that ring; the whole chain stays on that side. The comparison itself is
`DCAG.PullbackTensorIso.stalkRingIso`, and it is not needed here.

The index convention of `NoetherianAdicCompletion.idealPowerQuotientSystem I` is that its value
at `Opposite.op t` is `A/I^(t+1)`, so `pullbackPointTestModuleSystem` is built from
`pointTestModule _ (t + 1)`; no reindexing isomorphism appears.

`AlgebraicGeometry.IdealSheafData.subschemePoint` is the subtype element `⟨x, hx⟩`: the carrier
of `ℐ.subscheme` is the support of `ℐ` and `Scheme.IdealSheafData.subschemeι_apply` is `rfl`, so
`ℐ.subschemeι (subschemePoint ℐ x hx) = x` holds by `rfl`. That is what lets a statement about
the stalk at `ℐ.subschemeι z` be read as a statement about the stalk at `x` with no transport.

`pullbackPointTestModuleStalkEquiv` installs `Algebra 𝒪_{X,g z} 𝒪_{W,z}` from the map on local
rings by `RingHom.toAlgebra`. `ModuleCat.extendScalars` instead builds its tensor product with
the `Module` instance coming from `ModuleCat.restrictScalars`; the two agree definitionally but
not syntactically, so the three factors of the composite are introduced with their types
ascribed, which is where the definitional check happens.

## References

* [Stacks Project, Tag 0FZ9](https://stacks.math.columbia.edu/tag/0FZ9)
* [Stacks Project, Tag 0EGV](https://stacks.math.columbia.edu/tag/0EGV)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- For the closed subscheme cut out by an ideal sheaf, the kernel of the induced map of local
rings is the stalk of the ideal sheaf. -/
theorem IdealSheafData.ker_stalkMap_subschemeι (J : X.IdealSheafData) (z : J.subscheme) :
    RingHom.ker (J.subschemeι.stalkMap z).hom = IdealSheafData.stalk J (J.subschemeι z) :=
  (IdealSheafData.stalk_ker_of_isClosedImmersion J.subschemeι z).symm.trans
    (congrArg (fun K : X.IdealSheafData => IdealSheafData.stalk K (J.subschemeι z))
      (Scheme.IdealSheafData.ker_subschemeι J))

/-- The point of the closed subscheme cut out by an ideal sheaf lying over a point of the
support of that ideal sheaf. -/
def IdealSheafData.subschemePoint (J : X.IdealSheafData) (x : X) (hx : x ∈ J.support) :
    J.subscheme := ⟨x, hx⟩

/-- The closed immersion of the subscheme cut out by an ideal sheaf sends
`IdealSheafData.subschemePoint J x hx` to `x`. -/
@[simp]
theorem IdealSheafData.subschemeι_subschemePoint (J : X.IdealSheafData) (x : X)
    (hx : x ∈ J.support) :
    J.subschemeι (IdealSheafData.subschemePoint J x hx) = x := rfl

/-- The local ring of the closed subscheme cut out by an ideal sheaf is the quotient of the
local ring of the ambient scheme by the stalk of the ideal sheaf. -/
def IdealSheafData.subschemeStalkQuotEquiv (J : X.IdealSheafData) (z : J.subscheme) :
    (X.presheaf.stalk (J.subschemeι z) ⧸ IdealSheafData.stalk J (J.subschemeι z)) ≃+*
      J.subscheme.presheaf.stalk z :=
  (Ideal.quotEquivOfEq (IdealSheafData.ker_stalkMap_subschemeι J z).symm).trans
    (RingHom.quotientKerEquivOfSurjective (J.subschemeι.stalkMap_surjective z))

/-- `IdealSheafData.subschemeStalkQuotEquiv` sends the class of `a` to the image of `a` under the
map of stalks induced by the closed immersion. -/
@[simp]
theorem IdealSheafData.subschemeStalkQuotEquiv_mk (J : X.IdealSheafData) (z : J.subscheme)
    (a : X.presheaf.stalk (J.subschemeι z)) :
    IdealSheafData.subschemeStalkQuotEquiv J z
        (Ideal.Quotient.mk (IdealSheafData.stalk J (J.subschemeι z)) a) =
      J.subschemeι.stalkMap z a := by
  simp [IdealSheafData.subschemeStalkQuotEquiv]

/-- `IdealSheafData.subschemeStalkQuotEquiv` as an isomorphism of `𝒪_{X,x}`-modules, where the
local ring of the subscheme is a module over the local ring of the ambient scheme through the map
on stalks. -/
def IdealSheafData.subschemeStalkQuotLinearEquiv (J : X.IdealSheafData) (z : J.subscheme) :
    letI : Module (X.presheaf.stalk (J.subschemeι z)) (J.subscheme.presheaf.stalk z) :=
      Module.compHom (J.subscheme.presheaf.stalk z) (J.subschemeι.stalkMap z).hom
    (X.presheaf.stalk (J.subschemeι z) ⧸ IdealSheafData.stalk J (J.subschemeι z))
      ≃ₗ[X.presheaf.stalk (J.subschemeι z)] J.subscheme.presheaf.stalk z :=
  letI : Module (X.presheaf.stalk (J.subschemeι z)) (J.subscheme.presheaf.stalk z) :=
    Module.compHom (J.subscheme.presheaf.stalk z) (J.subschemeι.stalkMap z).hom
  { toFun := IdealSheafData.subschemeStalkQuotEquiv J z
    map_add' := fun a b => map_add (IdealSheafData.subschemeStalkQuotEquiv J z) a b
    map_smul' := fun r q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      change IdealSheafData.subschemeStalkQuotEquiv J z
        (Ideal.Quotient.mk (IdealSheafData.stalk J (J.subschemeι z)) (r * a)) = _
      rw [IdealSheafData.subschemeStalkQuotEquiv_mk,
        IdealSheafData.subschemeStalkQuotEquiv_mk]
      exact map_mul (J.subschemeι.stalkMap z).hom r a
    invFun := (IdealSheafData.subschemeStalkQuotEquiv J z).symm
    left_inv := (IdealSheafData.subschemeStalkQuotEquiv J z).left_inv
    right_inv := (IdealSheafData.subschemeStalkQuotEquiv J z).right_inv }

/-- **The stalk of `i_* 𝒪_Z` for `Z` the closed subscheme cut out by an ideal sheaf `J`**: at a
point of `Z` it is `𝒪_{X,x}/J_x`, as a module over `𝒪_{X,x}`. -/
def IdealSheafData.stalkPushforwardSubschemeQuotEquiv (J : X.IdealSheafData)
    (z : J.subscheme) :
    ((Scheme.Modules.pushforward J.subschemeι).obj
        (DCAG.Ample.unitModule J.subscheme)).presheaf.stalk (J.subschemeι z)
      ≃ₗ[X.presheaf.stalk (J.subschemeι z)]
      (X.presheaf.stalk (J.subschemeι z) ⧸ IdealSheafData.stalk J (J.subschemeι z)) :=
  letI : Module (X.presheaf.stalk (J.subschemeι z)) (J.subscheme.presheaf.stalk z) :=
    Module.compHom (J.subscheme.presheaf.stalk z) (J.subschemeι.stalkMap z).hom
  (DCAG.Chow.stalkPushforwardStructureSheafLinearEquiv J.subschemeι z
      (IsClosedImmersion.isClosedEmbedding J.subschemeι).isInducing).trans
    (IdealSheafData.subschemeStalkQuotLinearEquiv J z).symm

/-! ### The stalk of `𝒪_X/ℐ^t` -/

/-- **The stalk of `𝒪_X/ℐ^t`** at a point of the closed subscheme cut out by `ℐ^t`: it is the
quotient of the local ring by the `t`-th power of the stalk of `ℐ`. -/
def idealPowQuotientStalkEquiv (I : X.IdealSheafData) (t : ℕ) (z : (I ^ t).subscheme) :
    (idealPowQuotient I t).presheaf.stalk ((I ^ t).subschemeι z)
      ≃ₗ[X.presheaf.stalk ((I ^ t).subschemeι z)]
      (X.presheaf.stalk ((I ^ t).subschemeι z) ⧸
        IdealSheafData.stalk I ((I ^ t).subschemeι z) ^ t) :=
  (IdealSheafData.stalkPushforwardSubschemeQuotEquiv (I ^ t) z).trans
    (Submodule.quotEquivOfEq _ _ (IdealSheafData.stalk_pow I t ((I ^ t).subschemeι z)))

/-- The point of the closed subscheme cut out by `ℐ^t`, `t ≥ 1`, over a point of the support of
`ℐ`: powers of an ideal sheaf have the same support as the ideal sheaf. -/
def idealPowSubschemePoint (I : X.IdealSheafData) {t : ℕ} (ht : t ≠ 0) (x : X)
    (hx : x ∈ I.support) : (I ^ t).subscheme :=
  IdealSheafData.subschemePoint (I ^ t) x
    (by rwa [Scheme.IdealSheafData.support_pow I t ht])

/-- The closed immersion of the subscheme cut out by `ℐ^t` sends `idealPowSubschemePoint I ht x hx`
to `x`. -/
@[simp]
theorem subschemeι_idealPowSubschemePoint (I : X.IdealSheafData) {t : ℕ} (ht : t ≠ 0) (x : X)
    (hx : x ∈ I.support) :
    (I ^ t).subschemeι (idealPowSubschemePoint I ht x hx) = x := rfl

/-- **The stalk of `𝒪_X/ℐ^t` at a point of the support of `ℐ`** is `𝒪_{X,x}/(ℐ_x)^t`, for
`t ≥ 1`. -/
def idealPowQuotientStalkEquivOfMemSupport (I : X.IdealSheafData) {t : ℕ} (ht : t ≠ 0) (x : X)
    (hx : x ∈ I.support) :
    (idealPowQuotient I t).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x ⧸ IdealSheafData.stalk I x ^ t) :=
  idealPowQuotientStalkEquiv I t (idealPowSubschemePoint I ht x hx)

/-! ### The stalk of the test module at a closed point -/

/-- The stalk at a closed point `x` of the vanishing ideal sheaf of `closure {x}` is the maximal
ideal of `𝒪_{X,x}`. -/
theorem IdealSheafData.stalk_vanishingIdeal_closure_singleton (x : X)
    (hx : IsClosed ({x} : Set X)) :
    IdealSheafData.stalk
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))) x =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have h : Closeds.closure ({x} : Set X) = ⟨{x}, hx⟩ := SetLike.coe_injective hx.closure_eq
  rw [h]
  exact IdealSheafData.stalk_vanishingIdeal_singleton x hx

/-- A point lies in the support of the vanishing ideal sheaf of the closure of that point. -/
theorem mem_support_vanishingIdeal_closure_singleton (x : X) :
    x ∈ (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))).support :=
  subset_closure rfl

/-- **The stalk of the test module `𝒪_X/𝔪_x^t` at `x` is `𝒪_{X,x}/𝔪_x^t`**, for a closed point
`x` and `t ≥ 1`: the stalk of the direct image of the structure sheaf of a closed subscheme is
the local ring of that subscheme, which is the quotient of `𝒪_{X,x}` by the stalk of the ideal
sheaf, and the stalk of the `t`-th power of the vanishing ideal sheaf of `{x}` is `𝔪_x^t`. -/
def pointTestModuleStalkEquiv (x : X) (hx : IsClosed ({x} : Set X)) {t : ℕ} (ht : t ≠ 0) :
    (pointTestModule x t).presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ t) :=
  (idealPowQuotientStalkEquivOfMemSupport
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))) ht x
      (mem_support_vanishingIdeal_closure_singleton x)).trans
    (Submodule.quotEquivOfEq _ _
      (congrArg (· ^ t) (IdealSheafData.stalk_vanishingIdeal_closure_singleton x hx)))

/-! ### Finiteness of the stalk, in the `modulesStalkFunctor` spelling -/

/-- **The stalk of a module of finite type is a finite module over the local ring.** Stated for
the stalk functor `DCAG.ModuleSkyscraper.modulesStalkFunctor`, which is the spelling a
statement about `D(𝒪_{X,x})` is phrased in. -/
theorem finite_modulesStalk_of_isFiniteType (F : X.Modules) [F.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj F) :=
  SheafOfModules.finite_stalk X.sheaf F x

/-- The stalk of a coherent module on a locally Noetherian scheme is finite over the local
ring, in the `modulesStalkFunctor` spelling. -/
theorem finite_modulesStalk_of_isCoherent (F : X.Modules) (hF : F.IsCoherent) (x : X) :
    Module.Finite (X.presheaf.stalk x)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj F) :=
  have : F.IsFiniteType := hF.isFiniteType
  finite_modulesStalk_of_isFiniteType F x

end AlgebraicGeometry

end
