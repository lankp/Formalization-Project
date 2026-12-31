/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentSheafAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafScheme

/-!
# Differentials of rings and sections of the sheaf of differentials

Let `f : X ⟶ S` and `a : T ⟶ X` be morphisms of schemes, `V`, `W` and `U` opens of `S`, `X` and `T`
with `W ⊆ f⁻¹(V)` and `U ⊆ a⁻¹(W)`, and let `R`, `B` and `A` be the rings of sections over them. The
universal derivation gives an `A`-linear map `A ⊗[B] Ω[B⁄R] ⟶ Γ(a^* Ω_{X/S}, U)`.

## Main definitions

* `DCAG.Smooth.algebraAppLE`, `DCAG.Smooth.moduleAppLE`, `DCAG.Smooth.moduleAppLEBase`: the algebra
  and module structures given by a morphism on sections.
* `DCAG.Smooth.universalD`: the universal derivation `Γ(X, W) ⟶ Γ(Ω_{X/S}, W)`.
* `DCAG.Smooth.pullbackD`, `DCAG.Smooth.pullbackCotangentDerivation`: its pullback along `a`, as an
  additive map and as an `R`-derivation of `B`.
* `DCAG.Smooth.cotangentComparison`: the map `A ⊗[B] Ω[B⁄R] ⟶ Γ(a^* Ω_{X/S}, U)`.

## Main results

* `DCAG.Smooth.universalD_appLE`: the universal derivation is zero on sections that come from `S`.
* `DCAG.Smooth.cotangentComparison_one_tmul_D`: the image of `1 ⊗ d b` is the pullback of the
  universal differential of `b`.

## References

* [Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Tag 01UR](https://stacks.math.columbia.edu/tag/01UR)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct
open DCAG.Sheaves.RingedSpaceDifferentials

universe u

namespace DCAG.Smooth

/-! ### Algebra and module structures along `appLE` -/

/-- For `f : X ⟶ S` and `W ⊆ f⁻¹(V)`, the ring `Γ(X, W)` as an algebra over `Γ(S, V)`. -/
@[instance_reducible]
noncomputable def algebraAppLE {X S : Scheme.{u}} (f : X ⟶ S) {V : S.Opens} {W : X.Opens}
    (hWV : W ≤ f ⁻¹ᵁ V) : Algebra Γ(S, V) Γ(X, W) :=
  (f.appLE V W hWV).hom.toAlgebra

/-- For `a : T ⟶ X`, `U ⊆ a⁻¹(W)` and a module `M` on `T`, the sections `Γ(M, U)` as a module over
`Γ(X, W)`. -/
@[instance_reducible]
noncomputable def moduleAppLE {X T : Scheme.{u}} (a : T ⟶ X) (M : T.Modules) {W : X.Opens}
    {U : T.Opens} (hUW : U ≤ a ⁻¹ᵁ W) : Module Γ(X, W) Γ(M, U) :=
  Module.compHom _ (a.appLE W U hUW).hom

/-- The actions of `Γ(X, W)` and `Γ(T, U)` on `Γ(M, U)` are compatible. -/
theorem isScalarTowerAppLE {X T : Scheme.{u}} (a : T ⟶ X) (M : T.Modules) {W : X.Opens}
    {U : T.Opens} (hUW : U ≤ a ⁻¹ᵁ W) :
    letI := algebraAppLE a hUW
    letI := moduleAppLE a M hUW
    IsScalarTower Γ(X, W) Γ(T, U) Γ(M, U) :=
  let := algebraAppLE a hUW
  let := moduleAppLE a M hUW
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- For `f : X ⟶ S` and `a : T ⟶ X`, the sections `Γ(M, U)` as a module over `Γ(S, V)`. -/
@[instance_reducible]
noncomputable def moduleAppLEBase {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (M : T.Modules)
    {V : S.Opens} {W : X.Opens} {U : T.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) :
    Module Γ(S, V) Γ(M, U) :=
  Module.compHom _ (f.appLE V W hWV ≫ a.appLE W U hUW).hom

/-- The actions of `Γ(S, V)` and `Γ(X, W)` on `Γ(M, U)` are compatible. -/
theorem isScalarTowerAppLEBase {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (M : T.Modules)
    {V : S.Opens} {W : X.Opens} {U : T.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) :
    letI := algebraAppLE f hWV
    letI := moduleAppLE a M hUW
    letI := moduleAppLEBase f a M hWV hUW
    IsScalarTower Γ(S, V) Γ(X, W) Γ(M, U) :=
  let := algebraAppLE f hWV
  let := moduleAppLE a M hUW
  let := moduleAppLEBase f a M hWV hUW
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-! ### The universal differential on sections -/

section Universal

variable {X S : Scheme.{u}} (f : X ⟶ S) (W : X.Opens) {V : S.Opens}

/-- The universal derivation `d : Γ(X, W) ⟶ Γ(Ω_{X/S}, W)` on sections over an open `W`. -/
noncomputable def universalD : Γ(X, W) →+ Γ(cotangentSheaf f, W) :=
  (universalDerivation (ringedSpaceHom f)).d

/-- The Leibniz rule for the universal derivation. -/
theorem universalD_mul (b₁ b₂ : Γ(X, W)) :
    universalD f W (b₁ * b₂) = b₁ • universalD f W b₂ + b₂ • universalD f W b₁ :=
  (universalDerivation (ringedSpaceHom f)).d_mul b₁ b₂

/-- The universal derivation is zero on the unit section. -/
theorem universalD_one : universalD f W 1 = 0 :=
  PresheafOfModulesOfCommRing.Derivation.d_one _ (op W)

/-- The unit `𝒪_S ⟶ f_* f⁻¹ 𝒪_S` of the adjunction between inverse and direct image. It is an
abbreviation, so that the lemmas on units apply. -/
noncomputable abbrev inverseImageUnit : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u}
    (ringedSpaceHom f).hom.base).obj (inverseImageSheaf (ringedSpaceHom f)) :=
  (sheafAdjunction (ringedSpaceHom f)).unit.app S.sheaf

/-- For `W ⊆ f⁻¹(V)`, the section of `f⁻¹ 𝒪_S` over `W` given by a section of `𝒪_S` over `V`. -/
noncomputable def inverseImageSection (hWV : W ≤ f ⁻¹ᵁ V) (r : Γ(S, V)) :
    (inverseImageSheaf (ringedSpaceHom f)).obj.obj (op W) :=
  ((inverseImageSheaf (ringedSpaceHom f)).obj.map (homOfLE hWV).op).hom
    (((inverseImageUnit f).hom.app (op V)).hom r)

/-- The morphism `f⁻¹ 𝒪_S ⟶ 𝒪_X` sends the section given by `r` to the pullback of `r`. -/
theorem inverseImageStructureMap_inverseImageSection (hWV : W ≤ f ⁻¹ᵁ V) (r : Γ(S, V)) :
    ((inverseImageStructureMap (ringedSpaceHom f)).hom.app (op W)).hom
        (inverseImageSection f W hWV r) = (f.appLE V W hWV).hom r := by
  have key : inverseImageUnit f ≫ (TopCat.Sheaf.pushforward CommRingCat.{u}
      (ringedSpaceHom f).hom.base).map (inverseImageStructureMap (ringedSpaceHom f))
      = structureSheafMap (ringedSpaceHom f) :=
    (Adjunction.homEquiv_unit (sheafAdjunction (ringedSpaceHom f)) S.sheaf X.sheaf
      (inverseImageStructureMap (ringedSpaceHom f))).symm.trans
      (homEquiv_inverseImageStructureMap (ringedSpaceHom f))
  have hsq : (inverseImageUnit f).hom.app (op V) ≫
      (inverseImageStructureMap (ringedSpaceHom f)).hom.app (op (f ⁻¹ᵁ V)) = f.app V :=
    congrFun (congrArg NatTrans.app (Sheaf.hom_ext_iff.mp key)) (op V)
  have hnat := (inverseImageStructureMap (ringedSpaceHom f)).hom.naturality (homOfLE hWV).op
  have h1 : ((inverseImageStructureMap (ringedSpaceHom f)).hom.app (op W)).hom
        (inverseImageSection f W hWV r)
      = (X.presheaf.map (homOfLE hWV).op).hom
        (((inverseImageStructureMap (ringedSpaceHom f)).hom.app (op (f ⁻¹ᵁ V))).hom
          (((inverseImageUnit f).hom.app (op V)).hom r)) :=
    congr($(hnat).hom (((inverseImageUnit f).hom.app (op V)).hom r))
  rw [h1, show ((inverseImageStructureMap (ringedSpaceHom f)).hom.app (op (f ⁻¹ᵁ V))).hom
      (((inverseImageUnit f).hom.app (op V)).hom r) = (f.app V).hom r from congr($(hsq).hom r)]
  rfl

/-- The universal derivation is zero on sections that come from `S`. -/
theorem universalD_appLE (hWV : W ≤ f ⁻¹ᵁ V) (r : Γ(S, V)) :
    universalD f W ((f.appLE V W hWV).hom r) = 0 := by
  rw [show universalD f W ((f.appLE V W hWV).hom r)
      = (universalDerivation (ringedSpaceHom f)).d ((f.appLE V W hWV).hom r) from rfl,
    ← inverseImageStructureMap_inverseImageSection f W hWV r]
  exact PresheafOfModulesOfCommRing.Derivation'.d_app (universalDerivation (ringedSpaceHom f)) _

end Universal

/-! ### The pullback of the universal derivation -/

section Derivation

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (W : X.Opens) {V : S.Opens}
  {U U' : T.Opens}

/-- The unit `Ω_{X/S} ⟶ a_* a^* Ω_{X/S}`. It is an abbreviation, so that the lemmas on units apply.
-/
noncomputable abbrev pullbackCotangentUnit : cotangentSheaf f ⟶
    (Scheme.Modules.pushforward a).obj (pullbackCotangentSheaf f a) :=
  (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app (cotangentSheaf f)

/-- The map `Γ(Ω_{X/S}, W) ⟶ Γ(a^* Ω_{X/S}, a⁻¹(W))` given by the unit. -/
noncomputable def pullbackCotangentUnitApp :
    Γ(cotangentSheaf f, W) ⟶ Γ(pullbackCotangentSheaf f a, a ⁻¹ᵁ W) :=
  (pullbackCotangentUnit f a).app W

/-- The map `pullbackCotangentUnitApp` is semilinear over `Γ(X, W) ⟶ Γ(T, a⁻¹(W))`. -/
theorem pullbackCotangentUnitApp_smul (b : Γ(X, W)) (y : Γ(cotangentSheaf f, W)) :
    (pullbackCotangentUnitApp f a W).hom (b • y)
      = (a.app W).hom b • (pullbackCotangentUnitApp f a W).hom y :=
  Scheme.Modules.Hom.app_smul (pullbackCotangentUnit f a) b y

/-- The universal derivation followed by pullback along `a` and restriction to `U`. -/
noncomputable def pullbackD (hUW : U ≤ a ⁻¹ᵁ W) :
    Γ(X, W) →+ Γ(pullbackCotangentSheaf f a, U) :=
  (((pullbackCotangentSheaf f a).presheaf.map (homOfLE hUW).op).hom.comp
    (pullbackCotangentUnitApp f a W).hom).comp (universalD f W)

/-- The value of `pullbackD` at a section. -/
theorem pullbackD_apply (hUW : U ≤ a ⁻¹ᵁ W) (b : Γ(X, W)) :
    pullbackD f a W hUW b
      = ((pullbackCotangentSheaf f a).presheaf.map (homOfLE hUW).op).hom
          ((pullbackCotangentUnitApp f a W).hom (universalD f W b)) :=
  rfl

/-- The Leibniz rule for `pullbackD`, with the action of `Γ(T, U)`. -/
theorem pullbackD_mul' (hUW : U ≤ a ⁻¹ᵁ W) (b₁ b₂ : Γ(X, W)) :
    pullbackD f a W hUW (b₁ * b₂)
      = (a.appLE W U hUW).hom b₁ • pullbackD f a W hUW b₂
        + (a.appLE W U hUW).hom b₂ • pullbackD f a W hUW b₁ := by
  rw [pullbackD_apply, universalD_mul, map_add, pullbackCotangentUnitApp_smul,
    pullbackCotangentUnitApp_smul, map_add, Scheme.Modules.map_smul, Scheme.Modules.map_smul]
  rfl

/-- The Leibniz rule for `pullbackD`, with the action of `Γ(X, W)`. -/
theorem pullbackD_mul (hUW : U ≤ a ⁻¹ᵁ W) (b₁ b₂ : Γ(X, W)) :
    letI := moduleAppLE a (pullbackCotangentSheaf f a) hUW
    pullbackD f a W hUW (b₁ * b₂)
      = b₁ • pullbackD f a W hUW b₂ + b₂ • pullbackD f a W hUW b₁ :=
  pullbackD_mul' f a W hUW b₁ b₂

/-- The map `pullbackD` is zero on the unit section. -/
theorem pullbackD_one (hUW : U ≤ a ⁻¹ᵁ W) : pullbackD f a W hUW 1 = 0 := by
  rw [pullbackD_apply, universalD_one, map_zero, map_zero]

/-- The map `pullbackD` is zero on sections that come from `S`. -/
theorem pullbackD_appLE (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) (r : Γ(S, V)) :
    pullbackD f a W hUW ((f.appLE V W hWV).hom r) = 0 := by
  rw [pullbackD_apply, universalD_appLE f W hWV r, map_zero, map_zero]

/-- The map `pullbackD` is compatible with restriction. -/
theorem map_pullbackD (hUW : U ≤ a ⁻¹ᵁ W) (hU'W : U' ≤ a ⁻¹ᵁ W) (hU'U : U' ≤ U)
    (b : Γ(X, W)) :
    ((pullbackCotangentSheaf f a).presheaf.map (homOfLE hU'U).op).hom
        (pullbackD f a W hUW b) = pullbackD f a W hU'W b := by
  rw [pullbackD_apply, pullbackD_apply]
  exact (Functor.map_comp_apply (pullbackCotangentSheaf f a).presheaf _ _ _).symm

/-- The map `pullbackD` as a derivation of `Γ(X, W)` over `Γ(S, V)` with values in `Γ(a^* Ω_{X/S},
U)`. -/
noncomputable def pullbackCotangentDerivation (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) :
    letI := algebraAppLE f hWV
    letI := moduleAppLE a (pullbackCotangentSheaf f a) hUW
    letI := moduleAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
    Derivation Γ(S, V) Γ(X, W) Γ(pullbackCotangentSheaf f a, U) :=
  letI := algebraAppLE f hWV
  letI := moduleAppLE a (pullbackCotangentSheaf f a) hUW
  letI := moduleAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
  { toFun := pullbackD f a W hUW
    map_add' := map_add _
    map_smul' := fun r b ↦ by
      rw [Algebra.smul_def, pullbackD_mul f a W hUW, RingHom.algebraMap_toAlgebra,
        pullbackD_appLE f a W hWV hUW r, smul_zero, add_zero]
      rfl
    map_one_eq_zero' := pullbackD_one f a W hUW
    leibniz' := pullbackD_mul f a W hUW }

/-- The underlying map of `pullbackCotangentDerivation` is `pullbackD`. -/
@[simp]
theorem pullbackCotangentDerivation_apply (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W)
    (b : Γ(X, W)) :
    letI := algebraAppLE f hWV
    letI := moduleAppLE a (pullbackCotangentSheaf f a) hUW
    letI := moduleAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
    pullbackCotangentDerivation f a W hWV hUW b = pullbackD f a W hUW b :=
  rfl

end Derivation

/-! ### The comparison map -/

section Comparison

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (W : X.Opens) {V : S.Opens}
  {U U' : T.Opens}

/-- The `Γ(T, U)`-linear map `Γ(T, U) ⊗ Ω[Γ(X, W)⁄Γ(S, V)] ⟶ Γ(a^* Ω_{X/S}, U)` that sends `x ⊗ d b`
to `x` times the pullback of the universal differential of `b` (compare Stacks 01UM). -/
noncomputable def cotangentComparison (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) :
    letI := algebraAppLE f hWV
    letI := algebraAppLE a hUW
    Γ(T, U) ⊗[Γ(X, W)] Ω[Γ(X, W)⁄Γ(S, V)] →ₗ[Γ(T, U)] Γ(pullbackCotangentSheaf f a, U) :=
  letI := algebraAppLE f hWV
  letI := algebraAppLE a hUW
  letI := moduleAppLE a (pullbackCotangentSheaf f a) hUW
  letI := moduleAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
  letI := isScalarTowerAppLE a (pullbackCotangentSheaf f a) hUW
  letI := isScalarTowerAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
  LinearMap.liftBaseChange Γ(T, U)
    (pullbackCotangentDerivation f a W hWV hUW).liftKaehlerDifferential

/-- The image of `x ⊗ d b` under `cotangentComparison`. -/
theorem cotangentComparison_tmul_D (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) (x : Γ(T, U))
    (b : Γ(X, W)) :
    letI := algebraAppLE f hWV
    letI := algebraAppLE a hUW
    cotangentComparison f a W hWV hUW (x ⊗ₜ KaehlerDifferential.D Γ(S, V) Γ(X, W) b)
      = x • pullbackD f a W hUW b := by
  let := algebraAppLE f hWV
  let := algebraAppLE a hUW
  let := moduleAppLE a (pullbackCotangentSheaf f a) hUW
  let := moduleAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
  let := isScalarTowerAppLE a (pullbackCotangentSheaf f a) hUW
  let := isScalarTowerAppLEBase f a (pullbackCotangentSheaf f a) hWV hUW
  rw [cotangentComparison, LinearMap.liftBaseChange_tmul,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

/-- The image of `1 ⊗ d b` under `cotangentComparison` is the pullback of the universal differential
of `b`. -/
@[simp]
theorem cotangentComparison_one_tmul_D (hWV : W ≤ f ⁻¹ᵁ V) (hUW : U ≤ a ⁻¹ᵁ W) (b : Γ(X, W)) :
    letI := algebraAppLE f hWV
    letI := algebraAppLE a hUW
    cotangentComparison f a W hWV hUW (1 ⊗ₜ KaehlerDifferential.D Γ(S, V) Γ(X, W) b)
      = pullbackD f a W hUW b :=
  let := algebraAppLE f hWV
  let := algebraAppLE a hUW
  (cotangentComparison_tmul_D f a W hWV hUW 1 b).trans (one_smul _ _)

end Comparison

end DCAG.Smooth

end
