/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/FormallySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules; proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.MoreOnMorphisms.FormallySmooth.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Differentials.Triangle
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The differentials of a formally smooth morphism split off

For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S` the canonical maps form an exact sequence

```
f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y} ⟶ 0
```

of `𝒪_X`-modules. When `f` is formally smooth the first map is in addition a monomorphism, so
the sequence is short exact.

## Main results

* `AlgebraicGeometry.Scheme.Hom.formallySmooth_stalkMap_of_formallySmooth`: the stalk maps of a
  formally smooth morphism of schemes are formally smooth ring maps.
* `AlgebraicGeometry.Scheme.Hom.isScalarTower_stalkMap`: the local rings of `X`, `Y` and `S` at
  a point form a tower along the stalk maps of `f` and `g`.
* `AlgebraicGeometry.Scheme.Hom.exists_relativeDifferentialsPullbackStalkEquiv`: the stalk of
  `f^* Ω_{Y/S}` is the base change `𝒪_{X,x} ⊗_{𝒪_{Y,f x}} Ω[𝒪_{Y,f x}⁄𝒪_{S,g(f x)}]`, by an
  identification carrying the germ of `1 ⊗ d s` to `1 ⊗ D (germ s)` and the stalk of the
  canonical map `f^* Ω_{Y/S} ⟶ Ω_{X/S}` to `KaehlerDifferential.mapBaseChange`. No formal
  smoothness is used; this is the stalk computation on its own.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_mono_of_formallySmooth`: the canonical
  map `f^* Ω_{Y/S} ⟶ Ω_{X/S}` of a formally smooth `f` is a monomorphism.
* `AlgebraicGeometry.Scheme.Hom.toRelativeDifferentials_shortExact`: the sequence above is short
  exact. Since a smooth morphism is formally smooth, this covers the smooth case as well.

## Implementation notes

Monomorphy is checked on stalks, and the stalk computation it rests on is
`exists_relativeDifferentialsPullbackStalkEquiv`. At a point `x` of `X` the stalk of the canonical
map is the base-change map
`𝒪_{X,x} ⊗_{𝒪_{Y,f x}} Ω[𝒪_{Y,f x}⁄𝒪_{S,g(f x)}] ⟶ Ω[𝒪_{X,x}⁄𝒪_{S,g(f x)}]` of the tower of
local rings: the stalks of `Ω_{Y/S}` and of `Ω_{X/S}` are computed by
`DCAG.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquiv`, the stalk of the
pullback by `RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`, and the stalk of
the canonical map is identified with `KaehlerDifferential.mapBaseChange` by comparing the two on
the universal differentials of germs. The stalk map of a formally smooth morphism of schemes is a
formally smooth ring map, so `KaehlerDifferential.mapBaseChange_injective` applies.

The comparison is propagated from those generators by the equality of two `𝒪_{X,x}`-linear maps out
of `𝒪_{X,x} ⊗ Ω[𝒪_{Y,f x}⁄𝒪_{S,g(f x)}]` which agree on the elements `1 ⊗ D a`.

The stalk of the pullback is named through a presheaf of modules whose ring presheaf is
*written out* as `𝒪_X ⋙ forget₂ CommRingCat RingCat`. The module structure on a stalk is found
by instance search only when the ring presheaf is visible in that shape, and the structure sheaf
of a scheme presents it through `AlgebraicGeometry.Scheme.ringCatSheaf`, which search does not
unfold.

## References

* [Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
* [Stacks Project, Tag 06B6](https://stacks.math.columbia.edu/tag/06B6)
* [Stacks Project, Tag 0H79](https://stacks.math.columbia.edu/tag/0H79)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.RelativeDifferentialStalk DCAG.RelativeDifferentialStalkMap
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}}

/-- **The stalk maps of a formally smooth morphism of schemes are formally smooth.** -/
theorem formallySmooth_stalkMap_of_formallySmooth {f : X ⟶ Y} (hf : FormallySmooth f) (x : X) :
    (f.stalkMap x).hom.FormallySmooth := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.base.hom.continuous)
  have hVU' : V ≤ f ⁻¹ᵁ U := hVU
  let : IsAffine (V : Scheme.{u}) := hV
  let : IsAffine (U : Scheme.{u}) := hU
  have happ : (f.appLE U V hVU').hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f U V hVU')).mp
      ((formallySmooth_iff_appTop_formallySmooth (f.resLE U V hVU')).mp (hf.resLE V U hVU'))
  let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU').hom.toAlgebra
  let : Algebra.FormallySmooth Γ(Y, U) Γ(X, V) := happ
  exact (formallySmooth_stalkMap_iff U hU V hV hVU' hxV).mpr
    (inferInstance : Algebra.FormallySmooth Γ(Y, U)
      (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal))

/-- A morphism of sheaves of modules on a scheme which is a monomorphism on every stalk is a
monomorphism. -/
private theorem mono_of_stalk_mono {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ x : X, Mono ((TopCat.Presheaf.stalkFunctor (C := AddCommGrpCat.{u}) x).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom)) : Mono φ :=
  (SheafOfModules.toSheaf X.ringCatSheaf).mono_of_mono_map
    ((TopCat.Presheaf.mono_iff_stalk_mono _).2 h)

/-- **The local rings of `X`, `Y` and `S` at a point form a tower** along the stalk maps of
`f : X ⟶ Y` and `g : Y ⟶ S`: the stalk map of the composite is the composite of the stalk
maps. -/
theorem isScalarTower_stalkMap (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (Y.sheaf.presheaf.stalk (f.base x))) := algebraStalkMap g (f.base x)
    letI : Algebra (ToType (Y.sheaf.presheaf.stalk (f.base x)))
      (ToType (X.sheaf.presheaf.stalk x)) := (f.stalkMap x).hom.toAlgebra
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (X.sheaf.presheaf.stalk x)) := algebraStalkMap (f ≫ g) x
    IsScalarTower (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (Y.sheaf.presheaf.stalk (f.base x))) (ToType (X.sheaf.presheaf.stalk x)) := by
  let : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
    (ToType (Y.sheaf.presheaf.stalk (f.base x))) := algebraStalkMap g (f.base x)
  let : Algebra (ToType (Y.sheaf.presheaf.stalk (f.base x)))
    (ToType (X.sheaf.presheaf.stalk x)) := (f.stalkMap x).hom.toAlgebra
  let : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
    (ToType (X.sheaf.presheaf.stalk x)) := algebraStalkMap (f ≫ g) x
  exact IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f g x)) r

/-- Two `B`-linear maps out of `B ⊗_A Ω[A⁄R]` are equal if they agree on the elements `1 ⊗ D a`. -/
private theorem linearMap_eq_of_tmul_D {R A B N : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [AddCommGroup N] [Module B N] {φ ψ : B ⊗[A] Ω[A⁄R] →ₗ[B] N}
    (h : ∀ a, φ (1 ⊗ₜ KaehlerDifferential.D R A a) = ψ (1 ⊗ₜ KaehlerDifferential.D R A a)) :
    φ = ψ := by
  let : Module A N := Module.compHom N (algebraMap A B)
  have : IsScalarTower A B N := ⟨fun a b n ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := ⟨fun a b n ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have key : (φ.restrictScalars A).comp (TensorProduct.mk A B Ω[A⁄R] 1) =
      (ψ.restrictScalars A).comp (TensorProduct.mk A B Ω[A⁄R] 1) :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext h)
  refine LinearMap.ext fun w ↦ ?_
  induction w using TensorProduct.inductionOn with
  | tmul b ω =>
    rw [← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact congrArg (b • ·) (LinearMap.congr_fun key ω)
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- The stalk of the canonical map `f^*Ω_{Y/S} ⟶ Ω_{X/S}` carries the germ of the section `1 ⊗ d s`
to `D (germ (f^♯ s))`. -/
private theorem relativeDifferentialsStalkKaehlerEquiv_stalk_germ_unit (f : X ⟶ Y) (g : Y ⟶ S)
    (x : X) [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))] (U : Y.Opens)
    (hx : f.base x ∈ U) (s : Γ(Y, U)) :
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (X.sheaf.presheaf.stalk x)) := algebraStalkMap (f ≫ g) x
    let P : _root_.PresheafOfModules (X.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      ((Scheme.Modules.pullback f).obj (relativeDifferentials g)).val
    relativeDifferentialsStalkKaehlerEquiv (f ≫ g) x
        (DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom X.sheaf.presheaf x
          (relativeDifferentialsMap f g (f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm).val
          (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf (f ⁻¹ᵁ U) x hx
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
              (relativeDifferentials g)).val.app (op U) ((universalRelativeDerivation g).d s)))) =
      KaehlerDifferential.D (ToType (S.presheaf.stalk (g.base (f.base x))))
        (ToType (X.sheaf.presheaf.stalk x))
        (X.sheaf.presheaf.germ (f ⁻¹ᵁ U) x hx ((f.app U).hom s)) := by
  intro P
  have h := relativeDifferentialsMap_app_d (f := f) (p := g) (p' := f ≫ g) (𝟙 S)
    (Category.comp_id (f ≫ g)).symm U s
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans (congrArg _ ((TopCat.Presheaf.stalkFunctor_map_germ_apply (f ⁻¹ᵁ U) x hx
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (relativeDifferentialsMap f g (f ≫ g)
      (𝟙 S) (Category.comp_id (f ≫ g)).symm).val) _).trans (congrArg (TopCat.Presheaf.germ
        (C := AddCommGrpCat.{u}) (relativeDifferentials (f ≫ g)).val.presheaf
          (f ⁻¹ᵁ U) x hx) h))) ?_
  exact relativeDifferentialsStalkKaehlerEquiv_germ_d (f ≫ g) x
    (OrderDual.toDual ⟨f ⁻¹ᵁ U, hx⟩) ((f.app U).hom s)

/-- The stalk at `x` of `f^*Ω_{Y/S}` is `𝒪_{X,x} ⊗ Ω[𝒪_{Y,f x}⁄𝒪_{S,g(f x)}]`, linearly over
`𝒪_{X,x}`, and the germ of the section `1 ⊗ d s` goes to `1 ⊗ D (germ s)`. -/
private theorem exists_stalkPullbackEquiv_germ_unit (f : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (Y.sheaf.presheaf.stalk (f.base x))) := algebraStalkMap g (f.base x)
    letI : Algebra (ToType (Y.sheaf.presheaf.stalk (f.base x)))
      (ToType (X.sheaf.presheaf.stalk x)) := (f.stalkMap x).hom.toAlgebra
    let P : _root_.PresheafOfModules (X.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      ((Scheme.Modules.pullback f).obj (relativeDifferentials g)).val
    ∃ e : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x)
        ≃ₗ[ToType (X.sheaf.presheaf.stalk x)]
        (ToType (X.sheaf.presheaf.stalk x)) ⊗[ToType (Y.sheaf.presheaf.stalk (f.base x))]
          Ω[ToType (Y.sheaf.presheaf.stalk (f.base x))⁄
            ToType (S.presheaf.stalk (g.base (f.base x)))],
      ∀ (U : Y.Opens) (hx : f.base x ∈ U) (s : Γ(Y, U)),
        e (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf (f ⁻¹ᵁ U) x hx
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
              (relativeDifferentials g)).val.app (op U) ((universalRelativeDerivation g).d s))) =
          (1 : ToType (X.sheaf.presheaf.stalk x)) ⊗ₜ
            KaehlerDifferential.D (ToType (S.presheaf.stalk (g.base (f.base x))))
              (ToType (Y.sheaf.presheaf.stalk (f.base x)))
              (Y.sheaf.presheaf.germ U (f.base x) hx s) := by
  classical
  intro P
  let R : Type u := ToType (S.presheaf.stalk (g.base (f.base x)))
  let A : Type u := ToType (Y.sheaf.presheaf.stalk (f.base x))
  let B : Type u := ToType (X.sheaf.presheaf.stalk x)
  let : Algebra R A := algebraStalkMap g (f.base x)
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let M : Type u := ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
    (relativeDifferentials g).val.presheaf (f.base x))
  let eA : M ≃ₗ[A] Ω[A⁄R] := relativeDifferentialsStalkKaehlerEquiv g (f.base x)
  obtain ⟨ePull, hPull⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom (relativeDifferentials g) x
  let ePull' : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x) ≃ₗ[B]
    B ⊗[A] M := ePull
  let e₂ := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) eA
  refine ⟨ePull'.trans e₂, fun U hx s ↦ ?_⟩
  refine (congrArg e₂ (hPull U hx ((universalRelativeDerivation g).d s))).trans ?_
  exact congrArg (1 ⊗ₜ[A] ·)
    (relativeDifferentialsStalkKaehlerEquiv_germ_d g (f.base x) (OrderDual.toDual ⟨U, hx⟩) s)

/-- **The stalk at `x` of `f^*Ω_{Y/S}` is the base change
`𝒪_{X,x} ⊗_{𝒪_{Y,f x}} Ω[𝒪_{Y,f x}⁄𝒪_{S,g(f x)}]` of the tower of local rings**, by an
identification carrying the germ of the section `1 ⊗ d s` to the pure tensor `1 ⊗ D(germ s)`
and carrying the stalk of the canonical map `f^*Ω_{Y/S} ⟶ Ω_{X/S}` to
`KaehlerDifferential.mapBaseChange`.

The identification is not canonical on the nose, so it is produced together with the two
formulas that pin it down, as in
`RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv`. It is stated additively,
the three objects being modules over three different rings. -/
@[ega "IV 17.11.1" "partial"]
theorem exists_relativeDifferentialsPullbackStalkEquiv (f : X ⟶ Y) (g : Y ⟶ S) (x : X)
    [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))] :
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (Y.sheaf.presheaf.stalk (f.base x))) := algebraStalkMap g (f.base x)
    letI : Algebra (ToType (Y.sheaf.presheaf.stalk (f.base x)))
      (ToType (X.sheaf.presheaf.stalk x)) := (f.stalkMap x).hom.toAlgebra
    letI : Algebra (ToType (S.presheaf.stalk (g.base (f.base x))))
      (ToType (X.sheaf.presheaf.stalk x)) := algebraStalkMap (f ≫ g) x
    letI := isScalarTower_stalkMap f g x
    let P : _root_.PresheafOfModules (X.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      ((Scheme.Modules.pullback f).obj (relativeDifferentials g)).val
    ∃ e : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x) ≃+
        (ToType (X.sheaf.presheaf.stalk x)) ⊗[ToType (Y.sheaf.presheaf.stalk (f.base x))]
          Ω[ToType (Y.sheaf.presheaf.stalk (f.base x))⁄
            ToType (S.presheaf.stalk (g.base (f.base x)))],
      (∀ (U : Y.Opens) (hx : f.base x ∈ U) (s : Γ(Y, U)),
          e (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) P.presheaf (f ⁻¹ᵁ U) x hx
              (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
                  (relativeDifferentials g)).val.app (op U)
                ((universalRelativeDerivation g).d s))) =
            (1 : ToType (X.sheaf.presheaf.stalk x)) ⊗ₜ
              KaehlerDifferential.D (ToType (S.presheaf.stalk (g.base (f.base x))))
                (ToType (Y.sheaf.presheaf.stalk (f.base x)))
                (Y.sheaf.presheaf.germ U (f.base x) hx s)) ∧
        ∀ m, KaehlerDifferential.mapBaseChange
              (ToType (S.presheaf.stalk (g.base (f.base x))))
              (ToType (Y.sheaf.presheaf.stalk (f.base x)))
              (ToType (X.sheaf.presheaf.stalk x)) (e m) =
            relativeDifferentialsStalkKaehlerEquiv (f ≫ g) x
              (DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom X.sheaf.presheaf x
                (relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
                  (Category.comp_id (f ≫ g)).symm).val m) := by
  let R : Type u := ToType (S.presheaf.stalk (g.base (f.base x)))
  let A : Type u := ToType (Y.sheaf.presheaf.stalk (f.base x))
  let B : Type u := ToType (X.sheaf.presheaf.stalk x)
  let : Algebra R A := algebraStalkMap g (f.base x)
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Algebra R B := algebraStalkMap (f ≫ g) x
  let : IsScalarTower R A B := isScalarTower_stalkMap f g x
  let P' : _root_.PresheafOfModules (X.sheaf.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    ((Scheme.Modules.pullback f).obj (relativeDifferentials g)).val
  let P : Type u := ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P'.presheaf x)
  obtain ⟨(e : P ≃ₗ[B] B ⊗[A] Ω[A⁄R]), he⟩ := exists_stalkPullbackEquiv_germ_unit f g x
  let σ : P →ₗ[B] Ω[B⁄R] := (relativeDifferentialsStalkKaehlerEquiv (f ≫ g) x).toLinearMap.comp
    (DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom X.sheaf.presheaf x
      (relativeDifferentialsMap f g (f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm).val)
  have key : KaehlerDifferential.mapBaseChange R A B = σ.comp e.symm.toLinearMap := by
    refine linearMap_eq_of_tmul_D fun a ↦ ?_
    obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.sheaf.presheaf a
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    refine (congrArg (KaehlerDifferential.D R B) (DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (f.germ_stalkMap U x hx)) s)).trans ?_
    exact (relativeDifferentialsStalkKaehlerEquiv_stalk_germ_unit f g x U hx s).symm.trans
      (congrArg σ (e.eq_symm_apply.2 (he U hx s)))
  refine ⟨e.toAddEquiv, he, ?_⟩
  exact fun m ↦ (LinearMap.congr_fun key (e m)).trans (congrArg σ (e.symm_apply_apply m))

/-- **The canonical map `f^* Ω_{Y/S} ⟶ Ω_{X/S}` of a formally smooth morphism `f : X ⟶ Y` is a
monomorphism.** -/
@[ega "0 20.6.2" "partial"]
theorem relativeDifferentialsMap_mono_of_formallySmooth (f : X ⟶ Y) (g : Y ⟶ S)
    (hf : FormallySmooth f) :
    Mono (relativeDifferentialsMap f g (f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm) := by
  classical
  refine mono_of_stalk_mono _ fun x => ?_
  let R : Type u := ToType (S.presheaf.stalk (g.base (f.base x)))
  let A : Type u := ToType (Y.sheaf.presheaf.stalk (f.base x))
  let B : Type u := ToType (X.sheaf.presheaf.stalk x)
  let : Algebra R A := algebraStalkMap g (f.base x)
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Algebra R B := algebraStalkMap (f ≫ g) x
  let : IsScalarTower R A B := isScalarTower_stalkMap f g x
  let : Algebra.FormallySmooth A B := formallySmooth_stalkMap_of_formallySmooth hf x
  obtain ⟨e, -, hbridge⟩ := exists_relativeDifferentialsPullbackStalkEquiv f g x
  rw [AddCommGrpCat.mono_iff_injective]
  change Function.Injective (DCAG.Sheafify.ModuleStalkTensor.stalkLinearMapOfHom
    X.sheaf.presheaf x
    (relativeDifferentialsMap f g (f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm).val)
  intro z₁ z₂ hz
  refine e.injective (KaehlerDifferential.mapBaseChange_injective R A B ?_)
  rw [hbridge, hbridge, hz]

/-- For morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S` with `f` formally smooth, the canonical
sequence `0 ⟶ f^* Ω_{Y/S} ⟶ Ω_{X/S} ⟶ Ω_{X/Y} ⟶ 0` of `𝒪_X`-modules is short exact. A smooth
morphism is formally smooth ([Stacks, Tag 02H6]). -/
@[stacks 06B6, stacks 02K4, ega "IV 17.2.3"]
theorem toRelativeDifferentials_shortExact (f : X ⟶ Y) (g : Y ⟶ S) (hf : FormallySmooth f) :
    ∃ h : relativeDifferentialsMap f g (f ≫ g) (𝟙 S) (Category.comp_id (f ≫ g)).symm ≫
        f.toRelativeDifferentials g = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨h, hexact⟩ := toRelativeDifferentials_exact f g
  exact ⟨h, ShortComplex.ShortExact.mk' hexact
    (relativeDifferentialsMap_mono_of_formallySmooth f g hf)
    (toRelativeDifferentials_epi f g)⟩

end AlgebraicGeometry.Scheme.Hom

end
