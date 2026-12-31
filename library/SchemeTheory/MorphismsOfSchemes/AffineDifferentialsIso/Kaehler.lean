/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDifferentialsIso/Kaehler.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Kähler differentials and the cotangent sheaf over an affine open

Let `f : X ⟶ S` be a morphism of schemes and `U` and `V` affine opens of `X` and `S` with `f(U) ⊆
V`. The Kähler differentials `Ω` of `Γ(X, U)` over `Γ(S, V)` define a quasi-coherent module on `Spec
Γ(X, U)`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.kaehlerModule`: the module `Ω`.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.kaehlerSeed`: the universal derivation on the
  global sections of `Spec Γ(X, U)`.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.kaehlerRetraction`: the map from the sections over
  `U` of the direct image of the quasi-coherent module to `Ω`.

## Main results

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.kaehlerSeed_mul`,
  `DCAG.AlgebraicGeometry.AffineDifferentialsIso.kaehlerSeed_base`: `kaehlerSeed` is a derivation
  over `Γ(S, V)`.

## References

* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
* [Stacks Project, Tag 01UO](https://stacks.math.columbia.edu/tag/01UO)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.AffineDifferentialsIso

section Kaehler

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}

/-- On sections, the morphism `Spec Γ(X, U) ⟶ X` over `U` is the canonical isomorphism of `Γ(X, U)`
with the global sections of its spectrum. -/
theorem fromSpec_appLE_top :
    hU.fromSpec.appLE U ⊤ (le_of_eq hU.fromSpec_preimage_self.symm) =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp,
    show ((eqToHom hU.fromSpec_preimage_self).op ≫
        (homOfLE (le_of_eq hU.fromSpec_preimage_self.symm)).op) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id]

variable (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V)

/-- The Kähler differentials of `Γ(X, U)` over `Γ(S, V)`. -/
noncomputable abbrev kaehlerModule : ModuleCat.{u} Γ(X, U) :=
  CommRingCat.KaehlerDifferential (f.appLE V U hUV)

/-- The canonical map from the Kähler differentials to the global sections of their quasi-coherent
module on `Spec Γ(X, U)`. -/
noncomputable abbrev toTildeTop :
    kaehlerModule f hUV ⟶
      (modulesSpecToSheaf.obj (tilde (kaehlerModule f hUV))).presheaf.obj (op ⊤) :=
  tilde.toOpen (kaehlerModule f hUV) ⊤

/-- The universal derivation of `Γ(X, U)` over `Γ(S, V)`, as a map from the global sections of `Spec
Γ(X, U)` to those of the quasi-coherent module of the Kähler differentials. -/
noncomputable def kaehlerSeed :
    Γ(Spec Γ(X, U), ⊤) →+ Γ(tilde (kaehlerModule f hUV), ⊤) :=
  AddMonoidHom.mk'
    (fun y => (toTildeTop f hUV).hom
      (CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom y)))
    (fun y y' => by
      rw [map_add]
      exact (congrArg (fun z => (toTildeTop f hUV).hom z)
        (ModuleCat.Derivation.d_add (CommRingCat.KaehlerDifferential.D (f.appLE V U hUV))
          _ _)).trans (map_add (toTildeTop f hUV).hom _ _))

/-- On the global sections of a module on `Spec A`, the action of `A` is that of the global sections
of the structure sheaf. -/
theorem smul_Spec_top {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (y : Γ(Spec A, ⊤)) (x : Γ(M, ⊤)) :
    (Scheme.ΓSpecIso A).hom y • x = y • x := by
  rw [Scheme.Modules.smul_Spec_def, Iso.hom_inv_id_apply,
    show (Opens.leTop (⊤ : (Spec A).Opens)).op = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-- Pullback of a section over `U` to `Spec Γ(X, U)`, followed by the canonical isomorphism to `Γ(X,
U)`, is the identity. -/
theorem ΓSpecIso_hom_appLE_top (r : Γ(X, U)) :
    (Scheme.ΓSpecIso Γ(X, U)).hom (hU.fromSpec.appLE U ⊤
      (le_of_eq hU.fromSpec_preimage_self.symm) r) = r :=
  (congrArg (fun x => (CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(X, U)).hom) x)
      (congrArg (fun g => (CommRingCat.Hom.hom g) r) (fromSpec_appLE_top hU))).trans
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(X, U)) r)

/-- The Leibniz rule for `kaehlerSeed`. -/
theorem kaehlerSeed_mul (y y' : Γ(Spec Γ(X, U), ⊤)) :
    kaehlerSeed f hUV (y * y') =
      y • kaehlerSeed f hUV y' + y' • kaehlerSeed f hUV y := by
  have h1 : kaehlerSeed f hUV (y * y') =
      (toTildeTop f hUV).hom ((Scheme.ΓSpecIso Γ(X, U)).hom y •
          CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom y') +
        (Scheme.ΓSpecIso Γ(X, U)).hom y' •
          CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom y)) :=
    congrArg (fun z => (toTildeTop f hUV).hom z)
      ((congrArg (fun w => CommRingCat.KaehlerDifferential.d (f := f.appLE V U hUV) w)
          (map_mul (CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(X, U)).hom) y y')).trans
        (ModuleCat.Derivation.d_mul
          (CommRingCat.KaehlerDifferential.D (f.appLE V U hUV)) _ _))
  have h2 : (toTildeTop f hUV).hom ((Scheme.ΓSpecIso Γ(X, U)).hom y •
          CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom y') +
        (Scheme.ΓSpecIso Γ(X, U)).hom y' •
          CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom y)) =
      (Scheme.ΓSpecIso Γ(X, U)).hom y • kaehlerSeed f hUV y' +
        (Scheme.ΓSpecIso Γ(X, U)).hom y' • kaehlerSeed f hUV y :=
    (map_add (toTildeTop f hUV).hom _ _).trans
      (congrArg₂ (fun p q => p + q)
        ((toTildeTop f hUV).hom.map_smul _ _) ((toTildeTop f hUV).hom.map_smul _ _))
  refine h1.trans (h2.trans ?_)
  rw [smul_Spec_top, smul_Spec_top]

/-- The map `kaehlerSeed` vanishes on the image of `Γ(S, V)`. -/
theorem kaehlerSeed_base (r : Γ(S, V)) :
    kaehlerSeed f hUV (hU.fromSpec.appLE U ⊤
      (le_of_eq hU.fromSpec_preimage_self.symm) (f.appLE V U hUV r)) = 0 :=
  (congrArg (fun z => (toTildeTop f hUV).hom
      (CommRingCat.KaehlerDifferential.d (f := f.appLE V U hUV) z))
    (ΓSpecIso_hom_appLE_top hU (f.appLE V U hUV r))).trans
    ((congrArg (fun z => (toTildeTop f hUV).hom z)
      (ModuleCat.Derivation.d_map
        (CommRingCat.KaehlerDifferential.D (f.appLE V U hUV)) r)).trans (map_zero _))

/-- The inclusion of the whole spectrum in the preimage of `U` under `Spec Γ(X, U) ⟶ X`. -/
noncomputable abbrev topToPreimage : (⊤ : (Spec Γ(X, U)).Opens) ⟶ hU.fromSpec ⁻¹ᵁ U :=
  homOfLE (le_of_eq hU.fromSpec_preimage_self.symm)

/-- The map from the sections over `U` of the direct image of the quasi-coherent module of the
Kähler differentials to the Kähler differentials. -/
noncomputable def kaehlerRetraction :
    ModuleCat.of Γ(X, U)
        Γ((Scheme.Modules.pushforward hU.fromSpec).obj
          (tilde (kaehlerModule f hUV)), U) ⟶ kaehlerModule f hUV :=
  ModuleCat.ofHom
    { toFun := fun x => (inv (toTildeTop f hUV)).hom
        ((tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x),
      map_add' := fun x x' =>
        (congrArg (fun z => (inv (toTildeTop f hUV)).hom z)
            (map_add (ConcreteCategory.hom
              ((tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op)) x x')).trans
          (map_add (ModuleCat.Hom.hom (inv (toTildeTop f hUV))) _ _),
      map_smul' := fun r x => by
        have h1 := Scheme.Modules.map_smul (M := tilde (kaehlerModule f hUV))
          (topToPreimage hU) ((hU.fromSpec.app U).hom r) x
        have hr : (Spec Γ(X, U)).presheaf.map (topToPreimage hU).op
              ((hU.fromSpec.app U).hom r) =
            (Scheme.ΓSpecIso Γ(X, U)).inv r :=
          congrArg (fun g => (CommRingCat.Hom.hom g) r) (fromSpec_appLE_top hU)
        have h2 : (Scheme.ΓSpecIso Γ(X, U)).inv r •
              (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x =
            r • (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x :=
          (smul_Spec_top ((Scheme.ΓSpecIso Γ(X, U)).inv r)
              ((tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x)).symm.trans
            (congrArg
              (fun z => z • (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x)
              (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(X, U)) r))
        exact (congrArg (fun z => (inv (toTildeTop f hUV)).hom z)
            ((h1.trans (congrArg
              (fun z => z • (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x)
              hr)).trans h2)).trans
          ((inv (toTildeTop f hUV)).hom.map_smul r
            ((tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x)) }

/-- The value of `kaehlerRetraction` at a section. -/
theorem kaehlerRetraction_apply
    (x : Γ((Scheme.Modules.pushforward hU.fromSpec).obj (tilde (kaehlerModule f hUV)), U)) :
    (kaehlerRetraction f hU hUV).hom x =
      (inv (toTildeTop f hUV)).hom
        ((tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x) := rfl

end Kaehler

end DCAG.AlgebraicGeometry.AffineDifferentialsIso

end
