/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineDifferentialsIso/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FromSpecImageTop
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Kaehler

/-!
# Relative differentials over an affine open

Let `f : X ⟶ S` be a morphism of schemes and `U` and `V` affine opens of `X` and `S` with `f(U) ⊆
V`. The sections of `Ω_{X/S}` over `U` are the Kähler differentials of `Γ(X, U)` over `Γ(S, V)`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.specDifferentials`: the restriction of `Ω_{X/S}` to
  `Spec Γ(X, U)`.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.specDerivation`: its universal derivation.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.fromTilde`: the morphism to it from the
  quasi-coherent module of the Kähler differentials.

## Main results

* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections`: the canonical map from
  the Kähler differentials to the sections of `Ω_{X/S}` is an isomorphism.
* `DCAG.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso`: there is
  exactly one isomorphism compatible with the universal derivations.

## References

* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
* [Stacks Project, Tag 01UO](https://stacks.math.columbia.edu/tag/01UO)
* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.AffineDifferentialsIso

/-! ### Restriction between two spellings of one open -/

/-- Restriction of sections between two opens each contained in the other is injective. -/
theorem map_injective {Z : Scheme.{u}} (P : Z.Modules) {W W' : Z.Opens}
    (i : W' ⟶ W) (j : W ⟶ W') : Function.Injective (P.presheaf.map i.op) := by
  have h : ∀ z : Γ(P, W), P.presheaf.map j.op (P.presheaf.map i.op z) = z := by
    intro z
    rw [← CategoryTheory.comp_apply, ← P.presheaf.map_comp,
      show (i.op ≫ j.op) = 𝟙 _ from rfl, P.presheaf.map_id]
    rfl
  exact Function.LeftInverse.injective h

/-! ### The universal derivation read on the spectrum of the coordinate ring -/

section Spec

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)

/-- The restriction of `Ω_{X/S}` to `Spec Γ(X, U)`. -/
noncomputable abbrev specDifferentials : (Spec Γ(X, U)).Modules :=
  Scheme.Modules.restrict (Scheme.Hom.relativeDifferentials f) hU.fromSpec

/-- The universal derivation of `f` on the sections over an open of `Spec Γ(X, U)`. -/
noncomputable def specDerivation (W : (Spec Γ(X, U)).Opens) :
    Γ(Spec Γ(X, U), W) →+ Γ(specDifferentials f hU, W) :=
  AddMonoidHom.mk'
    (fun z => (Scheme.Hom.universalRelativeDerivation f).d
      ((hU.fromSpec.appIso W).inv.hom z))
    (fun z z' => (congrArg (fun y => (Scheme.Hom.universalRelativeDerivation f).d y)
      (map_add (hU.fromSpec.appIso W).inv.hom z z')).trans (map_add _ _ _))

/-- The Leibniz rule for `specDerivation`. -/
theorem specDerivation_mul (W : (Spec Γ(X, U)).Opens) (z z' : Γ(Spec Γ(X, U), W)) :
    specDerivation f hU W (z * z') =
      z • specDerivation f hU W z' + z' • specDerivation f hU W z :=
  (congrArg (fun y => (Scheme.Hom.universalRelativeDerivation f).d y)
      (map_mul (hU.fromSpec.appIso W).inv.hom z z')).trans
    ((Scheme.Hom.universalRelativeDerivation f).d_mul _ _)

/-- The derivation `specDerivation` commutes with restriction of sections. -/
theorem specDerivation_map {W W' : (Spec Γ(X, U)).Opens} (i : W' ⟶ W)
    (z : Γ(Spec Γ(X, U), W)) :
    specDerivation f hU W' ((Spec Γ(X, U)).presheaf.map i.op z) =
      (specDifferentials f hU).presheaf.map i.op (specDerivation f hU W z) := by
  have hnat : (hU.fromSpec.appIso W').inv.hom ((Spec Γ(X, U)).presheaf.map i.op z) =
      X.presheaf.map (hU.fromSpec.opensFunctor.map i).op
        ((hU.fromSpec.appIso W).inv.hom z) :=
    congrArg (fun g => (CommRingCat.Hom.hom g) z)
      (Scheme.Hom.appIso_inv_naturality hU.fromSpec i.op)
  exact (congrArg (fun y => (Scheme.Hom.universalRelativeDerivation f).d y) hnat).trans
    ((Scheme.Hom.universalRelativeDerivation f).d_map
      (hU.fromSpec.opensFunctor.map i).op _)

end Spec


/-! ### Morphisms out of the restriction are determined on the whole spectrum -/

section HomExt

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)
  {P : (Spec Γ(X, U)).Modules}

/-- The value at the universal differential of a section of the morphism from `Ω_{X/S}` that
corresponds to a morphism `g` from its restriction to `Spec Γ(X, U)`. -/
theorem homEquiv_d (g : specDifferentials f hU ⟶ P) (W : X.Opens) (a : Γ(X, W)) :
    ((((Scheme.Modules.restrictAdjunction hU.fromSpec).homEquiv
          (Scheme.Hom.relativeDifferentials f) P) g).val.app (op W)).hom
        ((Scheme.Hom.universalRelativeDerivation f).d a) =
      (g.val.app (op (hU.fromSpec ⁻¹ᵁ W))).hom
        (specDerivation f hU (hU.fromSpec ⁻¹ᵁ W) ((hU.fromSpec.app W).hom a)) := by
  rw [Adjunction.homEquiv_unit]
  refine congrArg (fun z => (g.val.app (op (hU.fromSpec ⁻¹ᵁ W))).hom z) ?_
  exact ((Scheme.Hom.universalRelativeDerivation f).d_map
      (homOfLE (hU.fromSpec.image_preimage_le W)).op a).symm.trans
    (congrArg (fun z => (Scheme.Hom.universalRelativeDerivation f).d z)
      (congrArg (fun gg => (CommRingCat.Hom.hom gg) a)
        (Scheme.Hom.app_appIso_inv hU.fromSpec W)).symm)

/-- A morphism from `specDifferentials` is determined by its composite with `specDerivation`. -/
theorem spec_hom_ext (g g' : specDifferentials f hU ⟶ P)
    (h : ∀ (W : (Spec Γ(X, U)).Opens) (z : Γ(Spec Γ(X, U), W)),
      (g.val.app (op W)).hom (specDerivation f hU W z) =
        (g'.val.app (op W)).hom (specDerivation f hU W z)) :
    g = g' := by
  refine ((Scheme.Modules.restrictAdjunction hU.fromSpec).homEquiv
    (Scheme.Hom.relativeDifferentials f) P).injective ?_
  refine (SheafOfModules.universalDerivation_isUniversal (inverseImageStructureMap f)
    ((Scheme.Modules.pushforward hU.fromSpec).obj P)
    ((Scheme.Hom.universalRelativeDerivation f).postcomp
      (((Scheme.Modules.restrictAdjunction hU.fromSpec).homEquiv
        (Scheme.Hom.relativeDifferentials f) P) g).val)).unique rfl ?_
  apply PresheafOfModulesOfCommRing.Derivation.ext
  ext W a
  exact ((homEquiv_d f hU g' W.unop a).trans (h _ _).symm).trans
    (homEquiv_d f hU g W.unop a).symm

/-- A morphism from `specDifferentials` is determined by its composite with `specDerivation` on the
global sections. -/
theorem spec_hom_ext_top (g g' : specDifferentials f hU ⟶ P)
    (h : ∀ z : Γ(Spec Γ(X, U), ⊤),
      (g.val.app (op ⊤)).hom (specDerivation f hU ⊤ z) =
        (g'.val.app (op ⊤)).hom (specDerivation f hU ⊤ z)) :
    g = g' := by
  refine spec_hom_ext f hU g g' ?_
  have hmul : ∀ (g : specDifferentials f hU ⟶ P) (W : (Spec Γ(X, U)).Opens)
      (z z' : Γ(Spec Γ(X, U), W)),
      (g.val.app (op W)).hom (specDerivation f hU W (z * z')) =
        z • (id ((g.val.app (op W)).hom (specDerivation f hU W z')) : Γ(P, W)) +
          z' • (id ((g.val.app (op W)).hom (specDerivation f hU W z)) : Γ(P, W)) := by
    intro g W z z'
    rw [specDerivation_mul]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·)
      ((ModuleCat.Hom.hom (g.val.app (op W))).map_smul z _)
      ((ModuleCat.Hom.hom (g.val.app (op W))).map_smul z' _))
  have hres : ∀ (g : specDifferentials f hU ⟶ P) (W W' : (Spec Γ(X, U)).Opens) (hle : W' ≤ W)
      (z : Γ(Spec Γ(X, U), W)),
      (g.val.app (op W')).hom (specDerivation f hU W' ((Spec Γ(X, U)).presheaf.map
        (homOfLE hle).op z)) =
        P.presheaf.map (homOfLE hle).op ((g.val.app (op W)).hom (specDerivation f hU W z)) := by
    intro g W W' hle z
    rw [specDerivation_map]
    exact PresheafOfModules.naturality_apply g.val (homOfLE hle).op _
  have key := DifferentialsAffine.eq_of_eq_on_affineOpen
    (isAffineOpen_top (Spec Γ(X, U)))
    (fun W _ => (ModuleCat.Hom.hom (g.val.app (op W))).toAddMonoidHom.comp
      (specDerivation f hU W))
    (fun W _ => (ModuleCat.Hom.hom (g'.val.app (op W))).toAddMonoidHom.comp
      (specDerivation f hU W))
    (fun W _ => hmul g W) (fun W _ => hmul g' W)
    (fun W W' _ hle => hres g W W' hle) (fun W W' _ hle => hres g' W W' hle)
    (AddMonoidHom.ext h)
  intro W z
  exact DFunLike.congr_fun (congrFun (congrFun key W) le_top) z

end HomExt


/-! ### The derivation on the whole spectrum is the universal relative derivation on `U` -/

section Top

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)

/-- On the global sections of `Spec Γ(X, U)`, the derivation `specDerivation` is the universal
derivation on `Γ(X, U)`. -/
theorem specDerivation_top (a : Γ(X, U)) :
    specDerivation f hU ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv a) =
      (Scheme.Hom.relativeDifferentials f).presheaf.map
          (homOfLE (le_of_eq (hU.fromSpec_image_top))).op
        ((Scheme.Hom.universalRelativeDerivation f).d a) := by
  have h1 : (hU.fromSpec.appIso ⊤).inv.hom ((Scheme.ΓSpecIso Γ(X, U)).inv a) =
      X.presheaf.map (homOfLE (le_of_eq (hU.fromSpec_image_top))).op a := by
    refine Eq.trans ?_ (congrArg (fun g => (CommRingCat.Hom.hom g) a)
      (hU.fromSpec.appLE_appIso_inv (le_of_eq hU.fromSpec_preimage_self.symm)))
    exact congrArg (fun y => (hU.fromSpec.appIso ⊤).inv.hom y)
      (congrArg (fun g => (CommRingCat.Hom.hom g) a) (fromSpec_appLE_top hU)).symm
  exact (congrArg (fun y => (Scheme.Hom.universalRelativeDerivation f).d y) h1).trans
    ((Scheme.Hom.universalRelativeDerivation f).d_map
      (homOfLE (le_of_eq (hU.fromSpec_image_top))).op a)

/-- The image in `X` of the preimage of `U` in `Spec Γ(X, U)` is `U`. -/
theorem fromSpec_image_preimage_self :
    hU.fromSpec ''ᵁ (hU.fromSpec ⁻¹ᵁ U) = U := by
  rw [hU.fromSpec_preimage_self, hU.fromSpec_image_top]

end Top


/-! ### The morphism back from the quasi-coherent sheaf -/

section FromTilde

/-- On the global sections of a module on `Spec A`, a global section of the structure sheaf acts as
the corresponding element of `A`. -/
theorem inv_smul_eq {A : CommRingCat.{u}} {M : (Spec A).Modules} (a : A) (x : Γ(M, ⊤)) :
    (Scheme.ΓSpecIso A).inv a • x = a • x :=
  (smul_Spec_top ((Scheme.ΓSpecIso A).inv a) x).symm.trans
    (congrArg (fun z => z • x) (Iso.inv_hom_id_apply (Scheme.ΓSpecIso A) a))

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
  (hUV : U ≤ f ⁻¹ᵁ V)

/-- The derivation `specDerivation` on global sections, as a derivation of `Γ(X, U)` over `Γ(S, V)`.
-/
noncomputable def specTopDerivation :
    (moduleSpecΓFunctor.obj (specDifferentials f hU)).Derivation (f.appLE V U hUV) :=
  ModuleCat.Derivation.mk
    (fun a => specDerivation f hU ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv a))
    (fun a b => (congrArg (fun y => specDerivation f hU ⊤ y)
        (map_add (CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(X, U)).inv) a b)).trans
      (map_add (specDerivation f hU ⊤) _ _))
    (fun a b => ((congrArg (fun y => specDerivation f hU ⊤ y)
          (map_mul (CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(X, U)).inv) a b)).trans
        (specDerivation_mul f hU ⊤ _ _)).trans
      (congrArg₂ (fun p q => p + q) (inv_smul_eq a _) (inv_smul_eq b _)))
    (fun r => (specDerivation_top f hU ((f.appLE V U hUV).hom r)).trans
      ((congrArg (fun y => (Scheme.Hom.relativeDifferentials f).presheaf.map
            (homOfLE (le_of_eq (hU.fromSpec_image_top))).op y)
          (AffineDifferentials.d_appLE_eq_zero f _
            (Scheme.Hom.universalRelativeDerivation f) V U hUV r)).trans (map_zero _)))

/-- The morphism from the quasi-coherent module of the Kähler differentials to `specDifferentials`
given by `specTopDerivation`. -/
noncomputable def fromTilde :
    tilde (kaehlerModule f hUV) ⟶ specDifferentials f hU :=
  (tilde.adjunction.homEquiv (kaehlerModule f hUV) (specDifferentials f hU)).symm
    (specTopDerivation f hU hUV).desc

/-- On the image of a Kähler differential, `fromTilde` is the linear map given by
`specTopDerivation`. -/
theorem fromTilde_toTildeTop (m : kaehlerModule f hUV) :
    ((fromTilde f hU hUV).val.app (op ⊤)).hom ((toTildeTop f hUV).hom m) =
      (specTopDerivation f hU hUV).desc.hom m := by
  have h := (tilde.adjunction.homEquiv (kaehlerModule f hUV)
    (specDifferentials f hU)).apply_symm_apply (specTopDerivation f hU hUV).desc
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g => (ModuleCat.Hom.hom g) m) h

/-- The morphism `fromTilde` sends `kaehlerSeed` to `specDerivation` on global sections. -/
theorem fromTilde_kaehlerSeed (z : Γ(Spec Γ(X, U), ⊤)) :
    ((fromTilde f hU hUV).val.app (op ⊤)).hom (kaehlerSeed f hUV z) =
      specDerivation f hU ⊤ z := by
  rw [show kaehlerSeed f hUV z = (toTildeTop f hUV).hom
      (CommRingCat.KaehlerDifferential.d ((Scheme.ΓSpecIso Γ(X, U)).hom z)) from rfl,
    fromTilde_toTildeTop]
  refine (ModuleCat.Derivation.desc_d (specTopDerivation f hU hUV) _).trans ?_
  exact congrArg (fun y => specDerivation f hU ⊤ y)
    (Iso.hom_inv_id_apply (Scheme.ΓSpecIso Γ(X, U)) z)

end FromTilde


/-! ### Differentials over affine opens -/

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
  (hUV : U ≤ f ⁻¹ᵁ V)

/-- Pullback of a section over `U` to `Spec Γ(X, U)` is the canonical isomorphism to its global
sections. -/
theorem map_topToPreimage_app (a : Γ(X, U)) :
    (Spec Γ(X, U)).presheaf.map (topToPreimage hU).op ((hU.fromSpec.app U).hom a) =
      (Scheme.ΓSpecIso Γ(X, U)).inv a :=
  congrArg (fun g => (CommRingCat.Hom.hom g) a) (fromSpec_appLE_top hU)

/-- The unit of the adjunction of restriction to `Spec Γ(X, U)` is restriction of sections. -/
theorem restrictAdjunction_unit_app (W : X.Opens)
    (ω : Γ(Scheme.Hom.relativeDifferentials f, W)) :
    ((((Scheme.Modules.restrictAdjunction hU.fromSpec).unit.app
          (Scheme.Hom.relativeDifferentials f)).val.app (op W)).hom ω) =
      (Scheme.Hom.relativeDifferentials f).presheaf.map
        (homOfLE (hU.fromSpec.image_preimage_le W)).op ω := rfl

/-- Let `ψ` be a morphism from the sheaf of relative differentials of `f` to the direct image of a
module on `Spec Γ(X, U)` that is given by a family `E` compatible with restriction. The adjoint of
`ψ` is given on the differentials of global sections by `E`. -/
private theorem homEquiv_symm_app_top_specDerivation {T : (Spec Γ(X, U)).Modules}
    (E : ∀ W : (Spec Γ(X, U)).Opens, Γ(Spec Γ(X, U), W) →+ Γ(T, W))
    (hres : ∀ (W W' : (Spec Γ(X, U)).Opens) (i : W' ⟶ W) (a : Γ(Spec Γ(X, U), W)),
      E W' ((Spec Γ(X, U)).presheaf.map i.op a) = T.presheaf.map i.op (E W a))
    (ψ' : specDifferentials f hU ⟶ T)
    (hψ : ∀ (W : X.Opens) (a : Γ(X, W)),
      ((((Scheme.Modules.restrictAdjunction hU.fromSpec).homEquiv
        (Scheme.Hom.relativeDifferentials f) T) ψ').val.app (op W)).hom
          ((Scheme.Hom.universalRelativeDerivation f).d a) =
        E (hU.fromSpec ⁻¹ᵁ W) ((hU.fromSpec.app W).hom a))
    (z : Γ(Spec Γ(X, U), ⊤)) :
    (ψ'.val.app (op ⊤)).hom (specDerivation f hU ⊤ z) = E ⊤ z := by
  let b := (hU.fromSpec.app U).hom ((Scheme.ΓSpecIso Γ(X, U)).hom z)
  have hstar : (ψ'.val.app (op (hU.fromSpec ⁻¹ᵁ U))).hom
      (specDerivation f hU (hU.fromSpec ⁻¹ᵁ U) b) = E (hU.fromSpec ⁻¹ᵁ U) b :=
    (homEquiv_d f hU ψ' U ((Scheme.ΓSpecIso Γ(X, U)).hom z)).symm.trans (hψ U _)
  have e1 : (Spec Γ(X, U)).presheaf.map (topToPreimage hU).op b = z :=
    (map_topToPreimage_app hU _).trans (Iso.hom_inv_id_apply _ _)
  have e2 := congrArg (fun y => (ModuleCat.Hom.hom (ψ'.val.app (op ⊤)))
    (specDerivation f hU ⊤ y)) e1
  have e3 := congrArg (fun y => (ModuleCat.Hom.hom (ψ'.val.app (op ⊤))) y)
    (specDerivation_map f hU (topToPreimage hU) b)
  have e4 := PresheafOfModules.naturality_apply ψ'.val (topToPreimage hU).op
    (specDerivation f hU (hU.fromSpec ⁻¹ᵁ U) b)
  have e5 := congrArg (fun y => (ConcreteCategory.hom
    (T.presheaf.map (topToPreimage hU).op)) y) hstar
  have e6 := (hres (hU.fromSpec ⁻¹ᵁ U) ⊤ (topToPreimage hU) b).symm
  exact ((((e2.symm.trans e3).trans e4).trans e5).trans e6).trans (congrArg (E ⊤) e1)

/-- For affine `U` and `V` there is a morphism `ψ` from the sheaf of relative differentials of `f`
to the direct image of the module of the Kähler differentials of `Γ(X, U)` over `Γ(S, V)` that sends
`d b` to `d b`, and whose composition with the canonical morphism back is the unit of the
adjunction. -/
private theorem exists_relativeDifferentials_hom_comp_fromTilde (hV : IsAffineOpen V) :
    ∃ ψ : Scheme.Hom.relativeDifferentials f ⟶
        (Scheme.Modules.pushforward hU.fromSpec).obj (tilde (kaehlerModule f hUV)),
      (∀ b : Γ(X, U), (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op
          ((ψ.val.app (op U)).hom ((Scheme.Hom.universalRelativeDerivation f).d b)) =
        (toTildeTop f hUV).hom (CommRingCat.KaehlerDifferential.d b)) ∧
      ψ ≫ (Scheme.Modules.pushforward hU.fromSpec).map (fromTilde f hU hUV) =
        (Scheme.Modules.restrictAdjunction hU.fromSpec).unit.app
          (Scheme.Hom.relativeDifferentials f) := by
  obtain ⟨E, ψ, hE, hres, hψ⟩ := exists_relativeDifferentials_hom_of_affine f hU hV hUV
    (kaehlerSeed f hUV) (kaehlerSeed_mul f hUV) (kaehlerSeed_base f hU hUV)
  obtain ⟨ψ', hψ'eq⟩ : ∃ q : specDifferentials f hU ⟶ tilde (kaehlerModule f hUV),
      (Scheme.Modules.restrictAdjunction hU.fromSpec).homEquiv
        (Scheme.Hom.relativeDifferentials f) (tilde (kaehlerModule f hUV)) q = ψ :=
    ⟨_, Equiv.apply_symm_apply _ ψ⟩
  have hψ'top (z : Γ(Spec Γ(X, U), ⊤)) :
      (ψ'.val.app (op ⊤)).hom (specDerivation f hU ⊤ z) = kaehlerSeed f hUV z :=
    (homEquiv_symm_app_top_specDerivation f hU E hres ψ' (hψ'eq ▸ hψ) z).trans
      (DFunLike.congr_fun hE z)
  have hcomp : ψ' ≫ fromTilde f hU hUV = 𝟙 _ := by
    refine spec_hom_ext_top f hU _ _ fun z => ?_
    have h1 : ((ψ' ≫ fromTilde f hU hUV).val.app (op ⊤)).hom (specDerivation f hU ⊤ z) =
        ((fromTilde f hU hUV).val.app (op ⊤)).hom
          ((ψ'.val.app (op ⊤)).hom (specDerivation f hU ⊤ z)) := rfl
    rw [h1, hψ'top z]
    exact fromTilde_kaehlerSeed ..
  refine ⟨ψ, fun b => ?_, ?_⟩
  · rw [hψ U b, ← hres (hU.fromSpec ⁻¹ᵁ U) ⊤ (topToPreimage hU), hE]
    exact congrArg (fun z => (toTildeTop f hUV).hom
        (CommRingCat.KaehlerDifferential.d (f := f.appLE V U hUV) z))
      (ΓSpecIso_hom_appLE_top hU b)
  · rw [← hψ'eq, ← Adjunction.homEquiv_naturality_right, hcomp, Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id]
    exact Category.comp_id _

/-- The composition of the restriction from the inverse image of `U` to `Spec Γ(X, U)` with the
inverse of the isomorphism onto the global sections is injective. -/
private theorem kaehlerRetraction_injective :
    Function.Injective (ModuleCat.Hom.hom (kaehlerRetraction f hU hUV)) := by
  have hinvhom : ∀ x, (toTildeTop f hUV).hom ((inv (toTildeTop f hUV)).hom x) = x := fun x =>
    congrArg (fun m => (ModuleCat.Hom.hom m) x) (IsIso.inv_hom_id (toTildeTop f hUV))
  intro x y hxy
  rw [kaehlerRetraction_apply, kaehlerRetraction_apply] at hxy
  have h3 : (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op x =
      (tilde (kaehlerModule f hUV)).presheaf.map (topToPreimage hU).op y :=
    (hinvhom _).symm.trans
      ((congrArg (fun w => (toTildeTop f hUV).hom w) hxy).trans (hinvhom _))
  exact map_injective (tilde (kaehlerModule f hUV)) (topToPreimage hU)
    (homOfLE (le_top : hU.fromSpec ⁻¹ᵁ U ≤ ⊤)) h3

include hU in
/-- For affine `U` and `V`, the canonical map from the Kähler differentials of `Γ(X, U)` over `Γ(S,
V)` to the sections of `Ω_{X/S}` over `U` is an isomorphism. -/
theorem isIso_kaehlerToSections (hV : IsAffineOpen V) :
    IsIso (AffineDifferentials.kaehlerToSections f V U hUV) := by
  obtain ⟨ψ, hd, hunit⟩ := exists_relativeDifferentials_hom_comp_fromTilde f hU hUV hV
  have hψinj : Function.Injective (ModuleCat.Hom.hom (ψ.val.app (op U))) := by
    intro ω ω' hωω'
    have h1 := congrArg (fun m => (ModuleCat.Hom.hom (m.val.app (op U))) ω) hunit
    have h2 := congrArg (fun m => (ModuleCat.Hom.hom (m.val.app (op U))) ω') hunit
    rw [restrictAdjunction_unit_app f hU U ω] at h1
    rw [restrictAdjunction_unit_app f hU U ω'] at h2
    refine map_injective (Scheme.Hom.relativeDifferentials f)
      (homOfLE (hU.fromSpec.image_preimage_le U))
      (homOfLE (le_of_eq (fromSpec_image_preimage_self hU).symm)) ?_
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact congrArg (fun y => (ModuleCat.Hom.hom ((fromTilde f hU hUV).val.app
      (op (hU.fromSpec ⁻¹ᵁ U)))) y) hωω'
  have key : ∀ b : Γ(X, U), (kaehlerRetraction f hU hUV).hom ((ψ.val.app (op U)).hom
        ((Scheme.Hom.universalRelativeDerivation f).d b)) =
      CommRingCat.KaehlerDifferential.d b := fun b =>
    (kaehlerRetraction_apply f hU hUV _).trans
      ((congrArg (fun z => (inv (toTildeTop f hUV)).hom z) (hd b)).trans
        (congrArg (fun g => (ModuleCat.Hom.hom g) (CommRingCat.KaehlerDifferential.d b))
          (IsIso.hom_inv_id (toTildeTop f hUV))))
  have hsplit : AffineDifferentials.kaehlerToSections f V U hUV ≫
      (ψ.val.app (op U) ≫ kaehlerRetraction f hU hUV) = 𝟙 _ := by
    refine CommRingCat.KaehlerDifferential.ext fun b => ?_
    exact (congrArg (fun z => (kaehlerRetraction f hU hUV).hom ((ψ.val.app (op U)).hom z))
      (AffineDifferentials.kaehlerToSections_d f V U hUV b)).trans (key b)
  refine ⟨ψ.val.app (op U) ≫ kaehlerRetraction f hU hUV, hsplit, ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun ω => ?_)
  refine (kaehlerRetraction_injective f hU hUV).comp hψinj ?_
  exact congrArg (fun g => (ModuleCat.Hom.hom g)
    ((kaehlerRetraction f hU hUV).hom ((ψ.val.app (op U)).hom ω))) hsplit

include hU in
/-- **Stacks 01UT.** Let `f : X ⟶ S` be a morphism of schemes and `U` and `V` affine opens of `X`
and `S` with `f(U) ⊆ V`. There is exactly one isomorphism of the sections of `Ω_{X/S}` over `U` with
the Kähler differentials of `Γ(X, U)` over `Γ(S, V)` that is compatible with the universal
derivations. -/
@[stacks 01UT]
theorem existsUnique_affineDifferentialsIso (hV : IsAffineOpen V) :
    ∃! e : (Scheme.Hom.relativeDifferentials f).val.obj (.op U) ≅
        CommRingCat.KaehlerDifferential (f.appLE V U hUV),
      ∀ a : Γ(X, U), e.hom.hom ((Scheme.Hom.universalRelativeDerivation f).d a) =
        CommRingCat.KaehlerDifferential.d a :=
  (AffineDifferentials.existsUnique_affineDifferentialsIso_iff_isIso f V U hUV).mpr
    (isIso_kaehlerToSections f hU hUV hV)

end Main

end DCAG.AlgebraicGeometry.AffineDifferentialsIso

end
