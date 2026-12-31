/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparisonCocycle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Morphisms between derived pullbacks over affine schemes and over rings

Let `g : R₀ ⟶ R` be a ring map.  For objects `𝕂`, `𝕃` of `D(R₀)` the morphisms between the derived
pullbacks of `𝕂^~` and `𝕃^~` along `Spec R ⟶ Spec R₀` are the morphisms `R ⊗ᴸ 𝕂 ⟶ R ⊗ᴸ 𝕃` in `D(R)`,
because the derived pullback of `𝕂^~` is `(R ⊗ᴸ 𝕂)^~` ([Stacks, Tag 08DW]) and `𝕂 ↦ 𝕂^~` is fully
faithful ([Stacks, Tag 06Z0]).  This identification is compatible with derived pullback along
`Spec R' ⟶ Spec R` and derived extension of scalars along `R ⟶ R'`.  The same holds for schemes
isomorphic to spectra.

## Main definitions

* `AlgebraicGeometry.StandardModel.specDerivedPullbackTildeIso`: the derived pullback of `𝕂^~` along
  `Spec R ⟶ Spec R₀` is `(R ⊗ᴸ 𝕂)^~`.
* `AlgebraicGeometry.StandardModel.specDerivedPullbackHomEquiv`: the bijection of morphism sets for
  spectra.
* `AlgebraicGeometry.StandardModel.derivedPullbackHomEquivOfIsoSpec`: the bijection for schemes
  isomorphic to spectra.

## Main results

* `AlgebraicGeometry.StandardModel.derivedPullbackHomEquivOfIsoSpec_naturality`: the bijections are
  natural in the source.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.StandardModel

section Spec

variable {R₀ R R' : CommRingCat.{u}} (g : R₀ ⟶ R) (t : R ⟶ R')

/-- The isomorphism in `D(𝒪_{Spec R})` between the derived pullback of `M^~` along
`Spec R ⟶ Spec R₀` and `(R ⊗ᴸ M)^~`, [Stacks, Tag 08DW]. -/
def affinePullbackComparisonObjIso (M : DerivedCategory (ModuleCat.{u} R₀)) :
    (schemeDerivedPullback (Spec.map g)).obj ((tilde.functor R₀).mapDerivedCategory.obj M) ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) :=
  (affinePullbackComparison R₀ R g).app M

/-- The isomorphism between the derived pullback of `M^~` and `(R ⊗ᴸ M)^~` is given by the
comparison map. -/
theorem affinePullbackComparisonObjIso_hom (M : DerivedCategory (ModuleCat.{u} R₀)) :
    (affinePullbackComparisonObjIso g M).hom = affinePullbackComparisonApp g M := rfl

/-- The isomorphism between the derived pullback of `X` along `Spec R' ⟶ Spec R ⟶ Spec R₀` and that
along `Spec g'`, for `g' = g ≫ t`, [Stacks, Tag 0D5S]. -/
def specDerivedPullbackCompObjIso (g' : R₀ ⟶ R') (ht : g ≫ t = g')
    (X : DerivedCategory (Spec R₀).Modules) :
    (schemeDerivedPullback (Spec.map t)).obj ((schemeDerivedPullback (Spec.map g)).obj X) ≅
      (schemeDerivedPullback (Spec.map g')).obj X :=
  (DCAG.DerivedPullback.schemeFactorIso (Spec.map t) (Spec.map g) (Spec.map g')
    (by rw [← ht, Spec.map_comp])).app X

/-- For `g' = g ≫ t` the isomorphism of derived pullbacks is given by the comparison map of the
composition. -/
theorem specDerivedPullbackCompObjIso_hom (X : DerivedCategory (Spec R₀).Modules) :
    (specDerivedPullbackCompObjIso g t (g ≫ t) rfl X).hom = specDerivedPullbackCompApp g t X := rfl

/-- The isomorphism `R' ⊗ᴸ_R (R ⊗ᴸ_{R₀} M) ≅ R' ⊗ᴸ_{R₀} M`, for a ring map `g' : R₀ ⟶ R'` equal to
`g ≫ t`. -/
def derivedExtendScalarsCompObjIso (g' : R₀ ⟶ R') (ht : g ≫ t = g')
    (M : DerivedCategory (ModuleCat.{u} R₀)) :
    (totalDerivedExtensionScalars.{u, u, u} t.hom).functor.obj
        ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ≅
      (totalDerivedExtensionScalars.{u, u, u} g'.hom).functor.obj M :=
  (PseudoCoherence.derivedExtensionScalarsComp.{u, u} g.hom t.hom ≪≫
    PseudoCoherence.derivedExtensionScalarsCongr.{u, u} (congrArg CommRingCat.Hom.hom ht)).app M

/-- For `g' = g ≫ t` the isomorphism `R' ⊗ᴸ_R (R ⊗ᴸ_{R₀} M) ≅ R' ⊗ᴸ_{R₀} M` is given by the
comparison map of the composition. -/
theorem derivedExtendScalarsCompObjIso_hom (M : DerivedCategory (ModuleCat.{u} R₀)) :
    (derivedExtendScalarsCompObjIso g t (g ≫ t) rfl M).hom = derivedExtendScalarsCompApp g t M := by
  simp [derivedExtendScalarsCompObjIso, derivedExtendScalarsCompApp,
    PseudoCoherence.derivedExtensionScalarsCongr]

variable {X Y : DerivedCategory (Spec R₀).Modules} {𝕂 𝕃 : DerivedCategory (ModuleCat.{u} R₀)}
  (eX : X ≅ (tilde.functor R₀).mapDerivedCategory.obj 𝕂)
  (eY : Y ≅ (tilde.functor R₀).mapDerivedCategory.obj 𝕃)

/-- For `X ≅ 𝕂^~`, the isomorphism between the derived pullback of `X` along `Spec R ⟶ Spec R₀` and
`(R ⊗ᴸ 𝕂)^~`. -/
def specDerivedPullbackTildeIso {X : DerivedCategory (Spec R₀).Modules}
    {𝕂 : DerivedCategory (ModuleCat.{u} R₀)}
    (eX : X ≅ (tilde.functor R₀).mapDerivedCategory.obj 𝕂) :
    (schemeDerivedPullback (Spec.map g)).obj X ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕂) :=
  (schemeDerivedPullback (Spec.map g)).mapIso eX ≪≫ affinePullbackComparisonObjIso g 𝕂

/-- For `X ≅ 𝕂^~` and `Y ≅ 𝕃^~`, the bijection between the morphisms of the derived pullbacks of `X`
and `Y` to `Spec R` and the morphisms `R ⊗ᴸ 𝕂 ⟶ R ⊗ᴸ 𝕃`. -/
def specDerivedPullbackHomEquiv :
    ((schemeDerivedPullback (Spec.map g)).obj X ⟶ (schemeDerivedPullback (Spec.map g)).obj Y) ≃
      ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕂 ⟶
        (totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕃) :=
  ((specDerivedPullbackTildeIso g eX).homCongr (specDerivedPullbackTildeIso g eY)).trans
    (AlgebraicGeometry.tildeDerivedHomEquiv R _ _)

/-- The morphism of `D(𝒪_{Spec R})` given by the morphism `R ⊗ᴸ 𝕂 ⟶ R ⊗ᴸ 𝕃` of `φ` is the conjugate
of `φ` by the isomorphisms with `(R ⊗ᴸ 𝕂)^~` and `(R ⊗ᴸ 𝕃)^~`. -/
theorem tilde_map_specDerivedPullbackHomEquiv (φ : (schemeDerivedPullback (Spec.map g)).obj X ⟶
    (schemeDerivedPullback (Spec.map g)).obj Y) :
    (tilde.functor R).mapDerivedCategory.map (specDerivedPullbackHomEquiv g eX eY φ) =
      (specDerivedPullbackTildeIso g eX).inv ≫ φ ≫ (specDerivedPullbackTildeIso g eY).hom :=
  (AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful R).map_preimage _

/-- The isomorphisms between derived pullbacks of `X ≅ 𝕂^~` and `(R ⊗ᴸ 𝕂)^~` are compatible with
composition of ring maps. -/
theorem specDerivedPullbackTildeIso_comp :
    specDerivedPullbackCompObjIso g t (g ≫ t) rfl X ≪≫ specDerivedPullbackTildeIso (g ≫ t) eX =
      (schemeDerivedPullback (Spec.map t)).mapIso (specDerivedPullbackTildeIso g eX) ≪≫
        affinePullbackComparisonObjIso t
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕂) ≪≫
        (tilde.functor R').mapDerivedCategory.mapIso
          (derivedExtendScalarsCompObjIso g t (g ≫ t) rfl 𝕂) := by
  refine Iso.ext ?_
  simp only [specDerivedPullbackTildeIso, Iso.trans_hom, Functor.mapIso_hom,
    specDerivedPullbackCompObjIso_hom, affinePullbackComparisonObjIso_hom,
    derivedExtendScalarsCompObjIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% specDerivedPullbackCompApp_naturality, affinePullbackComparisonApp_cocycle]

/-- The derived extension of scalars along `t` of the morphism `R ⊗ᴸ 𝕂 ⟶ R ⊗ᴸ 𝕃` of `φ` corresponds
to the derived pullback along `Spec t` of the morphism of the associated complexes of sheaves. -/
private theorem tilde_map_extendScalars_map_specDerivedPullbackHomEquiv
    (φ : (schemeDerivedPullback (Spec.map g)).obj X ⟶ (schemeDerivedPullback (Spec.map g)).obj Y) :
    (tilde.functor R').mapDerivedCategory.map
        ((totalDerivedExtensionScalars.{u, u, u} t.hom).functor.map
          (specDerivedPullbackHomEquiv g eX eY φ)) =
      (affinePullbackComparisonObjIso t _).inv ≫ (schemeDerivedPullback (Spec.map t)).map
        ((tilde.functor R).mapDerivedCategory.map (specDerivedPullbackHomEquiv g eX eY φ)) ≫
        (affinePullbackComparisonObjIso t _).hom := by
  rw [Iso.eq_inv_comp, affinePullbackComparisonObjIso_hom, affinePullbackComparisonObjIso_hom,
    affinePullbackComparisonApp_naturality]

/-- **The bijections between morphisms over `Spec R` and over `R` are natural in `R`**: derived
pullback along `Spec R' ⟶ Spec R` corresponds to derived extension of scalars along `R ⟶ R'`. -/
theorem specDerivedPullbackHomEquiv_comp (g' : R₀ ⟶ R') (ht : g ≫ t = g')
    (φ : (schemeDerivedPullback (Spec.map g)).obj X ⟶ (schemeDerivedPullback (Spec.map g)).obj Y) :
    specDerivedPullbackHomEquiv g' eX eY
        ((specDerivedPullbackCompObjIso g t g' ht X).homCongr
          (specDerivedPullbackCompObjIso g t g' ht Y)
          ((schemeDerivedPullback (Spec.map t)).map φ)) =
      (derivedExtendScalarsCompObjIso g t g' ht 𝕂).homCongr
        (derivedExtendScalarsCompObjIso g t g' ht 𝕃)
        ((totalDerivedExtensionScalars.{u, u, u} t.hom).functor.map
          (specDerivedPullbackHomEquiv g eX eY φ)) := by
  subst ht
  apply (AlgebraicGeometry.tildeMapDerivedCategoryFullyFaithful R').map_injective
  have hX := specDerivedPullbackTildeIso_comp g t eX
  have hY := specDerivedPullbackTildeIso_comp g t eY
  have e1 : (specDerivedPullbackTildeIso (g ≫ t) eX).inv ≫
      ((specDerivedPullbackCompObjIso g t (g ≫ t) rfl X).inv ≫
        (schemeDerivedPullback (Spec.map t)).map φ ≫
        (specDerivedPullbackCompObjIso g t (g ≫ t) rfl Y).hom) ≫
          (specDerivedPullbackTildeIso (g ≫ t) eY).hom =
      (specDerivedPullbackCompObjIso g t (g ≫ t) rfl X ≪≫
        specDerivedPullbackTildeIso (g ≫ t) eX).inv ≫ (schemeDerivedPullback (Spec.map t)).map φ ≫
        (specDerivedPullbackCompObjIso g t (g ≫ t) rfl Y ≪≫
          specDerivedPullbackTildeIso (g ≫ t) eY).hom := by
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [tilde_map_specDerivedPullbackHomEquiv, Iso.homCongr_apply, Iso.homCongr_apply, e1, hX, hY,
    Functor.map_comp, Functor.map_comp, tilde_map_extendScalars_map_specDerivedPullbackHomEquiv,
    tilde_map_specDerivedPullbackHomEquiv]
  simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]

end Spec

section Schemes

variable {Z W W' : Scheme.{u}} {R₀ R R' : CommRingCat.{u}} (ε₀ : Z ≅ Spec R₀) (ε : W ≅ Spec R)
  (ε' : W' ≅ Spec R') (f : W ⟶ Z) (f' : W' ⟶ Z) (g : R₀ ⟶ R) (g' : R₀ ⟶ R')
  (h : ε.inv ≫ f = Spec.map g ≫ ε₀.inv) (h' : ε'.inv ≫ f' = Spec.map g' ≫ ε₀.inv)
  {K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))}
  {𝕂 𝕃 : DerivedCategory (ModuleCat.{u} R₀)}
  (eK : (derivedPullback ε₀.inv.toLRSHom.toShHom).obj K ≅
    (tilde.functor R₀).mapDerivedCategory.obj 𝕂)
  (eL : (derivedPullback ε₀.inv.toLRSHom.toShHom).obj L ≅
    (tilde.functor R₀).mapDerivedCategory.obj 𝕃)

/-- **Morphisms between derived pullbacks as morphisms over a ring.**  Let `f : W ⟶ Z` correspond to
`Spec g` under isomorphisms `W ≅ Spec R` and `Z ≅ Spec R₀`, and let `K`, `L` in `D(𝒪_Z)` correspond
to `𝕂^~` and `𝕃^~`.  The bijection `Hom(Lf^*K, Lf^*L) ≃ Hom(R ⊗ᴸ 𝕂, R ⊗ᴸ 𝕃)`. -/
def derivedPullbackHomEquivOfIsoSpec :
    ((derivedPullback f.toLRSHom.toShHom).obj K ⟶ (derivedPullback f.toLRSHom.toShHom).obj L) ≃
      ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕂 ⟶
        (totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj 𝕃) :=
  (Equiv.ofBijective _ (DCAG.DerivedPullback.bijective_schemeFactorSquareHom ε.inv f (Spec.map g)
    ε₀.inv h ε.hom ε.inv_hom_id ε.hom_inv_id K L)).trans (specDerivedPullbackHomEquiv g eK eL)

/-- **The bijections `Hom(Lf^*K, Lf^*L) ≃ Hom(R ⊗ᴸ 𝕂, R ⊗ᴸ 𝕃)` are natural**: if `τ : W' ⟶ W` over
`Z` corresponds to `Spec t` for `t : R ⟶ R'`, then derived pullback along `τ` corresponds to derived
extension of scalars along `t`. -/
theorem derivedPullbackHomEquivOfIsoSpec_naturality (τ : W' ⟶ W) (hτ : τ ≫ f = f') (t : R ⟶ R')
    (ht : g ≫ t = g')
    (hsr : Spec.map t ≫ ε.inv = ε'.inv ≫ τ)
    (φ : (derivedPullback f.toLRSHom.toShHom).obj K ⟶ (derivedPullback f.toLRSHom.toShHom).obj L) :
    derivedPullbackHomEquivOfIsoSpec ε₀ ε' f' g' h' eK eL
      (DCAG.DerivedPullback.schemeFactorHom τ f f' hτ K L φ) =
      (derivedExtendScalarsCompObjIso g t g' ht 𝕂).homCongr
        (derivedExtendScalarsCompObjIso g t g' ht 𝕃)
        ((totalDerivedExtensionScalars.{u, u, u} t.hom).functor.map
          (derivedPullbackHomEquivOfIsoSpec ε₀ ε f g h eK eL φ)) := by
  have hse : Spec.map t ≫ Spec.map g = Spec.map g' := by rw [← ht, Spec.map_comp]
  exact (congrArg (specDerivedPullbackHomEquiv g' eK eL)
    (DCAG.DerivedPullback.schemeFactorHom_schemeFactorSquareHom ε.inv f (Spec.map g) ε₀.inv
      (Spec.map t) τ ε'.inv f' (Spec.map g') h h' hse hτ hsr K L φ).symm).trans
    (specDerivedPullbackHomEquiv_comp g t eK eL g' ht _)

end Schemes

end AlgebraicGeometry.StandardModel

end
