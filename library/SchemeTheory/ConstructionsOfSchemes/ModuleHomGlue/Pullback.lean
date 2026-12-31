/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleHomGlue/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import SchemeTheory.CohomologyOfSchemes.CoefficientNat.Basic

/-!
# Morphisms of restrictions from morphisms of inverse images

Along an open immersion `f`, the inverse image `f^*M` of a module is its restriction.  So a
morphism `f^*M ⟶ f^*N` gives a morphism of restrictions, to which the glueing of
`Preliminaries.SheavesOnSpaces.ModuleHomGlue.Restrict` applies.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleHomGlue.ofPullback`: the morphism of restrictions attached to a
  morphism of inverse images.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.ofPullback_pullback_map`: the inverse image of a morphism
  `M ⟶ N` gives its restriction.
* `DCAG.AlgebraicGeometry.ModuleHomGlue.ofPullback_pullbackComp`: `ofPullback` is compatible with
  composition of open immersions.
* `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_ofPullback_eq_of_refinement`: two morphisms on
  opens of a cover have equal components on an open if they agree on a common refinement.

## References

* [Stacks Project, Tag 01XL](https://stacks.math.columbia.edu/tag/01XL)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

/-- The morphism of restrictions `M|_X ⟶ N|_X` attached to a morphism `f^*M ⟶ f^*N`, for an open
immersion `f : X ⟶ Y`. -/
def ofPullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
    (φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N) :
    M.restrict f ⟶ N.restrict f :=
  (Scheme.Modules.restrictFunctorIsoPullback f).hom.app M ≫ φ ≫
    (Scheme.Modules.restrictFunctorIsoPullback f).inv.app N

/-- The morphism of restrictions attached to `f^*θ` is the restriction of `θ`. -/
theorem ofPullback_pullback_map {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (θ : M ⟶ N) :
    ofPullback f ((Scheme.Modules.pullback f).map θ) =
      (Scheme.Modules.restrictFunctor f).map θ := by
  simp only [ofPullback]
  rw [← Category.assoc,
    ← (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality θ, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

/-- If the morphism of restrictions attached to `φ : f^*M ⟶ f^*N` is the restriction of `θ`, then
`φ = f^*θ`. -/
theorem pullback_map_eq_of_restrictFunctor_map_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M N : Y.Modules} (θ : M ⟶ N)
    (φ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    (h : (Scheme.Modules.restrictFunctor f).map θ = ofPullback f φ) :
    (Scheme.Modules.pullback f).map θ = φ := by
  have h' : ofPullback f ((Scheme.Modules.pullback f).map θ) = ofPullback f φ :=
    (ofPullback_pullback_map f θ).trans h
  simp only [ofPullback] at h'
  exact (cancel_mono _).mp ((cancel_epi _).mp h')

section Comp

variable {Y Z₁ Z₂ : Scheme.{u}} (g : Z₁ ⟶ Y) [IsOpenImmersion g] (k : Z₂ ⟶ Z₁)
  [IsOpenImmersion k]

/-- The isomorphisms between restrictions and inverse images are compatible with composition: the
passage from `M|_{Z₂}` to `k^*g^*M` through `(M|_{Z₁})|_{Z₂}` is the passage through `(k ≫ g)^*M`.
-/
@[reassoc]
theorem restrictFunctorComp_hom_comp_isoPullback (M : Y.Modules) :
    (Scheme.Modules.restrictFunctorComp k g).hom.app M ≫
        (Scheme.Modules.restrictFunctor k).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M) ≫
        (Scheme.Modules.restrictFunctorIsoPullback k).hom.app
          ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.restrictFunctorIsoPullback (k ≫ g)).hom.app M ≫
        (Scheme.Modules.pullbackComp k g).inv.app M := by
  have pf := (Category.assoc _ _ _).symm.trans
    (DCAG.CoefficientNaturality.restrictFunctorIsoPullback_comp k g M)
  rw [← cancel_mono ((Scheme.Modules.pullbackComp k g).hom.app M)]
  simp only [Category.assoc, pf, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- The inverse form of `restrictFunctorComp_hom_comp_isoPullback`: the two passages from `k^*g^*N`
to `N|_{Z₂}` agree. -/
theorem isoPullback_inv_comp_restrictFunctorComp_inv (N : Y.Modules) :
    (Scheme.Modules.restrictFunctorIsoPullback k).inv.app
          ((Scheme.Modules.pullback g).obj N) ≫
        (Scheme.Modules.restrictFunctor k).map
          ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app N) ≫
        (Scheme.Modules.restrictFunctorComp k g).inv.app N =
      (Scheme.Modules.pullbackComp k g).hom.app N ≫
        (Scheme.Modules.restrictFunctorIsoPullback (k ≫ g)).inv.app N := by
  have h := (IsIso.inv_eq_inv (f := _ ≫ _ ≫ _)).mpr (restrictFunctorComp_hom_comp_isoPullback g k N)
  simpa [IsIso.inv_comp, ← Functor.map_inv] using h

/-- If `φ' : (k ≫ g)^*M ⟶ (k ≫ g)^*N` corresponds to `k^*φ`, the morphism of restrictions attached
to `φ'` is the restriction along `k` of the one attached to `φ`. -/
theorem ofPullback_pullbackComp {M N : Y.Modules}
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (φ' : (Scheme.Modules.pullback (k ≫ g)).obj M ⟶ (Scheme.Modules.pullback (k ≫ g)).obj N)
    (hφ : (Scheme.Modules.pullbackComp k g).inv.app M ≫
            (Scheme.Modules.pullback k).map φ ≫
            (Scheme.Modules.pullbackComp k g).hom.app N = φ') :
    ofPullback (k ≫ g) φ' =
      (Scheme.Modules.restrictFunctorComp k g).hom.app M ≫
        (Scheme.Modules.restrictFunctor k).map (ofPullback g φ) ≫
        (Scheme.Modules.restrictFunctorComp k g).inv.app N := by
  subst hφ
  simp only [ofPullback, Functor.map_comp, Category.assoc]
  rw [← ofPullback_pullback_map k φ]
  simp only [ofPullback, Category.assoc]
  rw [restrictFunctorComp_hom_comp_isoPullback_assoc,
    isoPullback_inv_comp_restrictFunctorComp_inv]

end Comp

section LocalApp

/-- The isomorphism of inverse images given by `f = f` is the identity. -/
theorem pullbackCongr_rfl {X Y : Scheme.{u}} {f : X ⟶ Y} :
    Scheme.Modules.pullbackCongr (rfl : f = f) = Iso.refl (Scheme.Modules.pullback f) :=
  eqToIso_refl _

/-- The component of a morphism of restrictions on an open `V = f(W)` is its component on `f(W)`,
read through the equality of opens. -/
theorem localApp_eq_map {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (ψ : M.restrict f ⟶ N.restrict f) {W : X.Opens} {V : Y.Opens}
    (hWV : f ''ᵁ W = V) :
    localApp f ψ hWV =
      M.presheaf.map (eqToHom hWV).op ≫ appImage f ψ W ≫
        N.presheaf.map (eqToHom hWV.symm).op := by
  subst hWV
  rw [localApp_image]
  simp

/-- The component on `W` of the restriction along `k` of a morphism `ψ` is the component of `ψ` on
`k(W)`. -/
theorem appImage_restrictFunctorComp {Y Z₁ Z₂ : Scheme.{u}} (g : Z₁ ⟶ Y)
    [IsOpenImmersion g] (k : Z₂ ⟶ Z₁) [IsOpenImmersion k] {M N : Y.Modules}
    (ψ : M.restrict g ⟶ N.restrict g) (W : Z₂.Opens) :
    appImage (k ≫ g) ((Scheme.Modules.restrictFunctorComp k g).hom.app M ≫
        (Scheme.Modules.restrictFunctor k).map ψ ≫
        (Scheme.Modules.restrictFunctorComp k g).inv.app N) W =
      M.presheaf.map (eqToHom (Scheme.Hom.comp_image k g W).symm).op ≫
        appImage g ψ (k ''ᵁ W) ≫
        N.presheaf.map (eqToHom (Scheme.Hom.comp_image k g W)).op :=
  rfl

/-- If `φ'` is the inverse image of `φ` along `k`, for `g' = k ≫ g`, the morphisms of restrictions
attached to `φ` and `φ'` have the same component on every open that is an image under `g` and under
`g'`. -/
theorem localApp_ofPullback_eq {Y Z₁ Z₂ : Scheme.{u}}
    (g : Z₁ ⟶ Y) [IsOpenImmersion g] (k : Z₂ ⟶ Z₁) [IsOpenImmersion k]
    {g' : Z₂ ⟶ Y} [IsOpenImmersion g'] (hk : k ≫ g = g')
    {M N : Y.Modules}
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (φ' : (Scheme.Modules.pullback g').obj M ⟶ (Scheme.Modules.pullback g').obj N)
    (hφ : (Scheme.Modules.pullbackCongr hk).inv.app M ≫
            (Scheme.Modules.pullbackComp k g).inv.app M ≫
            (Scheme.Modules.pullback k).map φ ≫
            (Scheme.Modules.pullbackComp k g).hom.app N ≫
            (Scheme.Modules.pullbackCongr hk).hom.app N = φ')
    {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} {V : Y.Opens}
    (h₁ : g ''ᵁ W₁ = V) (h₂ : g' ''ᵁ W₂ = V) :
    localApp g (ofPullback g φ) h₁ = localApp g' (ofPullback g' φ') h₂ := by
  subst hk
  rw [pullbackCongr_rfl] at hφ
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at hφ
  have hres := ofPullback_pullbackComp g k φ φ' hφ
  obtain rfl : W₁ = k ''ᵁ W₂ :=
    g.image_injective (h₁.trans (h₂.symm.trans (Scheme.Hom.comp_image k g W₂)))
  rw [hres, localApp_eq_map, localApp_eq_map, appImage_restrictFunctorComp]
  simp only [Category.assoc]
  rw [DCAG.CoefficientNaturality.thin_map_comp₂ N.presheaf _ _ (eqToHom h₁.symm).op]
  conv_rhs => rw [← Category.assoc]
  rw [DCAG.CoefficientNaturality.thin_map_comp₂ M.presheaf _ _ (eqToHom h₁).op]

/-- If `φ₁` and `φ₂` have the same inverse image on a common refinement `Z` of `Z₁` and `Z₂`, the
morphisms of restrictions attached to them have the same component on every open that is an image of
opens of `Z₁`, `Z₂` and `Z`. -/
theorem localApp_ofPullback_eq_of_refinement {Y Z Z₁ Z₂ : Scheme.{u}}
    (g₁ : Z₁ ⟶ Y) [IsOpenImmersion g₁] (g₂ : Z₂ ⟶ Y) [IsOpenImmersion g₂]
    {g : Z ⟶ Y} [IsOpenImmersion g]
    (k₁ : Z ⟶ Z₁) [IsOpenImmersion k₁] (hk₁ : k₁ ≫ g₁ = g)
    (k₂ : Z ⟶ Z₂) [IsOpenImmersion k₂] (hk₂ : k₂ ≫ g₂ = g)
    {M N : Y.Modules}
    (φ₁ : (Scheme.Modules.pullback g₁).obj M ⟶ (Scheme.Modules.pullback g₁).obj N)
    (φ₂ : (Scheme.Modules.pullback g₂).obj M ⟶ (Scheme.Modules.pullback g₂).obj N)
    (φ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N)
    (hφ₁ : (Scheme.Modules.pullbackCongr hk₁).inv.app M ≫
            (Scheme.Modules.pullbackComp k₁ g₁).inv.app M ≫
            (Scheme.Modules.pullback k₁).map φ₁ ≫
            (Scheme.Modules.pullbackComp k₁ g₁).hom.app N ≫
            (Scheme.Modules.pullbackCongr hk₁).hom.app N = φ)
    (hφ₂ : (Scheme.Modules.pullbackCongr hk₂).inv.app M ≫
            (Scheme.Modules.pullbackComp k₂ g₂).inv.app M ≫
            (Scheme.Modules.pullback k₂).map φ₂ ≫
            (Scheme.Modules.pullbackComp k₂ g₂).hom.app N ≫
            (Scheme.Modules.pullbackCongr hk₂).hom.app N = φ)
    {W₁ : Z₁.Opens} {W₂ : Z₂.Opens} {W : Z.Opens} {V : Y.Opens}
    (h₁ : g₁ ''ᵁ W₁ = V) (h₂ : g₂ ''ᵁ W₂ = V) (h : g ''ᵁ W = V) :
    localApp g₁ (ofPullback g₁ φ₁) h₁ = localApp g₂ (ofPullback g₂ φ₂) h₂ :=
  (localApp_ofPullback_eq g₁ k₁ hk₁ φ₁ φ hφ₁ h₁ h).trans
    (localApp_ofPullback_eq g₂ k₂ hk₂ φ₂ φ hφ₂ h₂ h).symm

end LocalApp

end DCAG.AlgebraicGeometry.ModuleHomGlue
