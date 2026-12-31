/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ZariskiModuleChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import SchemeTheory.Descent.ZariskiHomAmalgamation

/-!
# Morphisms of restrictions of modules on sections

A morphism of the restrictions to an open `W` of two sheaves of modules on a scheme induces a linear
map of the modules of sections over every open `V ≤ W`.  This map is functorial, commutes with
restriction, and determines the morphism.

## Main definitions

* `AlgebraicGeometry.localAppFun`: the map of sections over `V`, as a function.
* `AlgebraicGeometry.localAppEquiv`: the linear equivalence induced by an isomorphism.

## Main results

* `AlgebraicGeometry.localApp_comp`, `AlgebraicGeometry.localApp_id`: functoriality.
* `AlgebraicGeometry.hom_ext_of_localApp_image`: a morphism of restrictions is determined by its
  maps of sections.
* `AlgebraicGeometry.restrictFunctor_map_comp_eq`: a triangle of morphisms of restrictions commutes
  if it commutes on sections.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Limits
open scoped AlgebraicGeometry

universe v u

namespace AlgebraicGeometry

open DCAG.SheafOfModules Pseudofunctor.LocallyDiscreteOpToCat

section LocalApp

variable {X : Scheme.{u}} {W : X.Opens}

/-- The composite of two restriction maps of a module from an open to itself is the identity. -/
lemma presheaf_map_round_assoc (M : X.Modules) {P Q : (X.Opens)ᵒᵖ} (h₁ : P ⟶ Q) (h₂ : Q ⟶ P)
    {Z : Ab} (k : M.presheaf.obj P ⟶ Z) :
    M.presheaf.map h₁ ≫ M.presheaf.map h₂ ≫ k = k := by
  rw [presheaf_map_comp₂_assoc M h₁ h₂ (𝟙 _), CategoryTheory.Functor.map_id, Category.id_comp]

/-- The map of sections of a composite is the composite of the maps of sections. -/
lemma localApp_comp {A B C : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (ψ : Scheme.Modules.restrict B W.ι ⟶ Scheme.Modules.restrict C W.ι)
    (V : X.Opens) (hV : V ≤ W) :
    localApp (φ ≫ ψ) V hV = localApp φ V hV ≫ localApp ψ V hV := by
  simp only [localApp, Scheme.Modules.Hom.comp_app, Category.assoc]
  rw [presheaf_map_round_assoc B _ _, Iso.hom_inv_id_assoc]

/-- The map of sections of the identity is the identity. -/
lemma localApp_id (A : X.Modules) (V : X.Opens) (hV : V ≤ W) :
    localApp (𝟙 (Scheme.Modules.restrict A W.ι)) V hV = 𝟙 _ := by
  simp only [localApp, Scheme.Modules.Hom.id_app, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [presheaf_map_comp₂ A _ _ (𝟙 _), CategoryTheory.Functor.map_id]

/-- The map of sections over `W.ι ''ᵁ U` of the restriction of a morphism of modules on `X` is
the component of that morphism. -/
lemma localApp_restrictFunctor_map_image {A B : X.Modules} (ψ : A ⟶ B) (U : W.toScheme.Opens) :
    localApp ((Scheme.Modules.restrictFunctor W.ι).map ψ) (W.ι ''ᵁ U)
        (Scheme.Opens.ι_image_le W U) = ψ.app (W.ι ''ᵁ U) := by
  rw [localApp_image, restrictFunctor_map_app]
  simp only [Scheme.Modules.restrictAppIso, Iso.refl_inv, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The map of sections over `V ≤ W` of a morphism of the restrictions to `W`, as a function on
the modules of sections. -/
noncomputable def localAppFun {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (V : X.Opens)
    (hV : V ≤ W) : ToType (A.val.obj (op V)) → ToType (B.val.obj (op V)) :=
  fun s ↦ ConcreteCategory.hom (localApp φ V hV) s

/-- `localAppFun` of a composite is the composite. -/
lemma localAppFun_comp {A B C : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (ψ : Scheme.Modules.restrict B W.ι ⟶ Scheme.Modules.restrict C W.ι)
    (V : X.Opens) (hV : V ≤ W) (s : ToType (A.val.obj (op V))) :
    localAppFun (φ ≫ ψ) V hV s = localAppFun ψ V hV (localAppFun φ V hV s) :=
  ConcreteCategory.congr_hom (localApp_comp φ ψ V hV) s

/-- `localAppFun` of the identity is the identity. -/
lemma localAppFun_id (A : X.Modules) (V : X.Opens) (hV : V ≤ W)
    (s : ToType (A.val.obj (op V))) :
    localAppFun (𝟙 (Scheme.Modules.restrict A W.ι)) V hV s = s :=
  ConcreteCategory.congr_hom (localApp_id A V hV) s

/-- `localAppFun` commutes with the restriction of sections. -/
lemma localAppFun_naturality {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) {V V' : X.Opens}
    (hV : V ≤ W) (hV' : V' ≤ W) (i : V' ⟶ V) (s : ToType (A.val.obj (op V))) :
    B.val.map i.op (localAppFun φ V hV s) = localAppFun φ V' hV' (A.val.map i.op s) :=
  ConcreteCategory.congr_hom (localApp_naturality φ hV hV' i) s

/-- `localAppFun` is linear over the functions on the open. -/
lemma localAppFun_smul {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (V : X.Opens)
    (hV : V ≤ W) (r : ToType (X.ringCatSheaf.obj.obj (op V)))
    (s : ToType (A.val.obj (op V))) :
    localAppFun φ V hV (r • s) = r • localAppFun φ V hV s :=
  localApp_smul φ V hV r s

/-- The linear equivalence of the modules of sections over `V ≤ W` induced by an isomorphism of
the restrictions to `W`. -/
noncomputable def localAppEquiv {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ≅ Scheme.Modules.restrict B W.ι) (V : X.Opens)
    (hV : V ≤ W) :
    ToType (A.val.obj (op V)) ≃ₗ[ToType (X.ringCatSheaf.obj.obj (op V))]
      ToType (B.val.obj (op V)) where
  toFun := localAppFun φ.hom V hV
  invFun := localAppFun φ.inv V hV
  map_add' s t :=
    map_add (ConcreteCategory.hom (localApp φ.hom V hV)) s t
  map_smul' r s := by simpa using localAppFun_smul φ.hom V hV r s
  left_inv s := by
    rw [← localAppFun_comp, φ.hom_inv_id, localAppFun_id]
  right_inv s := by
    rw [← localAppFun_comp, φ.inv_hom_id, localAppFun_id]

/-- Two morphisms of the restrictions to `W` agree if their maps of sections over the opens
`W.ι ''ᵁ U` agree. -/
lemma hom_ext_of_localApp_image {A B : X.Modules}
    (φ ψ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (h : ∀ U : W.toScheme.Opens, localApp φ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U) =
      localApp ψ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U)) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  have h' := ((localApp_image φ U).symm.trans (h U)).trans (localApp_image ψ U)
  exact (cancel_mono (B.restrictAppIso W.ι U).hom).mp
    ((cancel_epi (A.restrictAppIso W.ι U).inv).mp h')

/-- A triangle of maps of sections over an open `V` commutes if it commutes on every section. -/
lemma app_comp_localApp {G A B : X.Modules} {V : X.Opens} (hV : V ≤ W) (φ : G ⟶ A) (ψ : G ⟶ B)
    (θ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (h : ∀ s : ToType (G.val.obj (op V)), localAppFun θ V hV (φ.app V s) = ψ.app V s) :
    φ.app V ≫ localApp θ V hV = ψ.app V :=
  ConcreteCategory.ext_apply fun s ↦ (CategoryTheory.comp_apply _ _ s).trans (h s)

/-- A triangle with a morphism of restrictions to `W` as one side commutes if the triangles of
the maps of sections over the opens contained in `W` commute. -/
lemma restrictFunctor_map_comp_eq {G A B : X.Modules} (φ : G ⟶ A) (ψ : G ⟶ B)
    (θ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (h : ∀ (V : X.Opens) (hV : V ≤ W), φ.app V ≫ localApp θ V hV = ψ.app V) :
    (Scheme.Modules.restrictFunctor W.ι).map φ ≫ θ =
      (Scheme.Modules.restrictFunctor W.ι).map ψ :=
  hom_ext_of_localApp_image _ _ fun U ↦
    (localApp_comp _ _ _ _).trans
      ((congrArg (· ≫ localApp θ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U))
          (localApp_restrictFunctor_map_image φ U)).trans
        ((h (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U)).trans
          (localApp_restrictFunctor_map_image ψ U).symm))

end LocalApp

end AlgebraicGeometry

end
