/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ZariskiModuleChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.ZariskiQuasicoherentDescent
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Preliminaries.Stacks.Sites.Descent.OfRefinement
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebraObj

/-!
# The chart comparison for descent of modules along an open covering

This file supplies the dictionary between a descent datum for the pullback pseudofunctor of
sheaves of modules along a covering by open subschemes and the glueing data of sheaves of
`O`-modules of Stacks 00AM.  It is the input of the effectivity half of Stacks 023E, which is
reduced in `library/SchemeTheory/Descent/ZariskiQuasicoherentDescent.lean` to the single
statement `AlgebraicGeometry.ZariskiEssSurjToDescentDataOpens`.

The transition morphisms of a descent datum are indexed by an *arbitrary* object mapping to two
members of the family, while a glueing datum compares sections over the *opens* contained in two
members.  Translating between the two needs, for an open `V` contained in a member `W`, a
comparison of the pullback to `V` of the pushforward of a module on `W` with the pullback along
the inclusion `V ⟶ W`: this is `AlgebraicGeometry.openChartIso`.  Its compatibility with further
pullback, `AlgebraicGeometry.pullHom_openChartIso_hom`, is what makes the transitions of the
glueing datum compatible with restriction.

## Main results

* `AlgebraicGeometry.localApp_comp`, `AlgebraicGeometry.localApp_id`: the sections map of a
  morphism of restrictions is functorial.
* `AlgebraicGeometry.app_comp_localApp`, `AlgebraicGeometry.restrictFunctor_map_comp_eq` and
  `AlgebraicGeometry.pullback_map_comp_eq`: the three steps that promote an identity of sections
  maps to an identity of morphisms of pullbacks along an open immersion.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
* [Stacks Project, Tag 023E](https://stacks.math.columbia.edu/tag/023E)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Limits
open scoped AlgebraicGeometry

universe v u

namespace AlgebraicGeometry

open DCAG.SheafOfModules Pseudofunctor.LocallyDiscreteOpToCat

section LocalApp

variable {X : Scheme.{u}} {W : X.Opens}

/-- A round trip of restriction maps of a module inside a longer composite is the identity. -/
lemma presheaf_map_round_assoc (M : X.Modules) {P Q : (X.Opens)ᵒᵖ} (h₁ : P ⟶ Q) (h₂ : Q ⟶ P)
    {Z : Ab} (k : M.presheaf.obj P ⟶ Z) :
    M.presheaf.map h₁ ≫ M.presheaf.map h₂ ≫ k = k := by
  rw [presheaf_map_comp₂_assoc M h₁ h₂ (𝟙 _), CategoryTheory.Functor.map_id, Category.id_comp]

/-- `AlgebraicGeometry.localApp` is multiplicative. -/
lemma localApp_comp {A B C : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (ψ : Scheme.Modules.restrict B W.ι ⟶ Scheme.Modules.restrict C W.ι)
    (V : X.Opens) (hV : V ≤ W) :
    localApp (φ ≫ ψ) V hV = localApp φ V hV ≫ localApp ψ V hV := by
  simp only [localApp, Scheme.Modules.Hom.comp_app, Category.assoc]
  rw [presheaf_map_round_assoc B _ _, Iso.hom_inv_id_assoc]

/-- `AlgebraicGeometry.localApp` is unital. -/
lemma localApp_id (A : X.Modules) (V : X.Opens) (hV : V ≤ W) :
    localApp (𝟙 (Scheme.Modules.restrict A W.ι)) V hV = 𝟙 _ := by
  simp only [localApp, Scheme.Modules.Hom.id_app, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [presheaf_map_comp₂ A _ _ (𝟙 _), CategoryTheory.Functor.map_id]

/-- The sections map of the restriction of a global morphism, at an open of the form
`W.ι ''ᵁ U`, is the component of that morphism. -/
lemma localApp_restrictFunctor_map_image {A B : X.Modules} (ψ : A ⟶ B) (U : W.toScheme.Opens) :
    localApp ((Scheme.Modules.restrictFunctor W.ι).map ψ) (W.ι ''ᵁ U)
        (Scheme.Opens.ι_image_le W U) = ψ.app (W.ι ''ᵁ U) := by
  rw [localApp_image, restrictFunctor_map_app]
  simp only [Scheme.Modules.restrictAppIso, Iso.refl_inv, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The sections map over `V ≤ W` of a morphism of the restrictions to `W`, as a function on the
underlying types of the modules of sections. -/
noncomputable def localAppFun {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (V : X.Opens)
    (hV : V ≤ W) : ToType (A.val.obj (op V)) → ToType (B.val.obj (op V)) :=
  fun s ↦ ConcreteCategory.hom (localApp φ V hV) s

/-- `AlgebraicGeometry.localAppFun` is multiplicative. -/
lemma localAppFun_comp {A B C : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (ψ : Scheme.Modules.restrict B W.ι ⟶ Scheme.Modules.restrict C W.ι)
    (V : X.Opens) (hV : V ≤ W) (s : ToType (A.val.obj (op V))) :
    localAppFun (φ ≫ ψ) V hV s = localAppFun ψ V hV (localAppFun φ V hV s) :=
  ConcreteCategory.congr_hom (localApp_comp φ ψ V hV) s

/-- `AlgebraicGeometry.localAppFun` is unital. -/
lemma localAppFun_id (A : X.Modules) (V : X.Opens) (hV : V ≤ W)
    (s : ToType (A.val.obj (op V))) :
    localAppFun (𝟙 (Scheme.Modules.restrict A W.ι)) V hV s = s :=
  ConcreteCategory.congr_hom (localApp_id A V hV) s

/-- `AlgebraicGeometry.localAppFun` commutes with restriction of sections. -/
lemma localAppFun_naturality {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) {V V' : X.Opens}
    (hV : V ≤ W) (hV' : V' ≤ W) (i : V' ⟶ V) (s : ToType (A.val.obj (op V))) :
    B.val.map i.op (localAppFun φ V hV s) = localAppFun φ V' hV' (A.val.map i.op s) :=
  ConcreteCategory.congr_hom (localApp_naturality φ hV hV' i) s

/-- `AlgebraicGeometry.localAppFun` is linear over the functions on the open. -/
lemma localAppFun_smul {A B : X.Modules}
    (φ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι) (V : X.Opens)
    (hV : V ≤ W) (r : ToType (X.ringCatSheaf.obj.obj (op V)))
    (s : ToType (A.val.obj (op V))) :
    localAppFun φ V hV (r • s) = r • localAppFun φ V hV s :=
  localApp_smul φ V hV r s

/-- **The sections equivalence of an isomorphism of restrictions.**  An isomorphism of the
restrictions to an open `W` of two sheaves of modules induces, over every open `V ≤ W`, a
linear equivalence of the modules of sections. -/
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

/-- **A morphism of restrictions is determined by its sections maps.**  Two morphisms of the
restrictions to `W` of two sheaves of modules agree as soon as their sections maps over the opens
of the form `W.ι ''ᵁ U` agree. -/
lemma hom_ext_of_localApp_image {A B : X.Modules}
    (φ ψ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (h : ∀ U : W.toScheme.Opens, localApp φ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U) =
      localApp ψ (W.ι ''ᵁ U) (Scheme.Opens.ι_image_le W U)) : φ = ψ := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  have h' := ((localApp_image φ U).symm.trans (h U)).trans (localApp_image ψ U)
  exact (cancel_mono (B.restrictAppIso W.ι U).hom).mp
    ((cancel_epi (A.restrictAppIso W.ι U).inv).mp h')

/-- **From sections to the sections map.**  A triangle of sections maps over a single open `V`
commutes as soon as it commutes on every section.

The sections map is spelled with `CategoryTheory.ConcreteCategory.hom`, which is the spelling
`AlgebraicGeometry.localAppFun` uses, so no further translation is needed.  The `ext` tactic
would instead produce `AddCommGrpCat.Hom.hom`, in which none of the `localAppFun` lemmas apply. -/
lemma app_comp_localApp {G A B : X.Modules} {V : X.Opens} (hV : V ≤ W) (φ : G ⟶ A) (ψ : G ⟶ B)
    (θ : Scheme.Modules.restrict A W.ι ⟶ Scheme.Modules.restrict B W.ι)
    (h : ∀ s : ToType (G.val.obj (op V)), localAppFun θ V hV (φ.app V s) = ψ.app V s) :
    φ.app V ≫ localApp θ V hV = ψ.app V :=
  ConcreteCategory.ext_apply fun s ↦ (CategoryTheory.comp_apply _ _ s).trans (h s)

/-- **From the sections maps to the morphism.**  A triangle whose slanted side is a morphism of
restrictions commutes as soon as the triangles of sections maps over the opens contained in `W`
commute. -/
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
