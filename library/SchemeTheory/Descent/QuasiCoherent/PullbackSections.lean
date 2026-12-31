/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiCoherent/PullbackSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The presheaf of sections of the pullbacks of a module

For a module `F` on a scheme `S`, the global sections of the pullbacks of `F` form a presheaf of
abelian groups on the category of schemes over `S`.

## Main definitions

* `AlgebraicGeometry.pullbackSectionsMap`: the pullback of global sections.
* `AlgebraicGeometry.PullbackSectionsPresheaf`: a presheaf with these values and restriction maps.
* `AlgebraicGeometry.quasiCoherentPresheaf`, `AlgebraicGeometry.quasiCoherentPresheafFunctor`: the
  presheaf of a quasi-coherent module.

## Main results

* `AlgebraicGeometry.pullbackId_unit`, `AlgebraicGeometry.pullbackComp_unit`: the unit of the
  adjunction of pullback and pushforward at an identity and at a composition.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local simp] Scheme.Modules.pseudofunctor_associativity
  Scheme.Modules.pseudofunctor_left_unitality
  Scheme.Modules.pseudofunctor_right_unitality
  CategoryTheory.Bicategory.toNatTrans_conjugateEquiv
  CategoryTheory.unit_conjugateEquiv
  Scheme.Modules.conjugateEquiv_pullbackId_hom
  CategoryTheory.Bicategory.Adjunction.ofCat_comp
  Scheme.Modules.conjugateEquiv_pullbackComp_inv

/-- The isomorphism `(𝟙 X)^* f^* M ≅ (𝟙 X ≫ f)^* M ≅ f^* M` is that of the pullback along the
identity. -/
@[simp] lemma pullbackComp_hom_app_comp_pullbackCongr_hom_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (h : 𝟙 X ≫ f = f) :
    (Scheme.Modules.pullbackComp (𝟙 X) f).hom.app M ≫
      (Scheme.Modules.pullbackCongr h).hom.app M =
        (Scheme.Modules.pullbackId X).hom.app
          ((Scheme.Modules.pullback f).obj M) := by
  let e := (Scheme.Modules.pullbackComp (𝟙 X) f).inv.app M
  rw [← cancel_epi e]
  simp only [e, Iso.inv_hom_id_app_assoc]
  have h := CategoryTheory.NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_right_unitality (f := f)) M
  convert h.symm using 1 <;>
    simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app,
      CategoryTheory.Functor.rightUnitor_hom_app,
      Scheme.Modules.pullbackCongr] <;> simp

/-- The unit `M ⟶ (𝟙 X)_* (𝟙 X)^* M` is the canonical isomorphism, after identifying `(𝟙 X)^* M`
with `M`. -/
lemma pullbackId_unit {X : Scheme.{u}} (M : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app M ≫
      (Scheme.Modules.pushforward (𝟙 X)).map
        ((Scheme.Modules.pullbackId X).hom.app M) =
      (Scheme.Modules.pushforwardId X).inv.app M := by
  have h := CategoryTheory.unit_conjugateEquiv CategoryTheory.Adjunction.id
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom M
  simpa [Scheme.Modules.conjugateEquiv_pullbackId_hom] using h.symm

/-- The unit `M ⟶ (f ≫ g)_* (f ≫ g)^* M` is the composition of the units of `g` and `f`, after
identifying `(f ≫ g)^* M` with `f^* g^* M`. -/
lemma pullbackComp_unit {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback f).obj
            ((Scheme.Modules.pullback g).obj M)) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  simpa [CategoryTheory.Adjunction.comp_unit_app,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv] using h.symm

private lemma pullbackComp_congr {A B C D : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (u : B ⟶ D) (v : A ⟶ D)
    (p : g ≫ h = u) (q : f ≫ u = v) (M : D.Modules) :
    (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M ≫
      (Scheme.Modules.pullbackCongr
        (by simp [Category.assoc, p, q] : (f ≫ g) ≫ h = v)).hom.app M =
    (Scheme.Modules.pullbackComp f g).inv.app
        ((Scheme.Modules.pullback h).obj M) ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackComp g h).hom.app M ≫
          (Scheme.Modules.pullbackCongr p).hom.app M) ≫
      (Scheme.Modules.pullbackComp f u).hom.app M ≫
      (Scheme.Modules.pullbackCongr q).hom.app M := by
  cases p
  cases q
  have hassoc := CategoryTheory.NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity f g h) M
  simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.Functor.whiskerRight_app,
    CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.associator_hom_app] at hassoc
  simp only [Functor.comp_obj, Category.id_comp, eqToHom_app, Scheme.Modules.pullbackCongr,
    eqToIso.hom, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at hassoc ⊢
  rw [← cancel_epi
    ((Scheme.Modules.pullbackComp f (g ≫ h)).inv.app M ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackComp g h).inv.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app
        ((Scheme.Modules.pullback h).obj M))]
  simp only [← Category.assoc] at hassoc ⊢
  rw [hassoc]
  simp

private noncomputable def sectionMorphism {S : Scheme.{u}}
    (F : S.Modules) {X Y : Over S} (g : X ⟶ Y) :
    (Scheme.Modules.pullback Y.hom).obj F ⟶
      (Scheme.Modules.pushforward g.left).obj
        ((Scheme.Modules.pullback X.hom).obj F) :=
  (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app
      ((Scheme.Modules.pullback Y.hom).obj F) ≫
    (Scheme.Modules.pushforward g.left).map
      ((Scheme.Modules.pullbackComp g.left Y.hom).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F)

private lemma sectionMorphism_comp {S : Scheme.{u}}
    (F : S.Modules) {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sectionMorphism F (f ≫ g) =
      sectionMorphism F g ≫
        (Scheme.Modules.pushforward g.left).map
          (sectionMorphism F f) ≫
        (Scheme.Modules.pushforwardComp f.left g.left).hom.app
          ((Scheme.Modules.pullback X.hom).obj F) := by
  let A := (Scheme.Modules.pullback Z.hom).obj F
  let B := (Scheme.Modules.pullback Y.hom).obj F
  let C := (Scheme.Modules.pullback X.hom).obj F
  let ag : (Scheme.Modules.pullback g.left).obj A ⟶ B :=
    (Scheme.Modules.pullbackComp g.left Z.hom).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F
  let af : (Scheme.Modules.pullback f.left).obj B ⟶ C :=
    (Scheme.Modules.pullbackComp f.left Y.hom).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Over.w f)).hom.app F
  unfold sectionMorphism
  simp only [Over.comp_left]
  rw [pullbackComp_congr f.left g.left Z.hom Y.hom X.hom
    (Over.w g) (Over.w f) F]
  change (Scheme.Modules.pullbackPushforwardAdjunction
      (f.left ≫ g.left)).unit.app A ≫
    (Scheme.Modules.pushforward (f.left ≫ g.left)).map
      ((Scheme.Modules.pullbackComp f.left g.left).inv.app A ≫
        (Scheme.Modules.pullback f.left).map ag ≫ af) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app A ≫
      (Scheme.Modules.pushforward g.left).map ag) ≫
      (Scheme.Modules.pushforward g.left).map
        ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app B ≫
          (Scheme.Modules.pushforward f.left).map af) ≫
      (Scheme.Modules.pushforwardComp f.left g.left).hom.app C
  have hn := (Scheme.Modules.pushforwardComp f.left g.left).hom.naturality
    ((Scheme.Modules.pullback f.left).map ag ≫ af)
  have hf := (Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.naturality ag
  rw [Functor.map_comp, ← Category.assoc, pullbackComp_unit f.left g.left]
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc] at hn hf ⊢
  rw [← hn, ← Functor.map_comp_assoc, ← hf, Functor.map_comp_assoc]

private lemma topMap_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (N : Y.Modules) (P : X.Modules)
    (b : M ⟶ (Scheme.Modules.pushforward g).obj N)
    (c : N ⟶ (Scheme.Modules.pushforward f).obj P) :
    (b ≫ (Scheme.Modules.pushforward g).map c ≫
      (Scheme.Modules.pushforwardComp f g).hom.app P).app ⊤ ≫
        P.presheaf.map (eqToHom (show ⊤ = (f ≫ g) ⁻¹ᵁ ⊤ by simp)).op =
      (b.app ⊤ ≫ N.presheaf.map (eqToHom (show ⊤ = g ⁻¹ᵁ ⊤ by simp)).op) ≫
        (c.app ⊤ ≫ P.presheaf.map (eqToHom (show ⊤ = f ⁻¹ᵁ ⊤ by simp)).op) := by
  ext x
  simp [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app]
  rfl

/-- The map `Γ(Y, Y.hom^* F) ⟶ Γ(X, X.hom^* F)` on global sections induced by a morphism `X ⟶ Y`
of schemes over `S`. -/
noncomputable def pullbackSectionsMap {S : Scheme.{u}}
    (F : S.Modules) {X Y : Over S} (g : X ⟶ Y) :
    Γ((Scheme.Modules.pullback Y.hom).obj F, ⊤) ⟶
      Γ((Scheme.Modules.pullback X.hom).obj F, ⊤) := by
  let M := (Scheme.Modules.pullback Y.hom).obj F
  let a : (Scheme.Modules.pullback g.left).obj M ⟶
      (Scheme.Modules.pullback X.hom).obj F :=
    (Scheme.Modules.pullbackComp g.left Y.hom).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Over.w g)).hom.app F
  let b : M ⟶ (Scheme.Modules.pushforward g.left).obj
      ((Scheme.Modules.pullback X.hom).obj F) :=
    (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M ≫
      (Scheme.Modules.pushforward g.left).map a
  exact b.app ⊤ ≫
    ((Scheme.Modules.pullback X.hom).obj F).presheaf.map
      (eqToHom (by simp)).op

private lemma pullbackSectionsMap_eq {S : Scheme.{u}}
    (F : S.Modules) {X Y : Over S} (g : X ⟶ Y) :
    pullbackSectionsMap F g = (sectionMorphism F g).app ⊤ ≫
      ((Scheme.Modules.pullback X.hom).obj F).presheaf.map
        (eqToHom (show ⊤ = g.left ⁻¹ᵁ ⊤ by simp)).op := by
  rfl

private lemma pullbackSectionsMap_id {S : Scheme.{u}}
    (F : S.Modules) (T : Over S) : pullbackSectionsMap F (𝟙 T) = 𝟙 _ := by
  unfold pullbackSectionsMap
  simp only [Over.id_left, pullbackComp_hom_app_comp_pullbackCongr_hom_app, pullbackId_unit,
    Scheme.Modules.pushforwardId_inv_app_app]
  simp only [Scheme.Modules.pushforward_obj_obj, Scheme.Hom.id_base,
    TopologicalSpace.Opens.map_top, Functor.id_obj, Functor.op_obj, Category.id_comp]
  convert ((Scheme.Modules.pullback T.hom).obj F).presheaf.map_id
    (op (⊤ : T.left.Opens)) using 1

private lemma pullbackSectionsMap_comp {S : Scheme.{u}}
    (F : S.Modules) {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackSectionsMap F (f ≫ g) =
      pullbackSectionsMap F g ≫ pullbackSectionsMap F f := by
  rw [pullbackSectionsMap_eq F (f ≫ g), pullbackSectionsMap_eq F g,
    pullbackSectionsMap_eq F f, sectionMorphism_comp F f g]
  exact topMap_comp f.left g.left
    ((Scheme.Modules.pullback Z.hom).obj F)
    ((Scheme.Modules.pullback Y.hom).obj F)
    ((Scheme.Modules.pullback X.hom).obj F)
    (sectionMorphism F g) (sectionMorphism F f)

/-- A presheaf of abelian groups on the schemes over `S` whose value on `T ⟶ S` is the group of
global sections of the pullback of `F` to `T`, with the pullback of sections as restriction maps. -/
structure PullbackSectionsPresheaf (S : Scheme.{u})
    (F : S.Modules) where
  /-- The underlying abelian presheaf. -/
  functor : CategoryTheory.Functor (Over S)ᵒᵖ AddCommGrpCat.{u}
  /-- Its value on a scheme `T ⟶ S` is `Γ(T, T.hom^* F)`. -/
  objIso (T : (Over S)ᵒᵖ) :
    functor.obj T ≅ Γ((Scheme.Modules.pullback T.unop.hom).obj F, ⊤)
  /-- Its restriction maps are the pullback of global sections. -/
  map_objIso {T U : (Over S)ᵒᵖ} (g : T ⟶ U) :
    (objIso T).inv ≫ functor.map g ≫ (objIso U).hom =
      pullbackSectionsMap F g.unop

/-- The presheaf on the schemes over `S` that sends `f : T ⟶ S` to `Γ(T, f^* F)`, for a module `F`
on `S`. -/
@[stacks 03DS]
noncomputable def quasiCoherentPresheaf (S : Scheme.{u}) (F : S.Modules) :
    PullbackSectionsPresheaf S F := by
  let obj (T : (Over S)ᵒᵖ) : AddCommGrpCat.{u} :=
    AddCommGrpCat.of (Γ((Scheme.Modules.pullback T.unop.hom).obj F, ⊤))
  let map {T U : (Over S)ᵒᵖ} (g : T ⟶ U) : obj T ⟶ obj U :=
    pullbackSectionsMap F g.unop
  let functor : CategoryTheory.Functor (Over S)ᵒᵖ AddCommGrpCat.{u} :=
    { obj := obj
      map := map
      map_id := by intro T; exact pullbackSectionsMap_id F T.unop
      map_comp := by intro T U V f g; exact pullbackSectionsMap_comp F g.unop f.unop
    }
  refine { functor := functor, objIso := fun T ↦ Iso.refl _, map_objIso := ?_ }
  intro T U g
  change (𝟙 _) ≫ pullbackSectionsMap F g.unop ≫ (𝟙 _) = _
  simp

/-- The functor `(Sch/S)ᵒᵖ ⥤ Ab` underlying the presheaf of a module. -/
noncomputable abbrev quasiCoherentPresheafFunctor (S : Scheme.{u}) (F : S.Modules) :
    CategoryTheory.Functor (Over S)ᵒᵖ AddCommGrpCat.{u} :=
  (quasiCoherentPresheaf S F).functor

end AlgebraicGeometry
