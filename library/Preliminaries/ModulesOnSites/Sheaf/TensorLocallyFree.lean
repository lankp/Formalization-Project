/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Locally bijective morphisms, localization and sheafification
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

universe u v w

namespace DCAG.SheafOfModules.TensorLocalProperties

/-- A morphism of presheaves of sets `Q ⟶ N` that extends a morphism of modules `P ⟶ N` along a
locally surjective `f : P ⟶ Q` is additive, if `N` is a sheaf. -/
private theorem map_add_of_comp_eq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) (g : P ⟶ N) (φ : ∀ X : Cᵒᵖ, Q.obj X → N.obj X)
    (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), φ X (f.app X x) = g.app X x)
    (hn : ∀ {X Y : Cᵒᵖ} (k : X ⟶ Y) (x : Q.obj X),
      φ Y (Q.restrictₛₗ k x) = N.restrictₛₗ k (φ X x)) (X : Cᵒᵖ) (x y : Q.obj X) :
    φ X (x + y) = φ X x + φ X y := by
  apply hN.isSeparated _ _ (J.intersection_covering
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) x)
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) y))
  rintro Y k ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  change P.obj (Opposite.op Y) at a b
  change f.app _ a = Q.restrictₛₗ k.op x at ha
  change f.app _ b = Q.restrictₛₗ k.op y at hb
  change N.restrictₛₗ k.op (φ X (x + y)) = N.restrictₛₗ k.op (φ X x + φ X y)
  calc N.restrictₛₗ k.op (φ X (x + y))
      = φ (Opposite.op Y) (Q.restrictₛₗ k.op (x + y)) := (hn k.op (x + y)).symm
    _ = φ (Opposite.op Y) (f.app (Opposite.op Y) (a + b)) := by
        rw [map_add, map_add, ha, hb]
    _ = g.app (Opposite.op Y) (a + b) := hf _ (a + b)
    _ = g.app (Opposite.op Y) a + g.app (Opposite.op Y) b := map_add _ a b
    _ = φ (Opposite.op Y) (f.app (Opposite.op Y) a) +
          φ (Opposite.op Y) (f.app (Opposite.op Y) b) := by rw [hf, hf]
    _ = φ (Opposite.op Y) (Q.restrictₛₗ k.op x) +
          φ (Opposite.op Y) (Q.restrictₛₗ k.op y) := by rw [ha, hb]
    _ = N.restrictₛₗ k.op (φ X x) + N.restrictₛₗ k.op (φ X y) := by rw [hn, hn]
    _ = N.restrictₛₗ k.op (φ X x + φ X y) := (map_add _ _ _).symm

/-- A morphism of presheaves of sets `Q ⟶ N` that extends a morphism of modules `P ⟶ N` along a
locally surjective `f : P ⟶ Q` is linear, if `N` is a sheaf. -/
private theorem map_smul_of_comp_eq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) (g : P ⟶ N) (φ : ∀ X : Cᵒᵖ, Q.obj X → N.obj X)
    (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), φ X (f.app X x) = g.app X x)
    (hn : ∀ {X Y : Cᵒᵖ} (k : X ⟶ Y) (x : Q.obj X),
      φ Y (Q.restrictₛₗ k x) = N.restrictₛₗ k (φ X x)) (X : Cᵒᵖ) (r : R.obj X) (x : Q.obj X) :
    φ X (r • x) = r • φ X x := by
  apply hN.isSeparated _ _
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) x)
  rintro Y k ⟨a, ha⟩
  change P.obj (Opposite.op Y) at a
  change f.app _ a = Q.restrictₛₗ k.op x at ha
  change N.restrictₛₗ k.op (φ X (r • x)) = N.restrictₛₗ k.op (r • φ X x)
  calc N.restrictₛₗ k.op (φ X (r • x))
      = φ (Opposite.op Y) (Q.restrictₛₗ k.op (r • x)) := (hn k.op (r • x)).symm
    _ = φ (Opposite.op Y) (R.map k.op r • Q.restrictₛₗ k.op x) := by
        rw [map_smulₛₗ]
    _ = φ (Opposite.op Y) (R.map k.op r • f.app (Opposite.op Y) a) := by rw [ha]
    _ = φ (Opposite.op Y) (f.app (Opposite.op Y) (R.map k.op r • a)) := by
        rw [map_smul]
    _ = g.app (Opposite.op Y) (R.map k.op r • a) := hf _ _
    _ = R.map k.op r • g.app (Opposite.op Y) a := map_smul _ _ _
    _ = R.map k.op r • φ (Opposite.op Y) (f.app (Opposite.op Y) a) := by rw [hf]
    _ = R.map k.op r • φ (Opposite.op Y) (Q.restrictₛₗ k.op x) := by rw [ha]
    _ = R.map k.op r • N.restrictₛₗ k.op (φ X x) := by rw [hn]
    _ = N.restrictₛₗ k.op (r • φ X x) := (map_smulₛₗ _ _ _).symm

private theorem existsUnique_moduleHom_of_locallyBijective_aux {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    {f : P ⟶ Q} [PresheafOfModules.IsLocallySurjective J f] (hN : Presheaf.IsSheaf J N.presheaf)
    {g : P ⟶ N} :
    let T := PresheafOfModules.toPresheaf R ⋙
      (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type w)).obj (forget _)
    ∀ (h : T.obj Q ⟶ T.obj N),
    (∀ (y : T.obj Q ⟶ T.obj N), (fun (χ : T.obj Q ⟶ T.obj N) ↦ T.map f ≫ χ = T.map g) y → y = h) →
    let φ (X : Cᵒᵖ) : Q.obj X → N.obj X := h.app X
    ∀ (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), φ X (f.app X x) = g.app X x)
      (hn : ∀ {X Y : Cᵒᵖ} (k : X ⟶ Y) (x : Q.obj X), φ Y (Q.restrictₛₗ k x) =
        N.restrictₛₗ k (φ X x)),
    let h' : Q ⟶ N := {
      app X := ModuleCat.ofHom {
        toFun := φ X
        map_add' := map_add_of_comp_eq f hN g φ hf hn X
        map_smul' := map_smul_of_comp_eq f hN g φ hf hn X
      }
      naturality k := ModuleCat.hom_ext (LinearMap.ext (hn k)) }
    f ≫ h' = g → ∃! h : Q ⟶ N, f ≫ h = g := by
  intro T h hu φ hf hn h' hh'
  refine ⟨h', hh', fun h'' hh'' ↦ ?_⟩
  have eq : T.map h'' = h := hu _ (by
    change T.map f ≫ T.map h'' = T.map g; rw [← T.map_comp, hh''])
  ext X x
  exact ConcreteCategory.congr_hom (congr_app eq X) x

/-- A morphism from `P` to a sheaf extends uniquely along a locally bijective `f : P ⟶ Q`. -/
theorem existsUnique_moduleHom_of_locallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) (g : P ⟶ N) :
    ∃! h : Q ⟶ N, f ≫ h = g := by
  let T := PresheafOfModules.toPresheaf R ⋙
    (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type w)).obj (forget _)
  have hNs : Presheaf.IsSheaf J (T.obj N) :=
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj ⟨N.presheaf, hN⟩).property
  have : Presheaf.IsLocallyInjective J (T.map f) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf R).map f) (forget AddCommGrpCat)))
  have : Presheaf.IsLocallySurjective J (T.map f) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf R).map f) (forget AddCommGrpCat)))
  obtain ⟨h, hh, hu⟩ := Presheaf.existsUnique_hom_of_isLocallyBijective J
    (T.map f) (T.map g) hNs
  let φ (X : Cᵒᵖ) : Q.obj X → N.obj X := h.app X
  have hf (X : Cᵒᵖ) (x : P.obj X) : φ X (f.app X x) = g.app X x :=
    ConcreteCategory.congr_hom (congr_app hh X) x
  have hn {X Y : Cᵒᵖ} (k : X ⟶ Y) (x : Q.obj X) :
      φ Y (Q.restrictₛₗ k x) = N.restrictₛₗ k (φ X x) :=
    ConcreteCategory.congr_hom (h.naturality k) x
  let h' : Q ⟶ N := {
    app X := ModuleCat.ofHom {
      toFun := φ X
      map_add' := map_add_of_comp_eq f hN g φ hf hn X
      map_smul' := map_smul_of_comp_eq f hN g φ hf hn X
    }
    naturality k := ModuleCat.hom_ext (LinearMap.ext (hn k)) }
  have hh' : f ≫ h' = g := by
    ext X x
    exact hf X x
  exact existsUnique_moduleHom_of_locallyBijective_aux hN h hu hf hn hh'

/-- Morphisms from `Q` to a sheaf are those from `P`, for a locally bijective `f : P ⟶ Q`. -/
noncomputable def moduleHomEquivOfLocallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {P Q N : PresheafOfModules.{w} R}
    (f : P ⟶ Q) [PresheafOfModules.IsLocallyInjective J f]
    [PresheafOfModules.IsLocallySurjective J f]
    (hN : Presheaf.IsSheaf J N.presheaf) : (Q ⟶ N) ≃ (P ⟶ N) :=
  Equiv.ofBijective (fun g ↦ f ≫ g) (by
    constructor
    · intro a b h
      exact (existsUnique_moduleHom_of_locallyBijective f hN (f ≫ b)).unique h rfl
    · intro g
      exact (existsUnique_moduleHom_of_locallyBijective f hN g).exists)

/-- The restriction of presheaves of modules to an object. -/
noncomputable abbrev presheafRestriction
    {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :=
  PresheafOfModules.pushforward.{w} (F := Over.forget U) (𝟙 ((Over.forget U).op ⋙ R))

/-- Restriction to an object preserves locally injective morphisms. -/
theorem isLocallyInjective_presheafRestriction_map
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} (U : C) {A B : PresheafOfModules.{w} R} (x : A ⟶ B)
    [PresheafOfModules.IsLocallyInjective J x] :
    PresheafOfModules.IsLocallyInjective (J.over U) ((presheafRestriction R U).map x) :=
  Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U)
    ((PresheafOfModules.toPresheaf R).map x)

/-- Restriction to an object preserves locally surjective morphisms. -/
theorem isLocallySurjective_presheafRestriction_map
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} (U : C) {A B : PresheafOfModules.{w} R} (x : A ⟶ B)
    [PresheafOfModules.IsLocallySurjective J x] :
    PresheafOfModules.IsLocallySurjective (J.over U) ((presheafRestriction R U).map x) :=
  Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U)
    ((PresheafOfModules.toPresheaf R).map x)

/-- Sheaves of modules with locally bijective morphisms from isomorphic presheaves are isomorphic.
-/
noncomputable def isoOfIsLocallyBijective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} {P Q : PresheafOfModules.{w} R.obj}
    {M N : SheafOfModules.{w} R} (f : P ⟶ M.val) (g : Q ⟶ N.val)
    [hfi : PresheafOfModules.IsLocallyInjective J f]
    [hfs : PresheafOfModules.IsLocallySurjective J f]
    [hgi : PresheafOfModules.IsLocallyInjective J g]
    [hgs : PresheafOfModules.IsLocallySurjective J g] (e : P ≅ Q) : M ≅ N := by
  let ef (T : SheafOfModules.{w} R) := moduleHomEquivOfLocallyBijective f T.isSheaf
  let eg (T : SheafOfModules.{w} R) := moduleHomEquivOfLocallyBijective g T.isSheaf
  let a := (ef N).symm (e.hom ≫ g)
  let b := (eg M).symm (e.inv ≫ f)
  have ha : f ≫ a = e.hom ≫ g := (ef N).apply_symm_apply _
  have hb : g ≫ b = e.inv ≫ f := (eg M).apply_symm_apply _
  refine ⟨⟨a⟩, ⟨b⟩, ?_, ?_⟩
  · apply SheafOfModules.hom_ext
    apply (ef M).injective
    change f ≫ (a ≫ b) = f ≫ 𝟙 _
    rw [← Category.assoc, ha, Category.assoc, hb]
    simp
  · apply SheafOfModules.hom_ext
    apply (eg N).injective
    change g ≫ (b ≫ a) = g ≫ 𝟙 _
    rw [← Category.assoc, hb, Category.assoc, ha]
    simp

/-- The set `K × I` as a union of copies of `I`. -/
def typeProdCocone (I K : Type w) :
    Cocone (Discrete.functor (fun _ : K ↦ I)) :=
  Cocone.mk (K × I) (Discrete.natTrans fun j ↦ ↾fun i ↦ (j.as, i))

/-- The set `K × I` is the coproduct of copies of `I`, indexed by `K`. -/
def isColimitTypeProdCocone (I K : Type w) :
    IsColimit (typeProdCocone I K) := by
  refine { desc := fun s ↦ ↾fun p ↦ s.ι.app ⟨p.1⟩ p.2, fac := ?_, uniq := ?_ }
  · intro s j
    ext i
    rfl
  · intro s m hm
    ext p
    exact ConcreteCategory.congr_hom (hm ⟨p.1⟩) p.2

/-- The unit of sheafification is locally injective. -/
theorem isLocallyInjective_sheafificationAdjunction_unit_app
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallyInjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app P) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj))
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O) P,
    PresheafOfModules.IsLocallyInjective, Functor.map_comp]
  infer_instance

/-- The unit of sheafification is locally surjective. -/
theorem isLocallySurjective_sheafificationAdjunction_unit_app
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallySurjective J
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app P) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf O).obj))
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O) P,
    PresheafOfModules.IsLocallySurjective, Functor.map_comp]
  infer_instance

/-- The morphism from a presheaf of modules to its sheafification. -/
noncomputable def tensorSheafificationUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    P ⟶ ((DCAG.SheafOfModules.Tensor.sheafification O).obj P).val where
  app U := ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app P).app U
  naturality {U V} f := by
    ext x
    exact PresheafOfModules.naturality_apply
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app P) f x

/-- The morphism from a presheaf of modules to its sheafification is locally injective. -/
theorem isLocallyInjective_tensorSheafificationUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallyInjective J (tensorSheafificationUnit O P) :=
  isLocallyInjective_sheafificationAdjunction_unit_app O P

/-- The morphism from a presheaf of modules to its sheafification is locally surjective. -/
theorem isLocallySurjective_tensorSheafificationUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O).obj) :
    PresheafOfModules.IsLocallySurjective J (tensorSheafificationUnit O P) :=
  isLocallySurjective_sheafificationAdjunction_unit_app O P

end DCAG.SheafOfModules.TensorLocalProperties
