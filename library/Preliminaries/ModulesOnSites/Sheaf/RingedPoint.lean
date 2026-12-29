/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.PUnit
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The ringed point of a point of a ringed topos

Let `(Sh(C), O)` be a ringed topos and let `p` be a point of `Sh(C)`, that is a morphism of
topoi `p : Sh(pt) → Sh(C)`, given by the stalk functor `p⁻¹` and the skyscraper functor `p_*`.
The *ringed point* over `p` is the ringed topos `(Sh(pt), O_p)` with `O_p = p⁻¹O`, together
with the morphism of ringed topoi `(p, p♯) : (Sh(pt), O_p) ⟶ (Sh(C), O)` whose structure map
is the identity of `p⁻¹O` in its inverse-image form. The modules over `O_p` are the modules on
the point.

The site `pt` has one object, one morphism and the trivial topology, so that `Sh(pt) = Sets`;
`PointSite` is that site, with the universes of its objects and morphisms free, and
`pointSiteSheafEquiv` is the equivalence with `Type w`.

## Main definitions

* `DCAG.Sheaves.RingedPoint.presheafRestrictScalarsCompIsoId`,
  `sheafRestrictScalarsCompIsoId`, `restrictScalarsEquivalenceOfIso`: restriction of scalars
  along an isomorphism of sheaves of rings is an equivalence of the categories of modules.

## References

* [Stacks Project, Section 18.37, the situation preceding Tag
  05V8](https://stacks.math.columbia.edu/tag/05V8)
* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Sheaves.RingedPoint

universe v u w vₚ uₚ

/-- The category structure on `ULift (Discrete PUnit)` underlying the site of the point. -/
instance pointSiteInnerCategory :
    Category.{0, uₚ} (ULift.{uₚ} (Discrete PUnit.{1})) :=
  uliftCategory (Discrete PUnit.{1})

/-- For the trivial topology, every functor between the value categories composes with sheaves. -/
instance hasSheafComposeBot {T : Type u} [Category.{v} T] {A : Type*} [Category A]
    {B : Type*} [Category B] (F : A ⥤ B) :
    (⊥ : GrothendieckTopology T).HasSheafCompose F :=
  ⟨fun _ _ ↦ Presheaf.isSheaf_bot _⟩

open AlgebraicGeometry DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPushforward

variable (X : RingedTopos.{v, u, w})
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
/-! ## Restriction of scalars along an isomorphism of sheaves of rings

Restricting along `α : R ⟶ S` and then along a section `β : S ⟶ R` of it is naturally the
identity. Consequently restriction along an isomorphism of sheaves of rings is an equivalence
of the categories of modules, with restriction along the inverse as its quasi-inverse.
-/

/-- Restricting a presheaf of `S`-modules along `α : R ⟶ S` and then along a section `β : S ⟶ R` of
`α` returns it, naturally. -/
def presheafRestrictScalarsCompIsoId {T : Type u} [Category.{v} T]
    {R S : Tᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S) (β : S ⟶ R) (h : β ≫ α = 𝟙 S) :
    PresheafOfModules.restrictScalars.{w} α ⋙ PresheafOfModules.restrictScalars.{w} β ≅
      𝟭 (PresheafOfModules.{w} S) := by
  let objectIso (M : PresheafOfModules.{w} S) (Z : Tᵒᵖ) :
      (((PresheafOfModules.restrictScalars.{w} α ⋙
        PresheafOfModules.restrictScalars.{w} β).obj M).obj Z) ≅ M.obj Z := by
    let a := (β.app Z).hom
    let b := (α.app Z).hom
    have hba : b.comp a = RingHom.id (S.obj Z) := by
      simpa using congrArg (fun z ↦ (z.app Z).hom) h
    exact (ModuleCat.restrictScalarsComp'App a b (b.comp a) rfl (M.obj Z)).symm ≪≫
      ModuleCat.restrictScalarsId'App (b.comp a) hba (M.obj Z)
  let iso (M : PresheafOfModules.{w} S) :
      ((PresheafOfModules.restrictScalars.{w} α ⋙
        PresheafOfModules.restrictScalars.{w} β).obj M) ≅ M := by
    let hom :
        ((PresheafOfModules.restrictScalars.{w} α ⋙
          PresheafOfModules.restrictScalars.{w} β).obj M) ⟶ M :=
      PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).hom) (by intro Z Z' g; ext x; rfl)
    let inv : M ⟶
        (PresheafOfModules.restrictScalars.{w} α ⋙
          PresheafOfModules.restrictScalars.{w} β).obj M :=
      PresheafOfModules.Hom.mk (fun Z ↦ (objectIso M Z).inv) (by intro Z Z' g; ext x; rfl)
    refine ⟨hom, inv, ?_, ?_⟩ <;> ext <;> simp [hom, inv, objectIso]
  exact NatIso.ofComponents iso fun _ ↦ by ext; rfl

/-- Restricting a sheaf of `S`-modules along `α : R ⟶ S` and then along a section `β : S ⟶ R` of
`α` returns it, naturally. -/
def sheafRestrictScalarsCompIsoId {T : Type u} [Category.{v} T] {J : GrothendieckTopology T}
    {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) (β : S ⟶ R) (h : β ≫ α = 𝟙 S) :
    SheafOfModules.restrictScalars.{w} α ⋙ SheafOfModules.restrictScalars.{w} β ≅
      𝟭 (SheafOfModules.{w} S) := by
  let e := presheafRestrictScalarsCompIsoId α.hom β.hom (congrArg (fun q : S ⟶ S ↦ q.hom) h)
  refine NatIso.ofComponents (fun M ↦ ⟨⟨(e.app M.val).hom⟩, ⟨(e.app M.val).inv⟩,
    SheafOfModules.hom_ext (e.app M.val).hom_inv_id,
    SheafOfModules.hom_ext (e.app M.val).inv_hom_id⟩) fun φ ↦ ?_
  ext Z x
  exact congrArg (fun g ↦ g.app Z x) (e.hom.naturality φ.val)

/-- Restriction of scalars along an isomorphism of sheaves of rings is an equivalence of the
categories of sheaves of modules. -/
def restrictScalarsEquivalenceOfIso {T : Type u} [Category.{v} T]
    {J : GrothendieckTopology T} {R S : Sheaf J RingCat.{w}} (e : R ≅ S) :
    SheafOfModules.{w} R ≌ SheafOfModules.{w} S := by
  refine ⟨SheafOfModules.restrictScalars e.inv, SheafOfModules.restrictScalars e.hom,
    (sheafRestrictScalarsCompIsoId e.inv e.hom (by simp)).symm,
    sheafRestrictScalarsCompIsoId e.hom e.inv (by simp), ?_⟩
  intro M
  ext
  simp [sheafRestrictScalarsCompIsoId, presheafRestrictScalarsCompIsoId,
    ModuleCat.restrictScalarsComp'App, ModuleCat.restrictScalarsId'App]
  rfl

end DCAG.Sheaves.RingedPoint
