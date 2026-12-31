/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomLeftExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The internal Hom of two modules

## Main definitions

* `structureSheaf`: the sheaf of rings of a sheaf of commutative rings.
* `SheafHom`: an internal Hom of the modules `F` and `G`: a module whose sections over `U` are the
  morphisms of the restrictions of `F` and `G` to `U`, compatibly with restriction and scalars.
* `SheafHom.IsPrecomp`: the morphism `m` of internal Homs is composition with a morphism `F₁ ⟶ F`.
* `SheafHom.IsPostcomp`: the morphism `m` of internal Homs is composition with a morphism `G ⟶ G₁`.

## References

* [Stacks Project, Tag 01CM](https://stacks.math.columbia.edu/tag/01CM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject

universe v u

variable {X : TopCat.{v}}

/-- The sheaf of rings of a sheaf of commutative rings. -/
@[ega "0 4.1.1"]
noncomputable abbrev structureSheaf (Rc : TopCat.Sheaf CommRingCat.{v} X) :
    TopCat.Sheaf RingCat.{v} X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj Rc

/-! ### Scalar actions on sections of `O_X`-modules

The section rings of `structureSheaf Rc`, of `Rc` itself and of their restrictions to the slice
site `Over U` are the same rings written in different ways; the instances below transport the
module structures on sections between them. -/

/-- Sections of the restriction of `M` to `U` over `W` form a module over `R(W)`. -/
noncomputable instance moduleSliceSections {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M : SheafOfModules.{v} R} {U : C}
    {W : (Over U)ᵒᵖ} : Module (R.obj.obj (op W.unop.left)) ((M.over U).val.obj W) :=
  inferInstanceAs (Module ((R.over U).obj.obj W) ((M.over U).val.obj W))

/-- Sections of the restriction of `M` to `U` over `V` form a module over `R(V)`. -/
noncomputable instance moduleSliceSectionsMk {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M : SheafOfModules.{v} R} {U V : C}
    {f : V ⟶ U} : Module (R.obj.obj (op V)) ((M.over U).val.obj (op (Over.mk f))) :=
  inferInstanceAs (Module ((R.over U).obj.obj (op (Over.mk f))) _)

/-- Sections of `M` form a module over those of the sheaf of commutative rings. -/
noncomputable instance moduleCommSections {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
    {Rc : Sheaf J CommRingCat.{v}}
    {M : SheafOfModules.{v} ((sheafCompose J (forget₂ CommRingCat.{v} RingCat.{v})).obj Rc)}
    {U : Cᵒᵖ} : Module (Rc.obj.obj U) (M.val.obj U) :=
  inferInstanceAs
    (Module (((sheafCompose J (forget₂ CommRingCat.{v} RingCat.{v})).obj Rc).obj.obj U) _)

/-- The statement of `moduleCommSections` for `structureSheaf`. -/
noncomputable instance moduleCommSectionsTop {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : (Opens X)ᵒᵖ} :
    Module (Rc.obj.obj U) (M.val.obj U) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj U) (M.val.obj U))

/-- Sections of the restriction of `M` to `U` form a module over those of the restricted sheaf of
commutative rings. -/
noncomputable instance moduleCommSliceSheafSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} {W : (Over U)ᵒᵖ} :
    Module ((Rc.over U).obj.obj W) ((M.over U).val.obj W) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj W) ((M.over U).val.obj W))

/-- Sections of the restriction of `M` to `U` over `V` form a module over the commutative ring
`R(V)`. -/
noncomputable instance moduleCommSliceSectionsMk {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U V : Opens X} {f : V ⟶ U} :
    Module (Rc.obj.obj (op V)) ((M.over U).val.obj (op (Over.mk f))) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj (op (Over.mk f))) _)

/-- Sections of `M` over `U` form a module over those of the restricted sheaf of commutative rings
over `U`. -/
noncomputable instance moduleSliceUnitSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} :
    Module ((Rc.over U).obj.obj (op (Over.mk (𝟙 U)))) (M.val.obj (op U)) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj (op U)) _)

/-- A module with scalars restricted along `R → S` is still an `S`-module. -/
noncomputable instance moduleRestrictScalarsTarget {R S : RingCat.{v}} {f : R ⟶ S}
    {N : ModuleCat.{v} S} : Module S ((ModuleCat.restrictScalars (RingCat.Hom.hom f)).obj N) :=
  inferInstanceAs (Module S N)

/-- The statement of `moduleRestrictScalarsTarget` for the sections of a sheaf of commutative rings.
-/
noncomputable instance moduleRestrictScalarsTargetComm {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {U V : (Opens X)ᵒᵖ} {f : (structureSheaf Rc).obj.obj U ⟶ (structureSheaf Rc).obj.obj V}
    {N : ModuleCat.{v} ((structureSheaf Rc).obj.obj V)} :
    Module (Rc.obj.obj V) ((ModuleCat.restrictScalars (RingCat.Hom.hom f)).obj N) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj V) N)

/-- The identities of the ring of sections, as a ring and as a commutative ring, compose to the
identity. -/
instance ringHomCompTripleStructureSheaf {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {U : (Opens X)ᵒᵖ} :
    RingHomCompTriple (RingHom.id ((structureSheaf Rc).obj.obj U)) (RingHom.id (Rc.obj.obj U))
      (RingHom.id (Rc.obj.obj U)) :=
  ⟨rfl⟩

/-- The statement of `ringHomCompTripleStructureSheaf` for the restriction to `U`. -/
instance ringHomCompTripleSliceForget {Rc : TopCat.Sheaf CommRingCat.{v} X} {U : Opens X}
    {V : (Over U)ᵒᵖ} :
    RingHomCompTriple (RingHom.id (((structureSheaf Rc).over U).obj.obj V))
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V))
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V)) :=
  ⟨rfl⟩

/-- The statement of `ringHomCompTripleSliceForget` in the other order. -/
instance ringHomCompTripleSliceForget' {Rc : TopCat.Sheaf CommRingCat.{v} X} {U : Opens X}
    {V : (Over U)ᵒᵖ} :
    RingHomCompTriple
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V))
      (RingHom.id (((structureSheaf Rc).over U).obj.obj V))
      (RingHom.id (((structureSheaf Rc).over U).obj.obj V)) :=
  ⟨rfl⟩

/-- Sections of the restriction of `M` to `U` over `W` form a module over the commutative ring
`R(W)`. -/
noncomputable instance moduleCommSliceSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} {W : (Over U)ᵒᵖ} :
    Module (Rc.obj.obj (op W.unop.left)) ((M.over U).val.obj W) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj W) ((M.over U).val.obj W))

variable (Rc : TopCat.Sheaf CommRingCat.{v} X)

/-- An internal Hom of the modules `F` and `G`: a module whose sections over `U` are the morphisms
of the restrictions of `F` and `G` to `U`, compatibly with restriction and scalars. -/
@[sga "4 IV 12.2"]
structure SheafHom (F G : SheafOfModules.{v} (structureSheaf Rc)) where
  /-- The sheaf of modules. -/
  obj : SheafOfModules.{v} (structureSheaf Rc)
  /-- Sections of `obj` over `U` are `Hom_{O_U}(F|_U, G|_U)` (additive identification). -/
  sectionsEquiv : ∀ U : Opens X, (obj.val.obj (op U)) ≃+ (F.over U ⟶ G.over U)
  /-- Naturality with restriction maps: restricting a section of `obj` from `U` to
  `V ≤ U` corresponds to restricting the associated `O_U`-module homomorphism, read
  off componentwise at every `W ≤ V`. -/
  restrict_natural : ∀ {U V : Opens X} (hVU : V ≤ U) (s : obj.val.obj (op U))
      {W : Opens X} (hWV : W ≤ V) (x : F.val.obj (op W)),
      (sectionsEquiv U s).val.app (op (Over.mk (homOfLE (le_trans hWV hVU)))) x =
        (sectionsEquiv V (obj.val.map (homOfLE hVU).op s)).val.app
          (op (Over.mk (homOfLE hWV))) x
  /-- Compatibility with the `O_X`-module structure: the action of `r ∈ O_X(U)` on a
  section corresponds, on each component `W ≤ U`, to scalar multiplication by `r|_W`
  on `G(W)`. -/
  smul_natural : ∀ (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U))
      (s : obj.val.obj (op U)) {W : Opens X} (hWU : W ≤ U) (x : F.val.obj (op W)),
      (sectionsEquiv U (r • s)).val.app (op (Over.mk (homOfLE hWU))) x =
        ((structureSheaf Rc).obj.map (homOfLE hWU).op r) •
          ((sectionsEquiv U s).val.app (op (Over.mk (homOfLE hWU))) x)

namespace SheafHom

/-- The morphism `m` of internal Homs is composition with a morphism `F₁ ⟶ F`. -/
def IsPrecomp {F₁ F G : SheafOfModules.{v} (structureSheaf Rc)} (β : F₁ ⟶ F)
    (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G) (m : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (s : H.obj.val.obj (op U)),
    H'.sectionsEquiv U (m.val.app (op U) s) = (β.over U) ≫ (H.sectionsEquiv U s)

/-- The morphism `m` of internal Homs is composition with a morphism `G ⟶ G₁`. -/
def IsPostcomp {F G G₁ : SheafOfModules.{v} (structureSheaf Rc)} (u : G ⟶ G₁)
    (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁) (m : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (s : H.obj.val.obj (op U)),
    H'.sectionsEquiv U (m.val.app (op U) s) = (H.sectionsEquiv U s) ≫ (u.over U)

end SheafHom
