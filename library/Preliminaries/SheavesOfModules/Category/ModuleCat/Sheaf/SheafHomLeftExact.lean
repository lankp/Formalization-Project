/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafHomLeftExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Sheaves.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Left exactness of the internal hom of `O_X`-modules

For a ringed space `(X, O_X)`, with `O_X` a sheaf of commutative rings `Rc`, this file
characterizes the internal hom `SheafHom_{O_X}(F, G)` of two `O_X`-modules and proves that it is
left exact in each variable.

## Main definitions

* `structureSheaf`: the sheaf of rings underlying a sheaf of commutative rings.
* `SheafHom`: an `O_X`-module whose sections over each open `U` are identified with
  `Hom_{O_U}(F|_U, G|_U)`, compatibly with restrictions and with the `O_X`-module structure.
* `SheafHom.IsPrecomp`, `SheafHom.IsPostcomp`: a morphism between internal homs acts on sections
  by precomposition, resp. postcomposition, with a given morphism.

## References

* [Stacks, Tag 01CO](https://stacks.math.columbia.edu/tag/01CO)
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ZeroObject

universe v u

variable {X : TopCat.{v}}

/-- The underlying sheaf of (not-necessarily-commutative) rings of a sheaf of
commutative rings `Rc`, obtained by forgetting commutativity. -/
@[ega "0 4.1.1"]
noncomputable abbrev structureSheaf (Rc : TopCat.Sheaf CommRingCat.{v} X) :
    TopCat.Sheaf RingCat.{v} X :=
  (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj Rc

/-! ### Scalar actions on sections of `O_X`-modules

The section rings of `structureSheaf Rc`, of `Rc` itself and of their restrictions to the slice
site `Over U` are the same rings written in different ways; the instances below transport the
module structures on sections between them. -/

/-- Sections of the restriction `M|_U` over an object `W` of the slice site `Over U` form a module
over the sections of `R` on `W.left`: the structure sheaf of the slice site is the pushforward of
`R` along `Over.forget U`, so the two scalar rings are the same ring. -/
noncomputable instance moduleSliceSections {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M : SheafOfModules.{v} R} {U : C}
    {W : (Over U)ᵒᵖ} : Module (R.obj.obj (op W.unop.left)) ((M.over U).val.obj W) :=
  inferInstanceAs (Module ((R.over U).obj.obj W) ((M.over U).val.obj W))

/-- `moduleSliceSections` for a slice object presented as `Over.mk f`. -/
noncomputable instance moduleSliceSectionsMk {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M : SheafOfModules.{v} R} {U V : C}
    {f : V ⟶ U} : Module (R.obj.obj (op V)) ((M.over U).val.obj (op (Over.mk f))) :=
  inferInstanceAs (Module ((R.over U).obj.obj (op (Over.mk f))) _)

/-- Sections over `U` of a sheaf of modules over a sheaf of rings obtained by forgetting
commutativity form a module over the commutative section ring `Rc.obj.obj U`, which is the same
ring as the `RingCat`-valued one. -/
noncomputable instance moduleCommSections {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
    {Rc : Sheaf J CommRingCat.{v}}
    {M : SheafOfModules.{v} ((sheafCompose J (forget₂ CommRingCat.{v} RingCat.{v})).obj Rc)}
    {U : Cᵒᵖ} : Module (Rc.obj.obj U) (M.val.obj U) :=
  inferInstanceAs
    (Module (((sheafCompose J (forget₂ CommRingCat.{v} RingCat.{v})).obj Rc).obj.obj U) _)

/-- `moduleCommSections` for the structure sheaf of a topological space. -/
noncomputable instance moduleCommSectionsTop {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : (Opens X)ᵒᵖ} :
    Module (Rc.obj.obj U) (M.val.obj U) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj U) (M.val.obj U))

/-- Sections of `M|_U` over an object `W` of the slice site form a module over the sections of the
slice-site *commutative* structure sheaf `Rc.over U` at `W`. -/
noncomputable instance moduleCommSliceSheafSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} {W : (Over U)ᵒᵖ} :
    Module ((Rc.over U).obj.obj W) ((M.over U).val.obj W) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj W) ((M.over U).val.obj W))

/-- `moduleCommSliceSheafSections` for a slice object presented as `Over.mk f`. -/
noncomputable instance moduleCommSliceSectionsMk {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U V : Opens X} {f : V ⟶ U} :
    Module (Rc.obj.obj (op V)) ((M.over U).val.obj (op (Over.mk f))) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj (op (Over.mk f))) _)

/-- The slice-site structure sheaf at the terminal object `Over.mk (𝟙 U)` of `Over U` acts on the
plain sections over `U`: both are the section ring of `Rc` on `U`. -/
noncomputable instance moduleSliceUnitSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} :
    Module ((Rc.over U).obj.obj (op (Over.mk (𝟙 U)))) (M.val.obj (op U)) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj (op U)) _)

/-- Restriction of scalars does not change the underlying module, so the action of the *target*
ring survives it. -/
noncomputable instance moduleRestrictScalarsTarget {R S : RingCat.{v}} {f : R ⟶ S}
    {N : ModuleCat.{v} S} : Module S ((ModuleCat.restrictScalars (RingCat.Hom.hom f)).obj N) :=
  inferInstanceAs (Module S N)

/-- `moduleRestrictScalarsTarget` with the scalar ring in the commutative spelling. -/
noncomputable instance moduleRestrictScalarsTargetComm {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {U V : (Opens X)ᵒᵖ} {f : (structureSheaf Rc).obj.obj U ⟶ (structureSheaf Rc).obj.obj V}
    {N : ModuleCat.{v} ((structureSheaf Rc).obj.obj V)} :
    Module (Rc.obj.obj V) ((ModuleCat.restrictScalars (RingCat.Hom.hom f)).obj N) :=
  inferInstanceAs (Module ((structureSheaf Rc).obj.obj V) N)

/-- The identity ring maps of the two spellings of a section ring compose to the identity. -/
instance ringHomCompTripleStructureSheaf {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {U : (Opens X)ᵒᵖ} :
    RingHomCompTriple (RingHom.id ((structureSheaf Rc).obj.obj U)) (RingHom.id (Rc.obj.obj U))
      (RingHom.id (Rc.obj.obj U)) :=
  ⟨rfl⟩

/-- `ringHomCompTripleStructureSheaf` on the slice site: the identity ring maps of the two
spellings of a slice-site section ring compose to the identity. -/
instance ringHomCompTripleSliceForget {Rc : TopCat.Sheaf CommRingCat.{v} X} {U : Opens X}
    {V : (Over U)ᵒᵖ} :
    RingHomCompTriple (RingHom.id (((structureSheaf Rc).over U).obj.obj V))
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V))
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V)) :=
  ⟨rfl⟩

/-- `ringHomCompTripleSliceForget` in the other order. -/
instance ringHomCompTripleSliceForget' {Rc : TopCat.Sheaf CommRingCat.{v} X} {U : Opens X}
    {V : (Over U)ᵒᵖ} :
    RingHomCompTriple
      (RingHom.id (((sheafCompose ((Opens.grothendieckTopology (X : Type v)).over U)
        (forget₂ CommRingCat.{v} RingCat.{v})).obj (Rc.over U)).obj.obj V))
      (RingHom.id (((structureSheaf Rc).over U).obj.obj V))
      (RingHom.id (((structureSheaf Rc).over U).obj.obj V)) :=
  ⟨rfl⟩

/-- Sections of the restriction `M|_U` over an object `W` of the slice site form a module over the
commutative section ring of `Rc` on `W.left`. -/
noncomputable instance moduleCommSliceSections {Rc : TopCat.Sheaf CommRingCat.{v} X}
    {M : SheafOfModules.{v} (structureSheaf Rc)} {U : Opens X} {W : (Over U)ᵒᵖ} :
    Module (Rc.obj.obj (op W.unop.left)) ((M.over U).val.obj W) :=
  inferInstanceAs (Module (((structureSheaf Rc).over U).obj.obj W) ((M.over U).val.obj W))

variable (Rc : TopCat.Sheaf CommRingCat.{v} X)

/-- `SheafHom Rc F G` packages the internal hom `SheafHom_{O_X}(F, G)` of two
`O_X`-modules `F`, `G`: an honest `O_X`-module `obj`, an additive identification of
its sections over each open `U` with `Hom_{O_U}(F|_U, G|_U) = (F.over U ⟶ G.over U)`,
together with two naturality axioms making the identification respect the obvious
restriction maps (`restrict_natural`) and the `O_X`-module structure (`smul_natural`).

The component of a morphism `m : F.over U ⟶ G.over U` at an open `W ≤ U` is the
module map `m.val.app (op (Over.mk (homOfLE hWU))) : F.val.obj (op W) ⟶ G.val.obj (op W)`
(definitionally, since the site of `R.over U` is the over-category `Over U`). -/
@[sga "4 IV 12.2"]
structure SheafHom (F G : SheafOfModules.{v} (structureSheaf Rc)) where
  /-- The internal hom as an honest object of `SheafOfModules R`. -/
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

/-- A morphism `m : H.obj ⟶ H'.obj` of `O_X`-modules is the precomposition map
`β*` induced by `β : F₁ ⟶ F` (contravariant functoriality in the first argument) iff,
under the section identifications, it acts on sections over every open `U` by
precomposition with `β|_U`. -/
def IsPrecomp {F₁ F G : SheafOfModules.{v} (structureSheaf Rc)} (β : F₁ ⟶ F)
    (H : SheafHom Rc F G) (H' : SheafHom Rc F₁ G) (m : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (s : H.obj.val.obj (op U)),
    H'.sectionsEquiv U (m.val.app (op U) s) = (β.over U) ≫ (H.sectionsEquiv U s)

/-- A morphism `m : H.obj ⟶ H'.obj` of `O_X`-modules is the postcomposition map
`u_*` induced by `u : G ⟶ G₁` (covariant functoriality in the second argument) iff,
under the section identifications, it acts on sections over every open `U` by
postcomposition with `u|_U`. -/
def IsPostcomp {F G G₁ : SheafOfModules.{v} (structureSheaf Rc)} (u : G ⟶ G₁)
    (H : SheafHom Rc F G) (H' : SheafHom Rc F G₁) (m : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (s : H.obj.val.obj (op U)),
    H'.sectionsEquiv U (m.val.app (op U) s) = (H.sectionsEquiv U s) ≫ (u.over U)

end SheafHom
