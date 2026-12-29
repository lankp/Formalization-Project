/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.BaseChangeUnitor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tensoring a fixed sheaf of modules by a module over a base ring

Let `(C, J)` be a site with a terminal object `U₀`, let `O` be a sheaf of commutative rings on
it, let `R` be a commutative ring equipped with a ring homomorphism `α : R → O(U₀)`, and let
`𝓕` be a sheaf of `O`-modules.  This file builds the functor

  `M ↦ 𝓕 ⊗_R M : ModuleCat R ⥤ SheafOfModules O`

and shows that it preserves colimits and carries the free module of rank one back to `𝓕`.  It
is the engine of the second part of [Stacks Project, Tag 073K]: there `𝓕` is a quasi-coherent
module on an algebraic space, `R` is the coordinate ring of an affine base, and the colimit
preservation is what turns a presentation of `M` into a presentation of `𝓕 ⊗_R M`.

The functor is a composite of four functors, each of which is already known to preserve
colimits:

  `constantModulePresheaf R ⋙ changeOfRings (coefficientMap α) ⋙ tensorLeft 𝓕 ⋙ sheafification`

The first sends `M` to the constant presheaf with value `M`; it is left adjoint to evaluation
at the terminal object, which is the only place terminality of `U₀` is used.  The second is
extension of scalars along the morphism of presheaves of rings induced by `α`, which is
[Stacks Project, Tag 01BH] in the affine case and is taken from
`DCAG.PresheafOfModules.ChangeOfRings`.  The third is the sectionwise tensor product with
`𝓕`, and the fourth is sheafification.

## Main definitions

* `DCAG.TensorByBaseModule.constantRingPresheaf`: the constant presheaf of commutative rings
  with value `R`.
* `DCAG.TensorByBaseModule.constantModulePresheaf`: the constant presheaf of `R`-modules, as
  a functor `ModuleCat R ⥤ PresheafOfModules (constantRingPresheaf R)`.
* `DCAG.TensorByBaseModule.ringSheaf`: `O` read as a sheaf of not necessarily commutative
  rings, spelled so that its underlying presheaf is `ringPresheaf O.obj` on the nose.

## Main results

* `DCAG.TensorByBaseModule.constantModulePresheaf_preservesColimitsOfSize`: the constant
  presheaf of modules preserves colimits of size `{w, w}` on any site, with no terminal object
  needed — a cocone of presheaves of modules is colimit as soon as it is so after evaluation at
  every object, and evaluating the constant presheaf returns the diagram one started with.  This
  is what makes `DCAG.TensorByBaseModule.tensorByBaseModuleOfHom`, the form taking a morphism
  of presheaves of rings, preserve colimits on a site with no terminal object.
* `DCAG.TensorByBaseModule.tensorByBaseModule` is additive and preserves colimits of size
  `{w, w}`, where `w` is the universe of the sections.

## Implementation notes

Mathlib's monoidal structure on presheaves of modules lives on
`PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat)` for `O : Cᵒᵖ ⥤ CommRingCat.{u}`, so
it identifies the universe of the module sections with the universe of the ring sections.  The
third factor of the composite is `MonoidalCategory.tensorLeft`, so this file works in a single
universe `w` for both; the `w` of `ModuleCat.{w} R` and the `r` of `O : Sheaf J CommRingCat.{r}`
cannot be kept apart here.

The sheaf of rings indexing the target is `ringSheaf`, which re-spells
`AlgebraicGeometry.SheafOfModules.underlyingRingSheafOfSite` (reusing its sheaf condition, so
there is one proof) with `ringPresheaf O.obj` as its underlying presheaf *syntactically*.  Both
halves of that matter.  Without it the module instances at each object do not synthesize,
because the underlying ring of `(sheafCompose J _).obj O` at an object is reachable only by
unfolding `sheafCompose`; and `PresheafOfModules.sheafification` is applied to the identity of
the underlying presheaf, so if the two spellings differed the identity morphism would have
distinct source and target and its `IsIso` instance — hence the local bijectivity hypotheses of
sheafification — would not be found.

`coefficientRingHom` is `α` followed by restriction along the unique map to `U₀`, taken with
target type `R →+* O(U)` rather than `↑((constantRingPresheaf R).obj U) →+* O(U)`.  The two are
definitionally equal, but only the first makes `Algebra R (O(U))` and therefore the tensor
product `O(U) ⊗_R M` available to instance search.

Additivity of the four factors is assembled from the adjunctions, by
`Adjunction.left_adjoint_additive`, except for `tensorLeft`, which is
`MonoidalPreadditive.whiskerLeft_add` sectionwise.  An
`R`-linear structure on the composite is *not* provided: already at the first factor, the
scalar action of `R` on morphisms of presheaves of modules over `constantRingPresheaf R` needs
`Linear R (ModuleCat ↑((ringPresheaf (constantRingPresheaf R)).obj U))`, and the ring there is
`R` only up to unfolding, so the sectionwise linear structure of `ModuleCat R` does not apply.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct
open DCAG.PresheafOfModules.ChangeOfRings

universe v u w

namespace DCAG.TensorByBaseModule

variable {C : Type u} [Category.{v} C]

/-- The constant presheaf of commutative rings with value `R`. -/
@[sga "4 IV 13.8"]
def constantRingPresheaf (R : Type w) [CommRing R] : Cᵒᵖ ⥤ CommRingCat.{w} :=
  (Functor.const Cᵒᵖ).obj (CommRingCat.of R)

variable (R : Type w) [CommRing R]

/-- Every object of `C` carries `R` itself as its ring of sections of `constantRingPresheaf R`. -/
@[simp]
theorem constantRingPresheaf_obj (X : Cᵒᵖ) :
    (constantRingPresheaf (C := C) R).obj X = CommRingCat.of R :=
  rfl

/-- Every restriction map of `constantRingPresheaf R` is the identity of `R`. -/
@[simp]
theorem constantRingPresheaf_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (constantRingPresheaf (C := C) R).map f = 𝟙 (CommRingCat.of R) :=
  rfl

/-- The constant presheaf of `R`-modules with value `M`: the module of sections over every
object is `M` itself, and every restriction map is the identity.  This is a presheaf of modules
over `constantRingPresheaf R`, whose restriction maps are identities of `R`. -/
def constantModulePresheafObj (M : ModuleCat.{w} R) :
    PMod (constantRingPresheaf (C := C) R) where
  obj _ := M
  map _ := 𝟙 _

/-- The constant presheaf of modules, as a functor into presheaves of modules over the constant
presheaf of rings.  It is left adjoint to evaluation at a terminal object, hence preserves all
colimits; see `constantModulePresheafAdjunction`. -/
def constantModulePresheaf : ModuleCat.{w} R ⥤ PMod (constantRingPresheaf (C := C) R) where
  obj M := constantModulePresheafObj R M
  map φ := { app _ := φ }

/-- The sections of `(constantModulePresheaf R).obj M` over any object are `M`. -/
@[simp]
theorem constantModulePresheaf_obj_obj (M : ModuleCat.{w} R) (X : Cᵒᵖ) :
    ((constantModulePresheaf (C := C) R).obj M).obj X = M :=
  rfl

/-- `constantModulePresheaf R` acts on a morphism by that same morphism over every object. -/
@[simp]
theorem constantModulePresheaf_map_app {M N : ModuleCat.{w} R} (φ : M ⟶ N) (X : Cᵒᵖ) :
    ((constantModulePresheaf (C := C) R).map φ).app X = φ :=
  rfl

/-- **The constant presheaf of modules preserves all colimits**, on any site whatever and with
no terminal object in sight.

A cocone of presheaves of modules is colimit as soon as it is so after evaluation at every
object, by `PresheafOfModules.evaluationJointlyReflectsColimits`; and evaluating
`constantModulePresheaf R` at an object gives back the diagram of `R`-modules one started with,
the sections over every object being that module and every restriction map the identity.  So the
image of a colimit cocone is evaluated at each object to that same colimit cocone.

The side condition of the joint reflection — that restriction of scalars along each restriction
map of `constantRingPresheaf R` preserve the colimits in question — is
`ModuleCat.preservesColimit_restrictScalars`, those restriction maps being identities of `R`. -/
instance constantModulePresheaf_preservesColimitsOfSize :
    PreservesColimitsOfSize.{w, w} (constantModulePresheaf (C := C) R) :=
  ⟨⟨⟨fun hc => ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun _ => hc⟩⟩⟩⟩

section Terminal

variable {U₀ : C} (hU₀ : IsTerminal U₀)

section Site

variable (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})

/-- A sheaf of commutative rings read as a sheaf of not necessarily commutative rings, in the
spelling whose underlying presheaf is `ringPresheaf O.obj` on the nose.  The sheaf condition is
that of `DCAG.SheafOfModules.Tensor.ringSheaf O`, of which this is a
re-spelling and not a second object. -/
abbrev ringSheaf : Sheaf J RingCat.{w} :=
  ⟨ringPresheaf O.obj, (DCAG.SheafOfModules.Tensor.ringSheaf O).property⟩

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Sheafification of presheaves of `O`-modules, which is `PresheafOfModules.sheafification`
applied to the identity of `ringPresheaf O.obj`. -/
def sheafify : PMod O.obj ⥤ SheafOfModules.{w} (ringSheaf J O) :=
  PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)

/-- The constant presheaf of modules is additive: it acts on morphisms by the identity over
every object. -/
instance constantModulePresheaf_additive :
    (constantModulePresheaf (C := C) R).Additive where
  map_add := PresheafOfModules.hom_ext fun _ => rfl

/-- Tensoring presheaves of modules on the left by a fixed one is additive, because it is so
sectionwise. -/
instance tensorLeft_additive (F : PMod O.obj) : (tensorLeft F).Additive where
  map_add {_ _ f g} := PresheafOfModules.hom_ext fun X =>
    letI : CommRing ((ringPresheaf O.obj).obj X) := inferInstanceAs (CommRing (O.obj.obj X))
    MonoidalPreadditive.whiskerLeft_add (X := F.obj X) (f.app X) (g.app X)

/-- Sheafification of presheaves of modules is additive, being left adjoint to the forgetful
functor, which is additive. -/
instance sheafify_additive : (sheafify J O).Additive :=
  have : (SheafOfModules.forget (ringSheaf J O) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)).Additive :=
    { map_add := PresheafOfModules.hom_ext fun _ => rfl }
  (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).left_adjoint_additive

variable (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (α : R →+* O.obj.obj (op U₀))

/-- The constant presheaf of modules sends the free module of rank one to the unit of the
monoidal structure on presheaves of modules over the constant presheaf of rings: both have `R`
as their sections over every object and identities as their restriction maps. -/
def constantModuleUnitIso :
    (constantModulePresheaf (C := C) R).obj (ModuleCat.of R R) ≅
      𝟙_ (PMod (constantRingPresheaf (C := C) R)) :=
  PresheafOfModules.isoMk (fun _ => Iso.refl _)
    (fun {_ _} _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- Extension of scalars sends the unit to the unit: `O(U) ⊗_R R ≅ O(U)`.  This is the
base-change unitor of `DCAG.PresheafOfModules.ChangeOfRings`, applied to the change-of-rings
adjunction. -/
def changeOfRingsUnitIso (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    (changeOfRings θ).obj (𝟙_ (PMod (constantRingPresheaf (C := C) R))) ≅ 𝟙_ (PMod O.obj) :=
  baseChangeUnitor _ (changeOfRingsAdjunction θ)

end Site

end Terminal

section OfHom

/-! ### The construction from a morphism of presheaves of rings

`DCAG.TensorByBaseModule.tensorByBaseModule` takes a terminal object of the site and a ring
homomorphism into its sections, and uses them only to build the morphism of presheaves of rings
`DCAG.TensorByBaseModule.coefficientMap`.  The small étale site of an algebraic space has a
terminal object only when the space is representable, so a consumer on a general algebraic space
cannot supply that data.  The versions below take the morphism of presheaves of rings directly,
and the terminal ones are their values at `coefficientMap`.
-/

variable (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})

/-- The ring homomorphism `R →+* O(U)` carried by a morphism of presheaves of rings
`θ : constantRingPresheaf R ⟶ O`, with `R` as its source type rather than the sections of
`constantRingPresheaf R` over `U`.  The two are definitionally equal; only this spelling lets
instance search find `Algebra R (O(U))`. -/
def coefficientRingHomOfHom (θ : constantRingPresheaf (C := C) R ⟶ O.obj) (X : Cᵒᵖ) :
    R →+* O.obj.obj X :=
  (θ.app X).hom

/-- The sections of `O` over `U` as an `R`-algebra, via `θ`. -/
@[instance_reducible]
def coefficientAlgebraOfHom (θ : constantRingPresheaf (C := C) R ⟶ O.obj) (X : Cᵒᵖ) :
    Algebra R (O.obj.obj X) :=
  (coefficientRingHomOfHom R J O θ X).toAlgebra

/-- **Tensoring `𝓕` by a module over the base ring, at the level of presheaves**, from a
morphism of presheaves of rings.  Over an object `U` it is `M ↦ 𝓕(U) ⊗_{O(U)} (O(U) ⊗_R M)`. -/
def tensorByBaseModulePresheafOfHom (𝓕 : SheafOfModules.{w} (ringSheaf J O))
    (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    ModuleCat.{w} R ⥤ PMod O.obj :=
  constantModulePresheaf (C := C) R ⋙ changeOfRings θ ⋙ tensorLeft 𝓕.val

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- **Tensoring `𝓕` by a module over the base ring**, from a morphism of presheaves of rings:
the presheaf-level tensor product, sheafified. -/
def tensorByBaseModuleOfHom (𝓕 : SheafOfModules.{w} (ringSheaf J O))
    (θ : constantRingPresheaf (C := C) R ⟶ O.obj) :
    ModuleCat.{w} R ⥤ SheafOfModules.{w} (ringSheaf J O) :=
  tensorByBaseModulePresheafOfHom R J O 𝓕 θ ⋙ sheafify J O

variable (𝓕 : SheafOfModules.{w} (ringSheaf J O))
  (θ : constantRingPresheaf (C := C) R ⟶ O.obj)

/-- The presheaf-level tensor functor is additive, each of its three factors being so. -/
instance tensorByBaseModulePresheafOfHom_additive :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).Additive := by
  have h₁ : (restrictScalars θ).Additive :=
    { map_add := PresheafOfModules.hom_ext fun _ => rfl }
  have h₂ : (changeOfRings θ).Additive := (changeOfRingsAdjunction θ).left_adjoint_additive
  dsimp only [tensorByBaseModulePresheafOfHom]
  infer_instance

/-- **`𝓕 ⊗_R (-)` is additive**, in the form taking a morphism of presheaves of rings. -/
instance tensorByBaseModuleOfHom_additive :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).Additive := by
  dsimp only [tensorByBaseModuleOfHom]
  infer_instance

/-- The presheaf-level tensor functor preserves colimits: its first factor is
`constantModulePresheaf R`, which preserves all colimits by
`constantModulePresheaf_preservesColimitsOfSize`, and the other two are a left adjoint and a
functor with Mathlib's sectionwise colimit-preservation instance. -/
instance preservesColimitsOfSize_tensorByBaseModulePresheafOfHom :
    PreservesColimitsOfSize.{w, w} (tensorByBaseModulePresheafOfHom R J O 𝓕 θ) := by
  have h : PreservesColimitsOfSize.{w, w} (changeOfRings θ) :=
    (changeOfRingsAdjunction θ).leftAdjoint_preservesColimits
  dsimp only [tensorByBaseModulePresheafOfHom]
  infer_instance

/-- **`𝓕 ⊗_R (-)` preserves colimits**, sheafification being a left adjoint as well.  Nothing
is assumed: this is unconditional on the site and on the morphism of presheaves of rings. -/
instance preservesColimitsOfSize_tensorByBaseModuleOfHom :
    PreservesColimitsOfSize.{w, w} (tensorByBaseModuleOfHom R J O 𝓕 θ) := by
  have h : PreservesColimitsOfSize.{w, w} (sheafify J O) :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J O).obj)).leftAdjoint_preservesColimits
  dsimp only [tensorByBaseModuleOfHom]
  infer_instance

/-- **The presheaf-level tensor product with the free module of rank one is `𝓕`.** -/
def tensorByBaseModulePresheafOfHomUnitIso :
    (tensorByBaseModulePresheafOfHom R J O 𝓕 θ).obj (ModuleCat.of R R) ≅ 𝓕.val :=
  (tensorLeft 𝓕.val).mapIso
      ((changeOfRings θ).mapIso (constantModuleUnitIso R) ≪≫
        changeOfRingsUnitIso R J O θ) ≪≫
    ρ_ 𝓕.val

/-- **`𝓕 ⊗_R R ≅ 𝓕`**, in the form taking a morphism of presheaves of rings. -/
def tensorByBaseModuleOfHomUnitIso :
    (tensorByBaseModuleOfHom R J O 𝓕 θ).obj (ModuleCat.of R R) ≅ 𝓕 :=
  (sheafify J O).mapIso (tensorByBaseModulePresheafOfHomUnitIso R J O 𝓕 θ) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)).counit).app 𝓕

end OfHom

end DCAG.TensorByBaseModule
