/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorByBaseModuleLinearIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModule

/-!
# `𝓕 ⊗_R (-)` as an `R`-linear functor, and gluing a comparison into it

Let `(C, J)` be a site with a terminal object `U₀`, let `O` be a sheaf of commutative rings on
it, let `R` be a commutative ring with a ring homomorphism `α : R → O(U₀)` and let `𝓕` be a
sheaf of `O`-modules.  `DCAG.TensorByBaseModule.tensorByBaseModule` is the functor
`M ↦ 𝓕 ⊗_R M : ModuleCat R ⥤ SheafOfModules O`, built as the sheafification of the presheaf
`U ↦ 𝓕(U) ⊗_{O(U)} (O(U) ⊗_R M)`.  This file supplies the two things a consumer of that functor
needs and which its own file declines to provide.

**It is `R`-linear.**  The scalar action of `R` on morphisms of sheaves of `O`-modules is
multiplication by the image of the scalar in `O(U₀)`, which is the `R`-linear structure
`DCAG.SheafOfModules.linearOfTerminalSection` of
`library/Preliminaries/ModulesOnSites/Sheaf/BaseRingLinear.lean`; and the functor carries
`r • φ` to `r • 𝓕 ⊗ φ`.  This is what an `R`-linear dévissage along
`DCAG.FlatDevissage.isIso_tensorComparisonUniv_app_of_flat` asks of the functor, and the
implementation notes of
`library/Preliminaries/ModulesOnSites/Sheaf/TensorByBaseModule.lean` record it as absent:
"An `R`-linear structure on the composite is *not* provided".  The obstruction recorded there —
that the action of `R` on morphisms of presheaves of modules over the *constant* presheaf of
rings is not reachable by instance search — is avoided by not asking for it: linearity is proved
directly, from the single identity `r • φ = φ ≫ (r • 𝟙)` in `ModuleCat R` and the fact that each
of the three presheaf-level factors carries multiplication by a scalar to multiplication by its
image (`DCAG.TensorByBaseModule.presheafMult`).

**A locally bijective comparison into a sheaf of modules identifies that sheaf with
`𝓕 ⊗_R M`.**  `DCAG.TensorByBaseModule.tensorByBaseModuleIso` turns a morphism of presheaves
of `O`-modules `Φ : 𝓕 ⊗_{O} (O ⊗_R M) ⟶ G.val` whose underlying morphism of presheaves of
abelian groups is locally bijective into an isomorphism
`(tensorByBaseModule R hU₀ J O 𝓕 α).obj M ≅ G`, and
`DCAG.TensorByBaseModule.tensorByBaseModuleIsoOfBijectiveApp` reduces local bijectivity to
bijectivity of `Φ` on the sections over a family of objects whose arrows generate covering
sieves — the affine objects of a site of charts, say.  This is the gluing step of the second
part of [Stacks Project, Tag 073K]: `g'_*ℱ' = ℱ ⊗_A B` is checked over affine charts and glued.

## Main definitions

* `DCAG.Presheaf.isLocallyInjective_of_injective_app` and
  `DCAG.Presheaf.isLocallySurjective_of_surjective_app`: a morphism of presheaves of abelian
  groups which is injective (resp. surjective) on the sections over the objects of a family
  whose arrows generate covering sieves is locally injective (resp. locally surjective).

## Implementation notes

*Why linearity is proved through `r • 𝟙` and not through `r • φ` directly.*  The three factors
of `tensorByBaseModulePresheaf` are the constant presheaf of modules, extension of scalars along
`DCAG.TensorByBaseModule.coefficientMap` and the sectionwise tensor product with `𝓕`.  For the
middle factor the identity `(1 ⊗ (r • x)) = α(r) • (1 ⊗ x)` is a statement about a *single* pure
tensor and is reached through the change-of-rings hom-set bijection
`DCAG.PresheafOfModules.ChangeOfRings.homEquivCore`, which turns an equality of morphisms out
of `O ⊗_R M` into an equality on the elements `1 ⊗ x`; at `r • φ` for a general `φ` the same
computation needs an induction over the tensor product, and there the module instances on
`DCAG.PresheafOfModules.ChangeOfRings.cofObj` are no longer determined by unification — the
goal is not type-correct at `implicit` transparency after the induction and `rw` refuses it.
Factoring `r • φ = φ ≫ (r • 𝟙)` first removes the general `φ` from the computation.

*The scalar is introduced as a `let`, not a `have`.*  The ring of sections of
`DCAG.TensorByBaseModule.constantRingPresheaf R` over an object is `R` itself, but not
syntactically, and the tensor products of the change of rings are formed over the first
spelling.  A scalar of the second spelling is therefore reintroduced at the first; with `have`
the reintroduction is opaque and the definitional checks below fail, so `let` is used.

*Sheafification is applied to `presheafMult` through the adjunction, not computed.*  The
sheafification of a presheaf of modules has no description on sections, so
`DCAG.TensorByBaseModule.sheafify_map_presheafMult` is proved by transposing both sides along
`PresheafOfModules.sheafificationAdjunction`: the transpose of the sheafified multiplication is
the multiplication followed by the unit, by naturality of the unit, and the transpose of the
multiplication on the sheafification is the unit followed by the multiplication, which is the
same morphism because multiplication by a section over the terminal object is central.

*The gluing is stated for the comparison, not for an abstract isomorphism.*  An isomorphism of
the sections over each object of a covering family cannot be glued: the gluing is the assertion
that one morphism of presheaves is locally bijective, and a family of unrelated isomorphisms
carries no compatibility.  What the statements below ask for is therefore bijectivity of a given
`Φ` over the objects of the family, which is exactly what a canonical comparison provides.

No declaration here carries a `stacks` tag: this is the linear and the gluing input to the
second part of Tag 073K rather than an assertion of any tag.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory TensorProduct
open DCAG.PresheafOfModules.ChangeOfRings

universe v u w

namespace DCAG.Presheaf

variable {C : Type u} [Category.{v} C]

section LocalBijectivity

variable (J : GrothendieckTopology C) {F G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ G)
  (P : C → Prop)
  (hcov : ∀ X : C, Sieve.generate (fun {W : C} (_ : W ⟶ X) => P W) ∈ J X)

include hcov

/-- **A morphism of presheaves of abelian groups injective on the sections over a family of
objects whose arrows generate covering sieves is locally injective.** -/
theorem isLocallyInjective_of_injective_app
    (hinj : ∀ W : C, P W → Function.Injective (φ.app (op W))) :
    Presheaf.IsLocallyInjective J φ where
  equalizerSieve_mem {X} x y h := by
    refine J.superset_covering ?_ (hcov X.unop)
    rintro Z g ⟨W, i, f, hW, rfl⟩
    change F.map (i ≫ f).op x = F.map (i ≫ f).op y
    rw [op_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine congrArg (F.map i.op) (hinj W hW ?_)
    rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply φ, h]

/-- **A morphism of presheaves of abelian groups surjective on the sections over a family of
objects whose arrows generate covering sieves is locally surjective.** -/
theorem isLocallySurjective_of_surjective_app
    (hsurj : ∀ W : C, P W → Function.Surjective (φ.app (op W))) :
    Presheaf.IsLocallySurjective J φ where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (hcov U)
    rintro Z g ⟨W, i, f, hW, rfl⟩
    obtain ⟨t, ht⟩ := hsurj W hW (G.map f.op s)
    refine ⟨F.map i.op t, ?_⟩
    rw [NatTrans.naturality_apply φ, ht, op_comp, G.map_comp, ConcreteCategory.comp_apply]

end LocalBijectivity

end DCAG.Presheaf

namespace DCAG.TensorByBaseModule

open DCAG.Presheaf (isLocallyInjective_of_injective_app isLocallySurjective_of_surjective_app)

variable {C : Type u} [Category.{v} C]

section Site

variable (R : Type w) [CommRing R] {U₀ : C} (hU₀ : IsTerminal U₀)
  (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (O : Sheaf J CommRingCat.{w})
  (𝓕 : SheafOfModules.{w} (ringSheaf J O)) (α : R →+* O.obj.obj (op U₀))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The rings of sections of `ringSheaf J O` are commutative (instance search no longer sees
through the composite with `forget₂`). -/
local instance commRingRingSheafObj (X : Cᵒᵖ) : CommRing ((ringSheaf J O).obj.obj X) :=
  inferInstanceAs (CommRing (O.obj.obj X))

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The rings of sections of `ringSheaf J O` are commutative, in unbundled form. -/
local instance isMulCommutativeRingSheafObj (X : Cᵒᵖ) :
    IsMulCommutative ((ringSheaf J O).obj.obj X) :=
  inferInstanceAs (IsMulCommutative (O.obj.obj X))

end Site

end DCAG.TensorByBaseModule

end
