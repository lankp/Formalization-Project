/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/MultiplicationAssociativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The canonical twist multiplication on `Proj S` is associative

Let `S` be a graded ring and `X = Proj S`. For every pair of integers `a`, `b` there is the
canonical multiplication map

`𝒪_X(a) ⊗_{𝒪_X} 𝒪_X(b) ⟶ 𝒪_X(a + b)`

of `DCAG.AlgebraicGeometry.ProjInvertibleLocus.twistMultiplicationMap`. This file proves that
these maps are *associative*, as an equality of morphisms of sheaves of modules out of the
twice-iterated tensor product `(𝒪(a) ⊗ 𝒪(b)) ⊗ 𝒪(c)`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.projStructureRing` and
  `DCAG.AlgebraicGeometry.TwistTensor.monoidalCategoryProj`: the structure sheaf of `Proj S`
  read as a sheaf of rings at the `CategoryTheory.Sheaf.toRingCat` spelling, and the monoidal
  structure of Tag 01CA named at that spelling so that instance search finds it there.
* `DCAG.AlgebraicGeometry.TwistTensor.twist`,
  `DCAG.AlgebraicGeometry.TwistTensor.twistTensorObj` and
  `DCAG.AlgebraicGeometry.TwistTensor.twistMul`: `twistingSheaf`, the tensor product of two
  twists in the tensor-bifunctor spelling, and `twistMultiplicationMap` **retyped** at those.
  Nothing new is defined: the bodies are the existing declarations.
* `DCAG.AlgebraicGeometry.TwistTensor.mulSection`: **the product of two local sections** of
  `𝒪(a)` and `𝒪(b)`, as a local section of `𝒪(a + b)` — the image of their pure tensor under
  the multiplication map.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.mulSection_apply` and
  `DCAG.AlgebraicGeometry.TwistTensor.mulSection_assoc`: the product of two local sections
  multiplies their values at each point, and is associative up to the transport along
  `a + b + c = a + (b + c)`.

## Implementation notes

**The spelling bridge, and how it is crossed.** `twistMultiplicationMap` has source
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf (Proj 𝒮).toRingedSpace`, while the
tensor product whose associator and whiskerings have pure-tensor formulas — and for which an
extensionality principle for a twice-iterated product exists — is
`DCAG.SheafOfModules.Tensor.sheafTensor`, the one underlying
`DCAG.TensorSheafWorld.monoidalCategory`. **The two are definitionally equal**, and the crossing
is made exactly once, in the body of `twistMul`, by `:=`, which tolerates defeq.

**Why the crossing is made there and nowhere else.** `twistMul` is typed with source
`twistTensorObj`, the *bifunctor* spelling, rather than with the notation `⊗`. That is not
cosmetic. The hypothesis of `PresheafOfModules.tensorSheaf_hom_ext₂` is stated in the bifunctor
spelling, so every proof step below matches the goal it produces by delta-reduction alone. Had
`twistMul` been typed at `⊗`, each step would instead have had to unify `⊗` against the bifunctor
value *inside* a term containing an iterated tensor product of sections — and unfolding `⊗` means
unfolding `monoidalCategoryProj`, `DCAG.TensorSheafWorld.monoidalCategory` and
`DCAG.SheafOfModules.Strict.monoidalCategory` in a deep position, where the elaborator exhausts
its recursion depth on the right-hand composite. The same consideration is why
`projStructureRing` is a `def` and not an `abbrev` — it has to be a `DiscrTree` key of its own
for `monoidalCategoryProj` to be found at it — and why `DCAG.SheafOfModules.OnSpace.monoidal`
is *not* used even though its tensor product is the one `twistMultiplicationMap` is stated over:
no twice-iterated extensionality principle exists in that spelling, and transporting one into it
is this same crossing in a deep position.

**The computation is carried out on sections.** The whole arithmetic content is
`mulSection_assoc`, an equality between *sections* in which no composite of morphisms and no
tensor product appears; it is proved pointwise, where a section of `𝒪(d)` over `U` is a dependent
function on the points of `U` (`AlgebraicGeometry.ProjectiveSpectrum.Proj.moduleSections` is a
`Submodule` of a function type), so `twist_section_ext` is a `Subtype.ext`, the two values are
`(s(x) * t(x)) * u(x)` and `s(x) * (t(x) * u(x))` in the homogeneous localization at `x` by
`mulSection_apply`, and `mul_assoc` finishes. `twistMul_assoc` then only has to recognise both
composites as iterated `mulSection`s, which is four applications of the section formulas of
Tag 01CA, in the shape of `DCAG.TensorSheafWorld.mulSheaf_assoc`, the same statement for a
sheaf of graded algebras.

**No `rw` crosses a spelling.** `twistMul_assoc_inv` and `twistMul_assoc_of` are given in term
mode for the reason recorded in `TensorSheafWorldBridge`: a rewrite whose motive spans the two
spellings of the tensor product is not type-correct at `implicit` transparency, and `rw` reports a
missing pattern rather than the cause. `twistMul_assoc_of` instead `subst`s the degree equation,
after which the two `eqToHom`s are identified by proof irrelevance.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO) — the twists of the
  structure sheaf on `Proj S` and the canonical maps between them.
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules.
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU) — the open on which the
  multiplication maps are isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open PresheafOfModules
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### The monoidal structure, named at the spelling the twists use -/

/-- The site of `Proj S`: the open-cover topology on its opens. -/
abbrev projSite : GrothendieckTopology (Opens (ProjectiveSpectrum.top 𝒮)) :=
  Opens.grothendieckTopology (ProjectiveSpectrum.top 𝒮)

/-- The structure sheaf of `Proj S`, read as a sheaf of (not necessarily commutative) rings at
the `CategoryTheory.Sheaf.toRingCat` spelling. This is a `def` rather than an `abbrev` so that
it is a `DiscrTree` key of its own, which is what lets `monoidalCategoryProj` be found by
instance search; see the implementation notes. -/
def projStructureRing : Sheaf (projSite 𝒮) RingCat.{u} :=
  CategoryTheory.Sheaf.toRingCat (projSite 𝒮) (ProjectiveSpectrum.Proj.structureSheaf 𝒮)

/-- The ring presheaf underlying the structure sheaf of `Proj S` is a sheaf. This is the
hypothesis the pure-tensor formulas of Tag 01CA take. -/
theorem isSheaf_structureRingPresheaf :
    Presheaf.IsSheaf (projSite 𝒮)
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
        (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj) :=
  (CategoryTheory.Sheaf.toRingCat (projSite 𝒮)
    (ProjectiveSpectrum.Proj.structureSheaf 𝒮)).property

/-- **The monoidal structure of Tag 01CA on sheaves of modules on `Proj S`**, named at the
`projStructureRing` spelling of the structure sheaf of rings. Its tensor product is the value of
`DCAG.SheafOfModules.Tensor.sheafTensor`, which is definitionally
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` — the source of
`twistMultiplicationMap`. -/
@[instance_reducible]
def monoidalCategoryProj : MonoidalCategory (SheafOfModules.{u} (projStructureRing 𝒮)) :=
  DCAG.TensorSheafWorld.monoidalCategory (ProjectiveSpectrum.Proj.structureSheaf 𝒮)

attribute [local instance] monoidalCategoryProj

/-- The `a`-th twist of the structure sheaf of `Proj S`, ascribed at the ring-sheaf spelling
`monoidalCategoryProj` is registered at. The body is `twistingSheaf`; the ascription is the
whole content. -/
@[ega "II 2.5.10"]
def twist (a : ℤ) : SheafOfModules.{u} (projStructureRing 𝒮) := twistingSheaf 𝒮 a

/-- The tensor product of two twists, written as the value of
`DCAG.SheafOfModules.Tensor.sheafTensor` rather than with the notation `⊗`. This is the
spelling in which `PresheafOfModules.tensorSheaf_hom_ext₂` states its hypothesis, and typing
`twistMul` at it — rather than at `⊗` — is what keeps the two spellings of the tensor product
from meeting inside a large term; see the implementation notes. -/
abbrev twistTensorObj (a b : ℤ) : SheafOfModules.{u} (projStructureRing 𝒮) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor (ProjectiveSpectrum.Proj.structureSheaf 𝒮)).obj
    (twist 𝒮 a)).obj (twist 𝒮 b)

/-- **The canonical multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)`**, retyped so that its source
is `twistTensorObj`, the tensor-bifunctor spelling of the tensor product. The body is
`twistMultiplicationMap`; its own source,
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`, is definitionally equal to that, and
this is the one place the two spellings are identified. -/
def twistMul (a b : ℤ) : twistTensorObj 𝒮 a b ⟶ twist 𝒮 (a + b) :=
  twistMultiplicationMap 𝒮 a b

/-! ### Sections, pointwise -/

/-- **A local section of a twist is determined by its values at the points.** The sections of
`𝒪(d)` over `U` are a `Submodule` of the dependent functions on the points of `U`, so this is
`Subtype.ext` together with `funext`. -/
theorem twist_section_ext {d : ℤ} (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s t : (twist 𝒮 d).val.obj U) (h : ∀ x : U.unop, s.1 x = t.1 x) : s = t :=
  Subtype.ext (funext h)

/-- Transport of the twists along an equality of degrees does not change the value of a section
at a point. -/
theorem eqToHom_twist_val_app_apply {d d' : ℤ} (h : d = d')
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twist 𝒮 d).val.obj U) (x : U.unop) :
    ((eqToHom (congrArg (twist 𝒮) h)).val.app U s).1 x = s.1 x := by
  subst h; rfl

/-- A composite of morphisms of sheaves of modules, on a local section. -/
theorem comp_val_app_apply {A B C : SheafOfModules.{u} (projStructureRing 𝒮)} (f : A ⟶ B)
    (g : B ⟶ C) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : A.val.obj U) :
    (f ≫ g).val.app U s = g.val.app U (f.val.app U s) := rfl

/-! ### The product of two local sections -/

/-- **The product of two local sections of twists**: the image of their pure tensor under the
multiplication map, as a local section of `𝒪(a + b)` over the same open. -/
def mulSection (a b : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 a).val.obj U) (t : (twist 𝒮 b).val.obj U) : (twist 𝒮 (a + b)).val.obj U :=
  (twistMul 𝒮 a b).val.app U
    ((tensorSheafUnit (twist 𝒮 a) (twist 𝒮 b)).app U (s ⊗ₜ t))

/-- **The product of two local sections multiplies their values at each point**, in the
homogeneous localization there. This is `twistMultiplicationMap_tmul`, read at the monoidal
spelling of the tensor product. -/
theorem mulSection_apply (a b : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 a).val.obj U) (t : (twist 𝒮 b).val.obj U) (x : U.unop) :
    (mulSection 𝒮 a b U s t).1 x = s.1 x * t.1 x :=
  twistMultiplicationMap_tmul 𝒮 a b U.unop s t x

/-- **The product of local sections of twists is associative**, modulo the transport along
`a + b + c = a + (b + c)`. Both sides are sections of `𝒪(a + b + c)` over `U`, so this is a
pointwise statement, and pointwise it is `mul_assoc` in the homogeneous localization. -/
theorem mulSection_assoc (a b c : ℤ) (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (p : (twist 𝒮 a).val.obj U) (q : (twist 𝒮 b).val.obj U)
    (r : (twist 𝒮 c).val.obj U) :
    mulSection 𝒮 (a + b) c U (mulSection 𝒮 a b U p q) r =
      (eqToHom (congrArg (twist 𝒮) (add_assoc a b c).symm)).val.app U
        (mulSection 𝒮 a (b + c) U p (mulSection 𝒮 b c U q r)) := by
  refine twist_section_ext 𝒮 U _ _ fun x ↦ ?_
  refine Eq.trans ?_ (eqToHom_twist_val_app_apply 𝒮 (add_assoc a b c).symm U _ x).symm
  simp only [mulSection_apply]
  exact mul_assoc _ _ _

end DCAG.AlgebraicGeometry.TwistTensor

end
