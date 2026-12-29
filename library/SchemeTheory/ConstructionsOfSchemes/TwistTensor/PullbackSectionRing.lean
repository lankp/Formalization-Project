/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/PullbackSectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Ring
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.PullbackMultiplication

/-!
# The graded section ring of the pulled-back twists of `Proj S`

Let `S` be a graded ring, `f : X ⟶ Proj S` a morphism of ringed spaces and `d` a natural number.
The pulled-back twists `f^*𝒪(nd)`, for `n ≥ 0`, carry the multiplication maps

`f^*𝒪(nd) ⊗ f^*𝒪(md) ⟶ f^*𝒪((n + m)d)`

of `DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistMul` — the inverse of the comparison of
Stacks Tag 01CD followed by the pullback of the canonical multiplication map of Stacks Tag 01MO.
This file proves those maps associative, commutative and unital at module level, and deduces that
for every open `V ⊆ X` the sections

`⨁_{n ≥ 0} Γ(V, f^*𝒪(nd))`

form a graded commutative ring, the product of two sections being the image of their pure tensor
under the multiplication map and the unit the image of the section `1` under
`DCAG.AlgebraicGeometry.TwistTensor.pullbackTwistUnit`.

## Main definitions

* `DCAG.AlgebraicGeometry.TwistTensor.veroneseTwist` — the degree `n` piece `f^*𝒪(nd)`, and
  `veroneseTwistEq` the transport along an equality of Veronese degrees.
* `DCAG.AlgebraicGeometry.TwistTensor.veroneseMulHom` and `veroneseOneHom` — the multiplication
  and the unit of that family, as morphisms of sheaves of modules out of `⊗` and out of `𝟙_`.
* `DCAG.AlgebraicGeometry.TwistTensor.veroneseSections`, `veroneseSectionMul`,
  `veroneseSectionOne` and `veroneseSectionCast` — the sections of the degree `n` piece over an
  open `V`, their product, the unit section, and the transport of a section along an equality of
  degrees.

## Main results

* `DCAG.AlgebraicGeometry.TwistTensor.veroneseSectionMul_pullbackUnit` and
  `veroneseSectionOne_pullbackUnit` — the product and the unit on pullback-unit images: the
  product of the pullback-unit images of two local sections of `𝒪(nd)` and `𝒪(md)` is the
  pullback-unit image of their product `DCAG.AlgebraicGeometry.TwistTensor.mulSection`, and the
  unit section is the pullback-unit image of the unit of the twists.

## Implementation notes

The sections of a pullback are not exhausted by the pullback-unit images, so an identity between
two operations on *arbitrary* sections of `f^*𝒪(nd)` cannot be checked on those images. Each of the
four laws is therefore an equality of morphisms of sheaves of modules, proved from the
corresponding law of `pullbackTwistMul`, and only then evaluated on a pure tensor of sections with
the section formulas `DCAG.PullbackTensorCoherence.whiskerRight_tmul`, `whiskerLeft_tmul`,
`associator_hom_tmul`, `leftUnitor_hom_tmul`, `rightUnitor_hom_tmul` and `braiding_tmul`.

The twists are typed over `projStructureRing` while the comparison of Stacks Tag 01CD is typed over
`DCAG.RingedSpace.structureRingSheaf`; the two are equal by `rfl` but a term mixing them is
type-correct only at default transparency, so `rw` and the simplifier refuse such a goal. Every
crossing below therefore happens inside a proof given by `:=` or `exact`.

`F.map (eqToHom h)` is not `eqToHom (congrArg F.obj h)` on the nose: the step between them is
`CategoryTheory.eqToHom_map`, a theorem and not a definitional unfolding.

The graded-monoid laws are stated twice: with `veroneseSectionCast`, the transport written as
`eqToHom` applied to a section, which is the form the module-level laws produce; and with `cast`
along `congrArg veroneseSections`, the form `GradedMonoid` asks for. `veroneseSectionCast_eq_cast`
identifies the two.

`veroneseSectionGradedRing` is a `def`, not an instance, so that it does not interfere with
instance search on every section group of a sheaf of modules.

## References

* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO) — the twists of the
  structure sheaf on `Proj S` and the canonical maps between them.
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA) — the tensor product of
  sheaves of modules, with its associator, unitors and symmetry constraint.
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD) — pullback commutes with
  the tensor product of sheaves of modules.
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV) — the graded ring of
  sections attached to an invertible sheaf.
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5) — the degree `d` open.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry RingedSpaceModuleAdjunction PresheafOfModules
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.PullbackTensorCoherence
open DCAG.RingedSpace
open scoped DirectSum

namespace DCAG.AlgebraicGeometry.TwistTensor

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local instance_reducible] ProjectiveSpectrum.top

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackTensorCoherence.braidedCategory

variable {X : RingedSpace.{u, u}} (f : X ⟶ (AlgebraicGeometry.Proj 𝒮).toRingedSpace) (d : ℕ)

/-! ### The Veronese family of pulled-back twists -/

/-- The degree `n` piece of the `d`-th Veronese family: the pullback along `f` of the twist
`𝒪(nd)`. -/
abbrev veroneseTwist (n : ℕ) : SheafOfModules.{u} (structureRingSheaf X) :=
  pullbackTwist 𝒮 f ((n * d : ℕ) : ℤ)

/-- The multiplication of the Veronese family,
`f^*𝒪(nd) ⊗ f^*𝒪(md) ⟶ f^*𝒪((n + m)d)`: the pulled-back twist multiplication followed by the
transport along `nd + md = (n + m)d`. -/
def veroneseMulHom (n m : ℕ) :
    veroneseTwist 𝒮 f d n ⊗ veroneseTwist 𝒮 f d m ⟶ veroneseTwist 𝒮 f d (n + m) :=
  pullbackTwistMul 𝒮 f ((n * d : ℕ) : ℤ) ((m * d : ℕ) : ℤ) ≫
    eqToHom (congrArg (pullbackTwist 𝒮 f)
      (show ((n * d : ℕ) : ℤ) + ((m * d : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
        push_cast; ring))

/-! ### Sections of the Veronese family -/

variable (V : (Opens X.carrier)ᵒᵖ)

/-- The sections of the degree `n` piece of the Veronese family over `V`: `Γ(V, f^*𝒪(nd))`. -/
abbrev veroneseSections (n : ℕ) : Type u := (veroneseTwist 𝒮 f d n).val.obj V

/-- The product of two sections of the degree `n` and degree `m` pieces: the image of their
pure tensor under the multiplication of the Veronese family. -/
def veroneseSectionMul (n m : ℕ) (s : veroneseSections 𝒮 f d V n)
    (t : veroneseSections 𝒮 f d V m) : veroneseSections 𝒮 f d V (n + m) :=
  (veroneseMulHom 𝒮 f d n m).val.app V
    (tmul X (veroneseTwist 𝒮 f d n) (veroneseTwist 𝒮 f d m) V s t)

/-! ### Values on pullback-unit images -/

/-- The transport of a pullback-unit image along an equality of twist degrees is the pullback-unit
image of the transport. -/
private theorem eqToHom_pullbackTwist_pullbackUnit {a b : ℤ} (h : a = b)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ) (s : (twist 𝒮 a).val.obj U) :
    (eqToHom (congrArg (pullbackTwist 𝒮 f) h)).val.app ((opensMap f).op.obj U)
        (pullbackUnit f (twist 𝒮 a) U s) =
      pullbackUnit f (twist 𝒮 b) U ((eqToHom (congrArg (twist 𝒮) h)).val.app U s) := by
  subst h
  rfl

/-- The product of two pullback-unit images is the pullback-unit image of the product
`DCAG.AlgebraicGeometry.TwistTensor.mulSection` of the two local sections on `Proj S`,
transported along `nd + md = (n + m)d`. -/
theorem veroneseSectionMul_pullbackUnit (n m : ℕ)
    (U : (Opens (ProjectiveSpectrum.top 𝒮))ᵒᵖ)
    (s : (twist 𝒮 ((n * d : ℕ) : ℤ)).val.obj U)
    (t : (twist 𝒮 ((m * d : ℕ) : ℤ)).val.obj U) :
    veroneseSectionMul 𝒮 f d ((opensMap f).op.obj U) n m
        (pullbackUnit f (twist 𝒮 ((n * d : ℕ) : ℤ)) U s)
        (pullbackUnit f (twist 𝒮 ((m * d : ℕ) : ℤ)) U t) =
      pullbackUnit f (twist 𝒮 (((n + m) * d : ℕ) : ℤ)) U
        ((eqToHom (congrArg (twist 𝒮)
              (show ((n * d : ℕ) : ℤ) + ((m * d : ℕ) : ℤ) = (((n + m) * d : ℕ) : ℤ) from by
                push_cast; ring))).val.app U
          (mulSection 𝒮 ((n * d : ℕ) : ℤ) ((m * d : ℕ) : ℤ) U s t)) := by
  rw [veroneseSectionMul, veroneseMulHom, SheafOfModules.comp_val_app_apply,
    pullbackTwistMul_tmul]
  exact eqToHom_pullbackTwist_pullbackUnit 𝒮 f (by push_cast; ring) U _

end DCAG.AlgebraicGeometry.TwistTensor

end
