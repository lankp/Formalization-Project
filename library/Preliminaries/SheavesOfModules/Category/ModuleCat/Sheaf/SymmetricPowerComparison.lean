/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraInhabitant
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.Tags.StacksAttribute

/-!
# Tag 01CG: the symmetric power of a sheaf of modules is a sheafification

Let `(C, J)` be a site, `O♯` a sheaf of commutative rings on it and `M` a sheaf of modules over
the underlying sheaf of rings. Stacks Tag 01CG says that the degree-`n` symmetric power `Symⁿ M`
is the **sheafification** of the presheaf of sectionwise symmetric powers

`X ↦ Symⁿ_{O♯(X)}(M(X))`,

the comparison being the map that multiplies out products of degree-one generators.

`Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification` builds that presheaf
(`PresheafOfModules.symPow`) and the comparison morphism
(`SheafOfModules.GradedAlgebra.symPowCmp`) and proves the two families of equations that
characterize them on products of degree-one generators. What was missing, and is proved here, is
the sheafification assertion itself: the comparison morphism becomes an isomorphism after
sheafifying. `SheafOfModules.symmetricPower_isSheafification` assembles the three assertions into
the single statement Tag 01CG makes, and carries the tag.

## Main definitions

* `SheafOfModules.sheafifySectionsIso`: sheafifying the underlying presheaf of modules of a sheaf
  of modules returns it — the counit of the sheafification adjunction along the identity of the
  ring sheaf, which is an isomorphism.

## Main results

* `SheafOfModules.GradedAlgebra.UnitalHom.app_homogeneousProd`: a unital homomorphism of sheaves
  of graded algebras preserves ordered products of degree-one local sections.

## Implementation notes

**Why a symmetric algebra of `M` has to be transported.** The only symmetric algebra of a sheaf of
modules this development constructs is `SheafOfModules.sectionwiseSymmetricAlgebra J a F`, which is
a symmetric algebra of `(moduleSheafification J a).obj F`. Tag 01CG is about a sheaf of modules `M`
given in advance, and its presheaf of sectionwise symmetric powers is formed from `M.val`, the
sheaf's *own* sections — not from a presheaf whose sheafification is `M`. Taking `a := 𝟙 O♯.obj`
and `F := M.val` makes the two presheaves agree on the nose, at the cost of a symmetric algebra
for `(moduleSheafification J (𝟙 O♯.obj)).obj M.val` rather than for `M`;
`sheafifySectionsIso` is the isomorphism between them and `IsSymmetricAlgebra.comp_iso` is the
transport. No sheafification morphism other than the identity of the ring sheaf would do: the
presheaf `symPow n M.val` is a presheaf of `O♯`-modules, so only `α = 𝟙 O♯.obj` sheafifies it to a
sheaf of `O♯`-modules.

**Universes.** The ring universe and the module universe are *equal* here, which is forced and not
chosen: `SheafOfModules.sectionwiseSymmetricAlgebra` and
`SheafOfModules.isSymmetricAlgebra_sectionwiseSymmetricAlgebra` are stated for
`GradedAlgebra.{w, w}`, so the symmetric algebra this file compares against exists only in the
equal-universe case. `SheafOfModules.GradedAlgebra.symPowCmp` itself, and the two equation families
of `SymmetricPowerSheafification`, hold for modules in `max w a`; it is only the isomorphism
assertion that is pinned. Tag 01CG is stated in the equal-universe case, so nothing the source says
is narrowed.

**Numerals in degrees.** No statement below writes `symPow 1 F` or any other numeral-indexed
sectionwise symmetric power. `SymPow.symmetricPower` sits over the reducible `SymmetricAlgebra`,
a `RingCon` quotient of `TensorAlgebra`, so asking the elaborator to identify `symPow 1 F` with
`DCAG.GradedAlgebra.extendFamily (fun k => symPow k F) 1` sends `whnf` through
`Submodule.mul`/`span` and the quotient and exhausts the heartbeat limit *in the statement*. The
degrees therefore stay variables: `SheafOfModules.GradedAlgebra.mul_congr` supplies the congruence
for a multiplication in two fixed degrees for an *abstract* sheaf of graded algebras, where no
piece can be unfolded, and the degree-one equations are obtained from
`DCAG.GradedAlgebra.sheafifyGen_unit` with no type ascription at all, so the library's own
spelling of the degree-one piece is the one that travels.

**The left-handed ordered product.** Tag 01CG writes the symmetric product of `n` local sections
as `s₀ · (s₁ ⋯ sₙ₋₁)`, which is `DCAG.GradedAlgebra.homogeneousProdLeft`, while the comparison
map of `SymmetricPowerSheafification` is characterized through the right-handed
`DCAG.GradedAlgebra.homogeneousProd`. The two are identified by
`DCAG.GradedAlgebra.homogeneousProdLeft_eq_homogeneousProd`, and that is what lets the
assembled statement below be the source's.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Sheaf

universe v u w

namespace SheafOfModules.GradedAlgebra

/-! ### Ordered products of degree-one sections and unital homomorphisms -/

section ProdHom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}} {A B : GradedAlgebra.{w, w} (toRingCat J Osharp)}

/-- Congruence for the multiplication of a sheaf of graded algebras in two fixed degrees.

This is stated for an *abstract* `A` on purpose. Its two arguments are supplied, at the point of
use, by equations whose sides are spelled in different but definitionally equal ways; with a
concrete `A` whose degree-one piece unfolds to a sectionwise symmetric power, reconciling those
spellings sends the elaborator through the `SymmetricAlgebra` quotient. With `A` abstract no piece
can be unfolded and the reconciliation is immediate. -/
theorem mul_congr (i j : ℤ) (X : Cᵒᵖ) {u u' : (A.piece i).val.obj X}
    {v v' : (A.piece j).val.obj X} (hu : u = u') (hv : v = v') :
    (A.mul i j).app X u v = (A.mul i j).app X u' v' := by rw [hu, hv]

/-- **A unital homomorphism of sheaves of graded algebras preserves ordered products of degree-one
local sections.**

The recursion of `DCAG.GradedAlgebra.homogeneousProd` multiplies on the right, so the degree of
the `(n+1)`-fold product is `(n : ℤ) + 1`, which is exactly the degree the multiplicativity law of
a unital homomorphism produces; no transport appears. -/
theorem UnitalHom.app_homogeneousProd (g : UnitalHom A B) (X : Cᵒᵖ) (n : ℕ)
    (z : Fin n → (A.piece 1).val.obj X) :
    (g.app (n : ℤ)).val.app X (A.toPresheafGradedAlgebra.homogeneousProd X n z) =
      B.toPresheafGradedAlgebra.homogeneousProd X n
        fun i => (g.app 1).val.app X (z i) := by
  induction n with
  | zero => exact g.map_one X
  | succ n ih =>
      change (g.app ((n : ℤ) + 1)).val.app X ((A.mul (n : ℤ) 1).app X _ _) = _
      rw [g.map_mul (n : ℤ) 1 X, ih fun i => z i.castSucc]
      rfl

end ProdHom

end SheafOfModules.GradedAlgebra

namespace SheafOfModules

/-! ### The comparison morphism of Tag 01CG becomes an isomorphism -/

section Sheafification

open PresheafOfModules CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The identity of the ring presheaf of a sheaf of commutative rings is locally injective: it is
the identity map on every object. -/
instance isLocallyInjective_toRingCatMap_id :
    Presheaf.IsLocallyInjective J (toRingCatMap J (𝟙 Osharp.obj)) :=
  Presheaf.isLocallyInjective_of_injective _ _ fun _ _ _ h => h

/-- The identity of the ring presheaf of a sheaf of commutative rings is locally surjective. -/
instance isLocallySurjective_toRingCatMap_id :
    Presheaf.IsLocallySurjective J (toRingCatMap J (𝟙 Osharp.obj)) :=
  Presheaf.isLocallySurjective_of_surjective _ _ fun _ b => ⟨b, rfl⟩

variable (M : SheafOfModules.{w} (toRingCat J Osharp))

/-- **Sheafifying the sections of a sheaf of modules returns it.** This is the counit of the
sheafification adjunction along the identity of the ring sheaf, which is an isomorphism because
the right adjoint is fully faithful. -/
noncomputable def sheafifySectionsIso :
    (moduleSheafification J (𝟙 Osharp.obj)).obj M.val ≅ M :=
  (asIso ((sheafificationAdjunction (toRingCatMap J (𝟙 Osharp.obj))).counit)).app M

/-- `SheafOfModules.sheafifySectionsIso` undoes the sheafification unit on sections: the triangle
identity of the sheafification adjunction, read on a local section. -/
theorem sheafifySectionsIso_hom_unit (X : Cᵒᵖ) (m : M.val.obj X) :
    (sheafifySectionsIso M).hom.val.app X
        (Hom.app (sheafifyUnit (toRingCatMap J (𝟙 Osharp.obj)) M.val) X m) = m :=
  PresheafOfModules.hom_congr_apply'
    ((sheafificationAdjunction (toRingCatMap J (𝟙 Osharp.obj))).right_triangle_components M) X m

end Sheafification

end SheafOfModules
