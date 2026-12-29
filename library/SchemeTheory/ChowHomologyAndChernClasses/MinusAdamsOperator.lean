/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MinusAdamsOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Duality on the Grothendieck ring of vector bundles

Let `X` be a scheme and let `K₀(Vect(X))` be the Grothendieck ring of finite locally free
`𝒪_X`-modules, whose multiplication is induced by tensor product and whose unit is the class of
the structure sheaf. Dualizing a finite locally free module, `ℰ ↦ ℰ^∨ = SheafHom(ℰ, 𝒪_X)`,
induces a ring endomorphism `ψ^{-1}` of `K₀(Vect(X))`, the *minus-one Adams operation*, which is
compatible with pullback (Stacks 0FV8).

The construction uses two properties of duality: `DualPreservesFiniteLocallyFree`, that the dual
of a finite locally free module is finite locally free, and `DualShortExact`, that duality
carries a short exact sequence of finite locally free modules to a short exact sequence. Both hold
on every scheme, by `dualPreservesFiniteLocallyFree` and `dualShortExact`. For a finite locally
free module the dual sheaf is a *left dual* in the monoidal category of `𝒪_X`-modules, so the
uniqueness of left duals identifies `(ℰ ⊗ ℱ)^∨` with `ℱ^∨ ⊗ ℰ^∨`, which makes `ψ^{-1}`
multiplicative.

## Main definitions

* `AlgebraicGeometry.VectorBundleKZero.dualSheafExactPairing`: the dual of a finite locally free
  module on a scheme, with the canonical coevaluation and evaluation, is a left dual of it.
* `AlgebraicGeometry.VectorBundleKZero.pullbackDualSheafIso`: duality commutes with pullback of
  finite locally free modules, `f^*(ℰ^∨) ≅ (f^*ℰ)^∨`.

## Main results

* `AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFree_pullback` and
  `AlgebraicGeometry.VectorBundleKZero.dualAddHom_pullback`: the pullback of a finite locally
  free module is finite locally free, and the minus-one Adams operation commutes with any ring
  map of Grothendieck rings realising pullback.

## Implementation notes

`DualShortExact` asks only for the *existence* of a short exact sequence of the duals, not for
one whose morphisms are the duals of the given ones: the defining relation of the Grothendieck
group refers to the objects of a short exact sequence and not to its morphisms.

**Where the monoidal structure is used.** The dual sheaf is a left dual for the monoidal
structure `DCAG.SheafOfModules.OnSpace.monoidal` on sheaves of modules over a ringed space,
whose tensor product on objects *is* the tensor product sheaf that `K₀(Vect(X))` multiplies
with. That monoidal structure can only be synthesised at the spelling
`CategoryTheory.SheafOfModules (structureSheafRing X.toRingedSpace)` of the category of
`𝒪_X`-modules: the instance is found by unifying `structureSheafRing ?Y` with the sheaf of rings,
which fails at the spelling `AlgebraicGeometry.Scheme.ringCatSheaf` carried by
`AlgebraicGeometry.Scheme.Modules`. The two are definitionally equal, so the declarations about
left duals take their modules at the first spelling and are applied at the second.

The isomorphism `(ℰ ⊗ ℱ)^∨ ≅ ℱ^∨ ⊗ ℰ^∨` is `CategoryTheory.rightDualIso` applied to two exact
pairings with the same left member: the canonical pairing on `ℰ ⊗ ℱ`, and the tensor product
`CategoryTheory.ExactPairing.tensor` of the canonical pairings on `ℰ` and on `ℱ`. The order of
the two factors of the target is the one forced by that construction; where the commuted form is
wanted, as in `dualAddHom_mul_classOf`, commutativity is applied in the ring `K₀(Vect(X))`.

**Compatibility with pullback.** As in the third clause of Tag 0FEJ,
`AlgebraicGeometry.VectorBundleKZero.exists_secondAdamsOperator`, the pullback of classes is
given as an arbitrary ring map `p : K₀(Vect(X)) → K₀(Vect(Y))` sending `[ℰ]` to `[f^*ℰ]`. Its
geometric content, `f^*(ℰ^∨) ≅ (f^*ℰ)^∨`, is `pullbackDualSheafIso`, the dual base-change map
`DCAG.Chow.pullbackDualMap` together with its invertibility on a finite locally free module.

## References

* [Stacks Project, Tag 0FV8](https://stacks.math.columbia.edu/tag/0FV8)
* [Stacks Project, Tag 0FEJ](https://stacks.math.columbia.edu/tag/0FEJ)
* [Stacks Project, Tag 0FDK](https://stacks.math.columbia.edu/tag/0FDK)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace AlgebraicGeometry.VectorBundleKZero

open DCAG.SheafOfModules.OnSpace

attribute [local instance] DCAG.SheafOfModules.OnSpace.monoidal

variable (X : Scheme.{u})

/-- A finite locally free sheaf of modules on a scheme is locally a direct summand of a finite
free module. -/
theorem isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    DCAG.SheafOfModules.IsLocallyFiniteFreeSummand X.toRingedSpace M := by
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := structureSheafRing X.toRingedSpace) M :=
    @DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM
  exact DCAG.SheafOfModules.OnSpace.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
    X.toRingedSpace M

/-- **The dual of a finite locally free module on a scheme is a left dual of it**, with the
canonical coevaluation `𝒪_X ⟶ ℰ ⊗ ℰ^∨` and the canonical evaluation `ℰ^∨ ⊗ ℰ ⟶ 𝒪_X`. This is
Stacks Tag 0FNV read on a scheme, its local hypothesis supplied by finite local freeness. -/
@[instance_reducible]
noncomputable def dualSheafExactPairing
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    ExactPairing M (dualSheaf X.toRingedSpace M) :=
  DCAG.SheafOfModules.OnSpace.dualSheafExactPairing X.toRingedSpace M
    (isLocallyFiniteFreeSummand_of_isFiniteLocallyFree X M hM)

variable {X}

/-! ### Compatibility with pullback -/

section Pullback

/-- **The pullback of a finite locally free module is finite locally free**, at the spelling of
finite local freeness that `K₀(Vect(X))` is built over. -/
theorem isFiniteLocallyFree_pullback {Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) ((Scheme.Modules.pullback f).obj M) :=
  @DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree Y
    ((Scheme.Modules.pullback f).obj M)
    (DCAG.Chow.isFiniteLocallyFree_pullback f M
      (@DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM))

/-- **Duality commutes with pullback of finite locally free modules**, `f^*(ℰ^∨) ≅ (f^*ℰ)^∨`.
This is the dual base-change map `DCAG.Chow.pullbackDualMap`, which is invertible on a finite
locally free module by `DCAG.Chow.pullbackDualMap_isIso`; it is the case `𝒢 = 𝒪` of the
internal-Hom base-change comparison of Tag 0GMX. -/
@[ega "0 5.4.5" "special case",
  ega "III 7.7.9" "(i)",
  ega "IV 18.5.1" "base change of the dual",
  sga "3 I 4.6.5" "Case F′ = O_S"]
noncomputable def pullbackDualSheafIso {Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    (Scheme.Modules.pullback f).obj (dualSheaf X.toRingedSpace M) ≅
      dualSheaf Y.toRingedSpace ((Scheme.Modules.pullback f).obj M) :=
  @asIso _ _ _ _ (DCAG.Chow.pullbackDualMap f M) (DCAG.Chow.pullbackDualMap_isIso f M
    (@DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM))

end Pullback

end AlgebraicGeometry.VectorBundleKZero
