/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.Duality
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.UnitStalk

/-!
# Morphisms out of a finite locally free module as global sections of a tensor product

Let `W` be a scheme, let `P` be a finite locally free `𝒪_W`-module and let `ℱ` be an arbitrary
`𝒪_W`-module.  Then

`Hom_{𝒪_W}(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)`,

the right-hand side being the morphisms out of the structure sheaf.  This is the hom-set form of
the left-duality of `P`: it is `CategoryTheory.tensorRightHomEquiv` for the exact pairing between
`P` and `P^∨`, read at the unit object.

The use this is written for is the nonvanishing half of step 1 of the proof of
[Stacks, Tag 0G0E].  There a nonzero morphism `ℰ ⊠ 𝒢 ⟶ H^i(K)` out of an external tensor product
of finite locally free modules has to be turned into a nonzero global section of
`H^i(K) ⊗ (ℰ^∨ ⊠ 𝒢^∨)`, which is the degree-`i` cohomology sheaf of `K ⊗^𝐋 (ℰ^∨ ⊠ 𝒢^∨)[0]`, the
object the source's display computes.  So the external tensor product case is stated too,
with the dual of the box replaced by the box of the duals.

## Main definitions

* `AlgebraicGeometry.dualTensorHomEquiv` — `Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` for finite locally free
  `P`.
* `AlgebraicGeometry.externalTensorDualTensorHomEquiv` —
  `Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))` for finite locally free `ℰ` and `𝒢`.

## Implementation notes

*Why the vanishing corollaries are stated separately.*  The bijections are bijections of hom-sets,
not of additive groups: `CategoryTheory.tensorRightHomEquiv` is an `Equiv`, and Mathlib records no
additivity for it.  A vanishing hypothesis is therefore not transported by applying the bijection
to `0`; it is transported by applying it to the morphism in question *and* to `0`, both images
being zero by hypothesis, and then using injectivity.  That is what the corollaries do, and it is
the only form in which they are used.

*The monoidal structure.*  `AlgebraicGeometry.onSpaceModulesMonoidal` is activated as a local
instance, as in
`Scheme/DerivedCategoriesOfVarieties/ExternalTensor/Duality.lean`: its
tensor product on objects is the tensor product sheaf of [Stacks, Tag 01CB] and its unit is the
structure sheaf, both by `rfl`, so the statements below are given in the instance-free spellings
`AlgebraicGeometry.Scheme.Modules.tensorObjRingedSpace` and `DCAG.UnitStalk.unitModule` while
the proofs are written with the monoidal notation.  Those two are used rather than
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` and `SheafOfModules.unit` for the
reason `DCAG.UnitStalk.unitModule`'s own docstring records: `AlgebraicGeometry.Scheme.Modules`
is a `def`, so instance search re-infers the ambient category from the *term*, and the zero
morphism of a hom-group written at the `SheafOfModules` spelling is not found.

*The two spellings of finite local freeness.*  The hypotheses are taken at
`DCAG.FiniteLocallyFree.IsFiniteLocallyFree`, which is what
`AlgebraicGeometry.VectorBundleKZero.dualSheafExactPairing` and
`AlgebraicGeometry.externalTensorProductDualIso` consume, and converted to
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree` by
`DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry` where
`DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf` of [Stacks, Tag 0FA7]
needs it.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0FA7](https://stacks.math.columbia.edu/tag/0FA7)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

/-- **`Hom(P, ℱ) ≃ Γ(W, ℱ ⊗ P^∨)` for a finite locally free `P`.**  The left-duality of `P`,
read on hom-sets out of the unit object: `Hom(𝒪_W ⊗ P, ℱ) ≃ Hom(𝒪_W, ℱ ⊗ P^∨)` is
`CategoryTheory.tensorRightHomEquiv` for the pairing
`AlgebraicGeometry.VectorBundleKZero.dualSheafExactPairing`, and the left unitor identifies
`𝒪_W ⊗ P` with `P`. -/
def dualTensorHomEquiv (W : Scheme.{u}) (P F : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) :
    (P ⟶ F) ≃ (DCAG.UnitStalk.unitModule W ⟶
      Scheme.Modules.tensorObjRingedSpace W F (dualSheaf P)) :=
  (Iso.homFromEquiv (λ_ P)).symm.trans
    (@tensorRightHomEquiv W.Modules _ (onSpaceModulesMonoidal W) (𝟙_ W.Modules) P (dualSheaf P) F
      (dualSheafExactPairing W P hP))

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- **`Hom(ℰ ⊠ 𝒢, ℱ) ≃ Γ(X ×_S Y, ℱ ⊗ (ℰ^∨ ⊠ 𝒢^∨))`** for finite locally free `ℰ` and `𝒢`.

It is `AlgebraicGeometry.dualTensorHomEquiv` at `P = ℰ ⊠ 𝒢`, which is finite locally free by
`AlgebraicGeometry.isFiniteLocallyFree_externalTensorProduct`, followed by the identification
`(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨` of `AlgebraicGeometry.externalTensorProductDualIso`. -/
def externalTensorDualTensorHomEquiv (E : X.Modules) (G : Y.Modules)
    (F : (Limits.pullback f g).Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    (externalTensorProduct f g E G ⟶ F) ≃
      (DCAG.UnitStalk.unitModule (Limits.pullback f g) ⟶
        Scheme.Modules.tensorObjRingedSpace (Limits.pullback f g) F
          (externalTensorProduct f g (dualSheaf E) (dualSheaf G))) :=
  (dualTensorHomEquiv (Limits.pullback f g) (externalTensorProduct f g E G) F
      (isFiniteLocallyFree_externalTensorProduct f g E G hE hG)).trans
    (Iso.homToEquiv
      ((MonoidalCategory.whiskerLeftIso F (externalTensorProductDualIso f g E G hE hG))))

/-- **The dual of a finite locally free module is finite locally free**, at the spelling of
finite local freeness that `AlgebraicGeometry.externalTensorProductDualIso` and the display of
[Stacks, Tag 0G0E] consume.  This is [Stacks, Tag 0FA7],
`DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf`, read through
`DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry`.

It is what makes the passage to duals in
`AlgebraicGeometry.eq_zero_of_forall_hom_unit_tensor_externalTensorProduct_dual_eq_zero`
harmless: the box of the two duals is again a box of two finite locally free modules, so the
display of [Stacks, Tag 0G0E] applies to it. -/
theorem isFiniteLocallyFree_dualSheaf' {W : Scheme.{u}} (P : W.Modules)
    (hP : IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) P) :
    IsFiniteLocallyFree.{u, u, u} (R := W.ringCatSheaf) (dualSheaf P) :=
  (isFiniteLocallyFree_iff_algebraicGeometry (dualSheaf P)).2
    (DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf P
      ((isFiniteLocallyFree_iff_algebraicGeometry P).1 hP))

end AlgebraicGeometry

end
