/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/ProperComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.OpenBaseChange

/-!
# The twisted inverse image of a morphism that is an isomorphism over an open

Let `g : Z ⟶ X` be a morphism of quasi-compact and quasi-separated schemes, and `u : U ⟶ X` an open
immersion over which `g` is an isomorphism, so that the square

```
U --u'--> Z
|         |
𝟙         g
v         v
U --u---> X
```

is cartesian.  Let `a_g` be the right adjoint of `Rg_*` on `D_QCoh` ([Stacks, Tag 0A9E]).  If the
restriction map `u'^*a_g(K) ⟶ a_{𝟙}(u^*K)` ([Stacks, Tag 0A9L]) is invertible, then
`a_g(K)|_U ≅ K|_U`.

## Main definitions

* `DCAG.Duality.twistedInverseImageRestrictionMapOfIsPullback`: the map `u'^* ∘ a_g ⟶ a_{𝟙} ∘ u^*`.
* `DCAG.Duality.twistedInverseImageRestrictIsoOfIsPullback`: the isomorphism `a_g(K)|_U ≅ K|_U`.
* `DCAG.Duality.twistedInverseImageCompRestrictIsoOfIsPullback`: the isomorphism
  `a_{g ≫ h}(K)|_U ≅ a_h(K)|_U`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

variable {U Z X Y : Scheme.{u}} (g : Z ⟶ X) (u : U ⟶ X) (u' : U ⟶ Z)
  [IsOpenImmersion u] [IsOpenImmersion u'] (sq : IsPullback u' (𝟙 U) g u)
  [CompactSpace U] [QuasiSeparatedSpace U] [CompactSpace Z] [QuasiSeparatedSpace Z]
  [CompactSpace X] [QuasiSeparatedSpace X]

/-- The map `u'^* ∘ a_g ⟶ a_{𝟙} ∘ u^*` ([Stacks, Tag 0A9L]) if `g` is an isomorphism over `U`. -/
abbrev twistedInverseImageRestrictionMapOfIsPullback :=
  OpenImmersion.twistedInverseImageRestrictionMap u' (𝟙 U) g u
    (isQuasicoherent_homology_derivedPushforward_of_qcqs u')
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 U))
    (isQuasicoherent_homology_derivedPushforward_of_qcqs u)
    (OpenImmersion.isQuasicoherent_homology_derivedRestrict u)
    (OpenImmersion.isQuasicoherent_homology_derivedRestrict u') sq

/-- **The isomorphism `a_g(K)|_U ≅ K|_U`** if `g` is an isomorphism over `U` and the map
`u'^* ∘ a_g ⟶ a_{𝟙} ∘ u^*` is invertible at `K`. -/
def twistedInverseImageRestrictIsoOfIsPullback (K : quasiCoherentDerivedCategory X)
    [IsIso ((twistedInverseImageRestrictionMapOfIsPullback g u u' sq).app K)] :
    (OpenImmersion.restrictedDerivedRestrict u').obj
        ((twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj K) ≅
      (OpenImmersion.restrictedDerivedRestrict u).obj K :=
  asIso ((twistedInverseImageRestrictionMapOfIsPullback g u u' sq).app K) ≪≫
    (twistedInverseImageIdIso U _).app _

variable (h : X ⟶ Y) [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- **The isomorphism `a_{g ≫ h}(K)|_U ≅ a_h(K)|_U`** if `g` is an isomorphism over `U` and the map
`u'^* ∘ a_g ⟶ a_{𝟙} ∘ u^*` is invertible at `a_h(K)`. -/
def twistedInverseImageCompRestrictIsoOfIsPullback (K : quasiCoherentDerivedCategory Y)
    [IsIso ((twistedInverseImageRestrictionMapOfIsPullback g u u' sq).app
      ((twistedInverseImage h (isQuasicoherent_homology_derivedPushforward_of_qcqs h)).obj K))] :
    (OpenImmersion.restrictedDerivedRestrict u').obj
        ((twistedInverseImage (g ≫ h)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (g ≫ h))).obj K) ≅
      (OpenImmersion.restrictedDerivedRestrict u).obj
        ((twistedInverseImage h (isQuasicoherent_homology_derivedPushforward_of_qcqs h)).obj K) :=
  (OpenImmersion.restrictedDerivedRestrict u').mapIso
      ((twistedInverseImageCompIso g h _ _ _).app K) ≪≫
    twistedInverseImageRestrictIsoOfIsPullback g u u' sq _

end DCAG.Duality
