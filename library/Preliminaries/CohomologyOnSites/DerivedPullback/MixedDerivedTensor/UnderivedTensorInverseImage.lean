/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/MixedDerivedTensor/UnderivedTensorInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.FactorizationThroughAnAuxiliaryTopos
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatChangeOfRings

/-!
# The underived identity `F ⊗_O f^*G = F ⊗_{f⁻¹O'} f⁻¹G`

Let `f : (Sh(C), O) ⟶ (Sh(C'), O')` be a morphism of ringed topoi, let `F` be a sheaf of
`O`-modules and let `G` be a sheaf of `O'`-modules.  Reading `F` as a sheaf of
`f⁻¹O'`-modules by restriction of scalars along `f⁻¹O' ⟶ O`, there is an isomorphism

`F ⊗_{f⁻¹O'} f⁻¹G ≅ F ⊗_O f^*G`

of sheaves of abelian groups, natural in `F`.  This is the underived content of Stacks 08I6,
and it is the identity that the source's proof of that tag passes to the derived category.

The two steps are the two halves of the factorization `X --h--> X' --g--> Y` of
`DCAG.PullbackFactorization`, with `X' = (C, f⁻¹O')`.  The geometric half gives
`f^*G ≅ h^*(g^*G)`, i.e. `f^*G` is the extension of scalars of `f⁻¹G` along `f⁻¹O' ⟶ O`.  The
ring-theoretic half is the cancellation of a base change,

`H ⊗_{O} (O ⊗_{f⁻¹O'} N) ≅ H|_{f⁻¹O'} ⊗_{f⁻¹O'} N`,

which is `DCAG.FlatChangeOfRings.tensorBaseChangeSheafIso`, sectionwise
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.  The source states that cancellation as
an identity of sheaves of abelian groups, and that is the generality in which it is available
here; see the implementation notes.

## Main definitions

* `Functor.mapIso` on the native flipped tensor bifunctor: an isomorphism of the fixed
  tensor factor induces an isomorphism of the functors of tensoring with it.
* `DCAG.Cohomology.MixedDerivedTensor.SheafifyCommutesRestrictScalars`: the comparison of
  the two sheafifications of one underlying abelian presheaf — over `O₁` after restricting
  scalars, and over `O₂` before restricting them.
* `DCAG.Cohomology.MixedDerivedTensor.tensorBaseChangeModuleIso`: the cancellation of a
  base change as sheaves of `O₁`-modules, granted that comparison.

## Implementation notes

**Why the unconditional identity is stated on underlying sheaves of abelian groups, and what
exactly is missing from the `f⁻¹O'`-linear one.**  The cancellation isomorphism of
`DCAG.FlatChangeOfRings` is `f⁻¹O'`-linear already at the level of *presheaves* of modules
(`DCAG.FlatChangeOfRings.baseChangeNatIsoOf`); the step that forgets the module structure is
the passage from the sectionwise extension of scalars to its sheafification,
`DCAG.FlatChangeOfRings.tensorRightExtendScalarsIso`, which is stated after
`DCAG.moduleSheafification` over the *target* ring `O`.  Reinstating the linearity therefore
needs exactly one comparison, of the two sheafifications of one underlying abelian presheaf —
over `f⁻¹O'` after restricting scalars, and over `O` before restricting them.  Of the two
identifications involved, `restrictScalars_comp_forget` holds by `rfl` and this one does not:
the two sheafifications build the scalar action from different rings.  It is isolated as
`SheafifyCommutesRestrictScalars`, and no declaration in either tree supplies it.

This matters beyond bookkeeping.  An isomorphism of underlying abelian sheaves carries no
information about the `f⁻¹O'`-module structure, so it does not descend to the derived category
of `f⁻¹O'`-modules; the conditional `underivedTensorInverseImageModuleIso` is the form of the
identity that a derived statement of Stacks 08I6 would consume.

**The three extensions of scalars.**  `DCAG.FlatChangeOfRings.extendScalars` is the
sectionwise tensor product followed by sheafification,
`DCAG.Sheaves.ModuleAdjunction.extendScalars` is the abstract left adjoint of restriction
of scalars, and `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos` of the ring-theoretic
half of the factorization is the second of these by `rfl`
(`DCAG.PullbackFactorization.pullbackTopos_auxHomH`).  The first and the second are compared
once, by uniqueness of left adjoints, in `extendScalarsIsoPullbackAuxHomH`; no other crossing
between the two occurs.

**Universes.**  Everything is at `AlgebraicGeometry.RingedTopos.{u, u, u}`.  The module
universe is not independent of the ring universe in this file, and that is inherited from
`DCAG.FlatChangeOfRings.tensorRightExtendScalarsIso`, whose own notes record that
`DCAG.isIso_sheafification_map_tensorMapRight` pins the two together through the extension
theorem for bilinear maps along a local bijection.

**No tag is placed in this file.**  Stacks 08I6 asserts an isomorphism in the derived
category, and nothing here concludes that; the underived identity below is a step of the
source's proof rather than the assertion of the tag, and a tag on it would make the dashboard
read as progress on a statement about derived categories.

## References

* [The Stacks Project, Tag 08I6](https://stacks.math.columbia.edu/tag/08I6)
* [The Stacks Project, Tag 05V4](https://stacks.math.columbia.edu/tag/05V4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DCAG.Cohomology.MixedDerivedTensor

/-! ### Cancellation of a base change -/

section BaseChange

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O₁ O₂ : Sheaf J CommRingCat.{w}}

/-- **Sheafification of presheaves of modules commutes with restriction of scalars.**  The
two functors `PresheafOfModules(O₂) ⥤ SheafOfModules(O₁)` obtained by restricting scalars and
then sheafifying over `O₁`, and by sheafifying over `O₂` and then restricting scalars, have
one and the same underlying sheaf of abelian groups, namely the sheafification of the
underlying abelian presheaf.

It is **not** a definitional equality — `DCAG.moduleSheafification O₁` and
`DCAG.moduleSheafification O₂` build the scalar action of the sheafification from different
rings.

Two things this docstring used to claim are no longer true.  It is supplied, unconditionally, by
`DCAG.Cohomology.MixedDerivedTensor.sheafifyCommutesRestrictScalars`.  And it is not the only
input missing for the `O₂`-linear cancellation of a base change: that cancellation is now proved,
for presheaves and for sheaves, in
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MixedBaseChangeTensor.lean`
(`DCAG.MixedBaseChange.mixedBaseChange:324`, `mixedSheafBaseChangeNatIso:404`), and it did not
need this input — at presheaf level the identification is `rfl`, provided the mixed tensor product
is built on top of `presheafTensorObj (restrict f H) G` rather than as a fresh presheaf.  What a
derived
form of Stacks 08I6 still needs is bifunctoriality in the second variable, the `O₂`-linear form of
`mixedTensorTotalIso`, and the one-sided K-flat re-run. -/
def SheafifyCommutesRestrictScalars (α : O₁ ⟶ O₂) : Type _ :=
  PresheafOfModules.restrictScalars
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf O₁).obj)
      (R' := (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj)
      (DCAG.FlatChangeOfRings.ringSheafMap α).hom ⋙ DCAG.moduleSheafification O₁
    ≅ DCAG.moduleSheafification O₂ ⋙
        SheafOfModules.restrictScalars.{w}
          (R := DCAG.SheafOfModules.Tensor.ringSheaf O₁)
          (R' := DCAG.SheafOfModules.Tensor.ringSheaf O₂)
          (DCAG.FlatChangeOfRings.ringSheafMap α)

/-- **Cancellation of a base change, as sheaves of `O₁`-modules**, granted the comparison of
the two sheafifications.

With that comparison in hand the cancellation is `O₁`-linear and not merely an identity of
sheaves of abelian groups: `DCAG.FlatChangeOfRings.baseChangeNatIsoOf` is already an
isomorphism of presheaves of `O₁`-modules, and the only reason
`DCAG.FlatChangeOfRings.tensorBaseChangeSheafIso` forgets the module structure is that it
sheafifies afterwards over `O₂` rather than over `O₁`. -/
def tensorBaseChangeModuleIso (α : O₁ ⟶ O₂) (h : SheafifyCommutesRestrictScalars.{u, v, w} α)
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁)) :
    SheafOfModules.restrictScalars.{w} (DCAG.FlatChangeOfRings.ringSheafMap α) ⋙
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O₁).flip.obj G
      ≅ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O₂).flip.obj
            ((DCAG.FlatChangeOfRings.extendScalars α).obj G) ⋙
          SheafOfModules.restrictScalars.{w} (DCAG.FlatChangeOfRings.ringSheafMap α) := by
  refine Functor.isoWhiskerLeft
      (SheafOfModules.restrictScalars.{w} (DCAG.FlatChangeOfRings.ringSheafMap α))
      (DCAG.FlatChangeOfRings.sheafTensorFlipObjIso O₁ G) ≪≫ ?_ ≪≫
    Functor.isoWhiskerRight
      (DCAG.FlatChangeOfRings.sheafTensorFlipObjIso O₂
        ((DCAG.FlatChangeOfRings.extendScalars α).obj G)).symm
      (SheafOfModules.restrictScalars.{w} (DCAG.FlatChangeOfRings.ringSheafMap α))
  refine Iso.trans ?_ (Functor.isoWhiskerLeft
    (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O₂))
    (Functor.isoWhiskerRight (DCAG.FlatChangeOfRings.tensorRightExtendScalarsIso α G)
      (SheafOfModules.restrictScalars.{w} (DCAG.FlatChangeOfRings.ringSheafMap α))))
  refine Iso.trans ?_ (Functor.isoWhiskerLeft
    (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ⋙
      DCAG.tensorRightOf O₂ ((DCAG.FlatChangeOfRings.presheafExtendScalars α).obj G.val)) h)
  exact (Functor.isoWhiskerLeft
    (SheafOfModules.forget (DCAG.SheafOfModules.Tensor.ringSheaf O₂))
    (Functor.isoWhiskerRight (DCAG.FlatChangeOfRings.baseChangeNatIsoOf α G)
      (DCAG.moduleSheafification O₁))).symm

end BaseChange

end DCAG.Cohomology.MixedDerivedTensor

end
