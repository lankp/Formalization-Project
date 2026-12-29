/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormulaAffine/IsIso0FZE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# Restricting the projection-formula map to an open of the base

Let `h : T ⟶ S` be a morphism of schemes, `G` a sheaf of `𝒪_T`-modules, `H` a sheaf of
`𝒪_S`-modules and `V` an open of `S`.  Write `h ∣_ V : h⁻¹(V) ⟶ V` for the restriction of `h`
and `j = V.ι`, `j' = (h ⁻¹ᵁ V).ι` for the two open immersions.

`DCAG.AlgebraicGeometry.F4.ProjectionFormulaAffine.Basic` reduces Stacks 0FZE to
invertibility of the restrictions `(Scheme.Modules.restrictFunctor (V i).ι).map
(projectionFormulaMap h G H)` along an open covering of `S`, and records that composing that
reduction with the affine criterion needs a statement identifying such a restriction with the
projection-formula map of `h ∣_ V`.  This file supplies the half of that statement which is
about *objects*: it builds the two canonical identifications

* `restrictedProjectionFormulaSourceIso`:
  `j^*(h_*G ⊗_{𝒪_S} H) ≅ (h ∣_ V)_*(j'^*G) ⊗_{𝒪_V} j^*H`;
* `restrictedProjectionFormulaTargetIso`:
  `j^*(h_*(G ⊗_{𝒪_T} h^*H)) ≅ (h ∣_ V)_*(j'^*G ⊗_{𝒪_{h⁻¹V}} (h ∣_ V)^*(j^*H))`,

and transports `j^*(projectionFormulaMap h G H)` across them.  The transported morphism
`restrictedProjectionFormulaMap` has, *on the nose*, the type of
`projectionFormulaMap (h ∣_ V) (j'^*G) (j^*H)`, and `isIso_restrictedProjectionFormulaMap_iff`
says it is invertible exactly when the restriction of the projection-formula map is.  So Stacks
0FZE for an arbitrary base follows from the affine-base case together with the single equation

`restrictedProjectionFormulaMap h V G H = projectionFormulaMap (h ∣_ V) (j'^*G) (j^*H)`,

which is *not* proved here (see "What is still missing", below).

Stacks 0FZE itself is proved elsewhere in this library, for the same `projectionFormulaMap`, as
`DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap` in
`library/SchemeTheory/FunctorsAndMorphisms/Duality/ProjectionFormulaLocal.lean`, which carries the
`@[stacks 0FZE]` registration; it goes through its own restriction isomorphisms
(`restrictSourceIso`, `restrictTargetIso` and `projectionFormulaMap_restrict` there) rather than
through `restrictedProjectionFormulaMap`.

## Main definitions

* `pullbackTensorIso` is Stacks 01CD in the scheme vocabulary: pulling back a tensor product
  of sheaves of modules is the tensor product of the pullbacks.
* `restrictTensorIso` is the same statement for `Scheme.Modules.restrictFunctor`, i.e.
  restriction to an open subscheme commutes with
    `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`.

## Implementation notes

Stacks 01CD is available unconditionally, as `DCAG.RingedSpace.comparisonNatTrans_isIso` and
`DCAG.RingedSpace.comparisonBifunctorIso`; in particular the open-immersion case of 01CD, which
is what restriction to an open subscheme commuting with `tensorSheaf` amounts to, is *not* a
missing ingredient.  Every tensor-restriction isomorphism below is obtained
from it, rather than from `AlgebraicGeometry.tensorRestrictionIso`, which is stated for the
over-site model `SheafOfModules.over U` and
  `DCAG.SheafOfModules.TensorSheafification.tensorSheaf` and carries no
characterisation lemma.

Three spellings of the structure sheaf of a scheme occur — `X.ringCatSheaf`,
`structureSheafRing X.toRingedSpace` and
`DCAG.RingedSpace.structureRingSheaf X.toRingedSpace`, the last of which is what
`DCAG.RingedSpace.tensorSheaf` is indexed by — and all three are equal by `rfl`.  Terms
therefore cross freely, but *unification* across the difference is expensive: writing
`(DCAG.RingedSpace.tensorSheaf X).obj (F, G)` where a
  `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf X F G` is
expected costs a `whnf` timeout as soon as `F` is a composite of pushforwards and pullbacks.
`tensorSheafIsoMk` therefore states its conclusion at the
  `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` spelling,
which is the one `projectionFormulaMap` is written in, and does the crossing once, internally,
on bare variables.  For the same reason no `eqToIso` and no `Scheme.Modules.pullbackCongr`
appears: `pullbackSquareIso` is assembled from `pullbackRestrictIso` and
`Scheme.Modules.restrictFunctorIsoPullback` instead of from the equality of the two composites.

### What this route still lacks

Stacks 0FZE is not missing (see above); this route to it lacks two statements, both about
*morphisms*.

* The compatibility equation displayed above.  Its two sides have the same type, which is
  checked by `restrictedProjectionFormulaMap` elaborating against that type; what is missing is
  the diagram chase, which has to commute `j^*` past the adjoint transpose defining
  `projectionFormulaMap`.  The template for it is
  `AlgebraicGeometry.RingedSpace.modulePullbackUnitToUnit_ofRestrict`, which runs the same
  manoeuvre -- inject along `(modulePullbackPushforwardAdjunction _).homEquiv` and rewrite the
  transpose -- for the unit of the structure sheaf.
* The tensor half of Stacks 01I8, as recorded in Basic.lean: a natural isomorphism
  `M̃ ⊗_{𝒪_{Spec R}} Ñ ≅ (M ⊗_R N)~`.  This is what Basic.lean's route to the affine-base case
  waits on, and it is independent of everything here.  The affine-base case itself is proved
  otherwise, as `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isAffine`
  in `library/SchemeTheory/FunctorsAndMorphisms/Duality/ProjectionFormulaAffineBase.lean`.

## References

* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.ProjectionFormula

open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjectionFormula
open DCAG.AlgebraicGeometry.AffineBaseChange DCAG.AlgebraicGeometry.AffinePushforward

universe u

/-! ### Isomorphisms of tensor products of sheaves of modules -/

/-- The tensor product of two isomorphisms of sheaves of modules on a ringed space, as an
isomorphism of the tensor-product sheaves.

The conclusion is stated at the `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`
  spelling, which is the one
`projectionFormulaMap` uses; the crossing to the bifunctor `DCAG.RingedSpace.tensorSheaf`,
over whose index the two spellings of the structure sheaf differ, happens here once on bare
variables rather than at each use site on a composite of pushforwards and pullbacks. -/
def tensorSheafIsoMk {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F')).obj
        (G')) :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf, X.IsSheaf⟩)).mapIso (X := (F, G)) (Y := (F', G')) (e.prod d)

/-- The forward map of `tensorSheafIsoMk` is the tensor product of the two forward maps. -/
@[simp]
lemma tensorSheafIsoMk_hom {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (tensorSheafIsoMk e d).hom =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((e.hom, d.hom) : (_, _) ⟶ (_, _))) := rfl

/-- The inverse map of `tensorSheafIsoMk` is the tensor product of the two inverse maps. -/
@[simp]
lemma tensorSheafIsoMk_inv {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (tensorSheafIsoMk e d).inv =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((e.inv, d.inv) : (_, _) ⟶ (_, _))) := rfl

/-! ### Stacks 01CD in the scheme vocabulary -/

/-- **Stacks 01CD for a morphism of schemes.**  Pulling back a tensor product of sheaves of
modules is the tensor product of the pullbacks.  This is
`DCAG.RingedSpace.comparisonBifunctorIso`, which holds for an arbitrary morphism of ringed
spaces, read at the tensor-product spelling the projection formula uses. -/
def pullbackTensorIso {X Y : Scheme.{u}} (j : X ⟶ Y) (F G : Y.Modules) :
    (Scheme.Modules.pullback j).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback j).obj F))).obj (((Scheme.Modules.pullback j).obj G))) :=
  (DCAG.RingedSpace.comparisonBifunctorIso j.toLRSHom.toShHom).app (F, G)

/-- The forward map of `pullbackTensorIso` is the Stacks 01CD comparison morphism, so the
characterisation `DCAG.RingedSpace.comparisonBifunctorIso_hom_homEquiv_unit_tmul` of that
morphism on unit images of pure tensors applies to it. -/
@[simp]
lemma pullbackTensorIso_hom {X Y : Scheme.{u}} (j : X ⟶ Y) (F G : Y.Modules) :
    (pullbackTensorIso j F G).hom =
      (DCAG.RingedSpace.comparisonNatTrans j.toLRSHom.toShHom).app (F, G) := rfl

/-- **Restriction to an open subscheme commutes with the tensor product of sheaves of
modules.**  This is `pullbackTensorIso` conjugated by
`Scheme.Modules.restrictFunctorIsoPullback`.

Unlike `AlgebraicGeometry.tensorRestrictionIso` this is stated for
`Scheme.Modules.restrictFunctor` and `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf`, so
  it applies directly to the
locality reduction of Basic.lean. -/
def restrictTensorIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (F G : Y.Modules) :
    (Scheme.Modules.restrictFunctor j).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.restrictFunctor j).obj F))).obj
        (((Scheme.Modules.restrictFunctor j).obj G))) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫ pullbackTensorIso j F G ≪≫
    tensorSheafIsoMk ((Scheme.Modules.restrictFunctorIsoPullback j).app F).symm
      ((Scheme.Modules.restrictFunctorIsoPullback j).app G).symm

end DCAG.ProjectionFormula

end
