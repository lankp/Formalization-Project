/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/SiteEquivalenceDerivedTensorTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafOverSlice
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransportCommRing
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence

/-!
# The derived tensor product transported along an equivalence of ringed sites

Let `e : C' ≌ C` be an equivalence of categories which is an equivalence of sites for topologies
`J'` on `C'` and `J` on `C`, and let `𝒪` be a sheaf of commutative rings on `(C, J)`.
`DCAG.SheafOfModules.reindexEquivalence` is the induced equivalence of the categories of
sheaves of modules and `DCAG.SheafOfModules.reindexCommRingGeneral` the transported structure
sheaf.
This file carries the **derived** tensor product across that equivalence:

`Φ(K ⊗^𝐋_𝒪 L) ≅ Φ K ⊗^𝐋_{𝒪|_{C'}} Φ L`

for `Φ` the reindexing of modules, on arbitrary objects `K`, `L` of `D(𝒪)` and naturally in both
of them.

## Why the abelian comparison is the only input

`CochainComplex.KFlatBifunctor.derivedTransportIsoOfEquivalence` asks for nothing beyond the
comparison of the *abelian*-level tensor products together with its two naturality squares: along
an equivalence its two K-flatness hypotheses are free, because an acyclic complex of the target
is the image of an acyclic complex of the source, and the total complex of the transported
bicomplex is produced from the comparison as well.  So this file supplies the abelian comparison
in the shape the engine consumes and reads off the derived one.

The abelian comparison is `DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso`, [Stacks,
Tag 01CU]: the reindexing is the pushforward of sheaves of modules along `e.functor`, which is
continuous and cocontinuous, and that is exactly the hypothesis of the whiskering comparison.
Nothing is reproved and no comparison is named again — the two naturality squares are
`DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso_naturality` with one of its two
morphisms the identity, which is the shape the engine wants, and the isomorphism itself is passed
to the engine at its own spelling.  Three identifications make that possible and each is `rfl`:

* `DCAG.SheafOfModules.reindexRing J' e (ringSheaf 𝒪)` is
  `ringSheaf (DCAG.SheafOfModules.reindexCommRingGeneral J' e 𝒪)`, where `ringSheaf` is
  `DCAG.SheafOfModules.Tensor.ringSheaf`;
* `DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪.obj _` is `ringSheaf 𝒪`, and the
  same with `e.functor.op ⋙ 𝒪.obj` in place of `𝒪.obj` is the transported one;
* `(reindexEquivalence e (ringSheaf 𝒪)).functor` *is*
  `DCAG.SheafOfModules.TensorPower.whiskerRestriction`, both being the pushforward of sheaves
  of modules along `e.functor` with the identity comparison of structure sheaves.

The tensor product itself needs no identification:
`DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso` is stated at
`DCAG.SheafOfModules.Tensor.sheafTensor`, which is the spelling the derived tensor product is
formed at here.

This is the same route as
`Scheme/DualityForSchemes/GorensteinSchemes/OverEquivInvertible.lean`, which runs it
at the one equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv U`; what is added here is the
statement for an arbitrary equivalence of ringed sites, which is what a consumer comparing two
presentations of one site needs.

## Main definitions

* `DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.reindexMod`: the reindexing equivalence of
  module categories, with both categories named at the tensor product's spelling.

## Implementation notes

**The two sites' object and morphism universes are independent of each other**, which is what
the comparison of the small étale site of a scheme with its `Type u` model,
`AlgebraicGeometry.SmallEtale.smallModelRingedTopos`, needs: that site has its objects one
universe above its morphisms and the model has them in one universe.  Both
`DCAG.SheafOfModules.reindexEquivalence` and
`DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso` are universe-independent already, and
the transported structure sheaf is the only input that was not: it is stated beside
`DCAG.SheafOfModules.reindexRing` in
`library/Preliminaries/ModulesOnSites/Sheaf/SiteEquivalenceTransport.lean`, the module whose
subject is the universe-independent transport, as
`DCAG.SheafOfModules.reindexCommRingGeneral`.  Its same-universe reading
`DCAG.SheafOfModules.reindexCommRing` stays in
`library/SchemeTheory/TopologiesOnSchemes/SiteEquivalenceTensor.lean`, where the same-universe
development that consumes it lives.  The sections of the structure sheaf and of the modules live
in a further independent universe, and the derived categories' hom universe is independent of all
of them; the underived transport of [Stacks, Tag 03EL] along an equivalence,
`DCAG.SheafOfModules.reindexTensorIso`, is still pinned to equal object universes.

The four K-flat localization hypotheses of the engine are carried as instance arguments rather
than discharged, because asking for them is the weaker hypothesis.  They hold whenever every
complex of modules has a K-flat resolution, and at the universes here the resolutions are the
instances `DCAG.DerivedTensor.RingedSite.kFlatLocalizer_hasLeftResolutions` and
`DCAG.DerivedTensor.RingedSite.kFlatLocalizerLeft_hasLeftResolutions`, so wherever those are
imported instance search discharges all four.

No comparison is named for the abelian level: `DCAG.SheafOfModules.reindexTensorIso` is the
transport of [Stacks, Tag 03EL] along this very equivalence, and naming a second
isomorphism with the same content at the `DCAG.SheafOfModules.Tensor.sheafTensor` spelling
would be a duplicate.  The engine is handed `whiskerTensorSheafIso` directly, its type matching
by the `rfl`s listed above.

No `@[stacks]` attribute is claimed.  [Stacks, Tag 06YU] is registered on
`DCAG.SheafOfModules.canonicalDerivedTensorProduct` and on
`DCAG.DerivedTensor.derivedTensorSheaf`, and [Stacks, Tag 01CU] on the whiskering comparison;
this is one transport of those along one equivalence.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d w v' u' v u

namespace DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  [e.functor.IsCocontinuous J' J]
  (O : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-! ### The reindexing equivalence, with both categories named once -/

/-- **The reindexing equivalence of the categories of sheaves of modules**, with both of its
categories named at the spelling the tensor product uses.

This is `DCAG.SheafOfModules.reindexEquivalence` and nothing else — the target's two namings
are equal by `rfl` — but it is the naming at which the transport engine's instance arguments can
be stated.  Handing `reindexEquivalence` to the engine directly produces an additivity goal
whose source category is named one way, by the tensor bifunctor, and whose target the other, by
the equivalence; no instance exists at that mixed naming.  The same fix is applied to
`AlgebraicGeometry.Scheme.Modules.overEquiv` in
`DCAG.SheafOfModules.OverEquivTensor.overEquivMod`. -/
abbrev reindexMod : _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O) ≌
    _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u', v', w} (reindexCommRingGeneral J' e O)) :=
  reindexEquivalence.{w, w, u, v, u', v'} e (Tensor.ringSheaf.{u, v, w} O)

/-- The functor of the reindexing equivalence is additive, at the tensor product's naming of the
two categories.  It is a pushforward of sheaves of modules, hence the identity on the underlying
maps of sheaves. -/
instance reindexMod_functor_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (reindexMod J' e O).functor where
  map_add := by intros; rfl

/-- The inverse of the reindexing equivalence is additive, at the tensor product's naming of the
two categories.  See
`DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.reindexMod_functor_additive`. -/
instance reindexMod_inverse_additive :
    @Functor.Additive _ _ _ _ Abelian.toPreadditive Abelian.toPreadditive
      (reindexMod J' e O).inverse where
  map_add := by intros; rfl

/-- **The whiskering comparison is natural in the first variable.**  This is
`DCAG.SheafOfModules.TensorPower.whiskerTensorSheafIso_naturality` with the second morphism the
identity, the two tensored identities removed by `CategoryTheory.Functor.map_id`.  The engine
below asks for the square in this shape, with no identity left in it.

`DCAG.SheafOfModules.OverEquivTensor.overEquivTensorIso_naturality_left` is the same square,
and is proved the same way, for the single equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv
U` at equal object universes.  This one is for an arbitrary equivalence of ringed sites with the
two site universes and the sections universe independent, which is what the transport below
needs; neither statement is an instance of the other. -/
theorem reindexTensorIso_naturality_left
    {A A' : _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)} (f : A ⟶ A')
    (N : _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)) :
    (reindexMod J' e O).functor.map (((Tensor.sheafTensor.{u, v, w} O).map f).app N) ≫
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor A' N).hom =
      (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor A N).hom ≫
        ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
          ((reindexMod J' e O).functor.map f)).app ((reindexMod J' e O).functor.obj N) := by
  have naturality :
      (reindexMod J' e O).functor.map
            (((Tensor.sheafTensor.{u, v, w} O).map f).app N ≫
              ((Tensor.sheafTensor.{u, v, w} O).obj A').map (𝟙 N)) ≫
          (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
            (Tensor.ringSheaf.{u, v, w} O).property e.functor A' N).hom =
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
            (Tensor.ringSheaf.{u, v, w} O).property e.functor A N).hom ≫
          ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
              ((reindexMod J' e O).functor.map f)).app ((reindexMod J' e O).functor.obj N) ≫
            ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
              ((reindexMod J' e O).functor.obj A')).map
                ((reindexMod J' e O).functor.map (𝟙 N)) :=
    TensorPower.whiskerTensorSheafIso_naturality (J' := J') O.obj
      (Tensor.ringSheaf.{u, v, w} O).property e.functor f (𝟙 N)
  have expand : (reindexMod J' e O).functor.map
          (((Tensor.sheafTensor.{u, v, w} O).map f).app N) =
        (reindexMod J' e O).functor.map
          (((Tensor.sheafTensor.{u, v, w} O).map f).app N ≫
            ((Tensor.sheafTensor.{u, v, w} O).obj A').map (𝟙 N)) := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have collapse :
      ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
              ((reindexMod J' e O).functor.map f)).app ((reindexMod J' e O).functor.obj N) ≫
            ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
              ((reindexMod J' e O).functor.obj A')).map
                ((reindexMod J' e O).functor.map (𝟙 N)) =
          ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
              ((reindexMod J' e O).functor.map f)).app
                ((reindexMod J' e O).functor.obj N) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [expand, naturality]
  exact congrArg _ collapse

/-- **The whiskering comparison is natural in the second variable.**  See
`DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.reindexTensorIso_naturality_left`. -/
theorem reindexTensorIso_naturality_right
    (M : _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O))
    {B B' : _root_.SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} O)} (g : B ⟶ B') :
    (reindexMod J' e O).functor.map (((Tensor.sheafTensor.{u, v, w} O).obj M).map g) ≫
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor M B').hom =
      (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
          (Tensor.ringSheaf.{u, v, w} O).property e.functor M B).hom ≫
        ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
          ((reindexMod J' e O).functor.obj M)).map
            ((reindexMod J' e O).functor.map g) := by
  have naturality :
      (reindexMod J' e O).functor.map
            (((Tensor.sheafTensor.{u, v, w} O).map (𝟙 M)).app B ≫
              ((Tensor.sheafTensor.{u, v, w} O).obj M).map g) ≫
          (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
            (Tensor.ringSheaf.{u, v, w} O).property e.functor M B').hom =
        (TensorPower.whiskerTensorSheafIso (J' := J') O.obj
            (Tensor.ringSheaf.{u, v, w} O).property e.functor M B).hom ≫
          ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
              ((reindexMod J' e O).functor.map (𝟙 M))).app
                ((reindexMod J' e O).functor.obj B) ≫
            ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
              ((reindexMod J' e O).functor.obj M)).map
                ((reindexMod J' e O).functor.map g) :=
    TensorPower.whiskerTensorSheafIso_naturality (J' := J') O.obj
      (Tensor.ringSheaf.{u, v, w} O).property e.functor (𝟙 M) g
  have expand : (reindexMod J' e O).functor.map
          (((Tensor.sheafTensor.{u, v, w} O).obj M).map g) =
        (reindexMod J' e O).functor.map
          (((Tensor.sheafTensor.{u, v, w} O).map (𝟙 M)).app B ≫
            ((Tensor.sheafTensor.{u, v, w} O).obj M).map g) := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have collapse :
      ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).map
              ((reindexMod J' e O).functor.map (𝟙 M))).app
                ((reindexMod J' e O).functor.obj B) ≫
            ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
              ((reindexMod J' e O).functor.obj M)).map
                ((reindexMod J' e O).functor.map g) =
          ((Tensor.sheafTensor.{u', v', w} (reindexCommRingGeneral J' e O)).obj
              ((reindexMod J' e O).functor.obj M)).map
                ((reindexMod J' e O).functor.map g) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
  rw [expand, naturality]
  exact congrArg _ collapse

end DCAG.SheafOfModules.SiteEquivalenceDerivedTensor

end
