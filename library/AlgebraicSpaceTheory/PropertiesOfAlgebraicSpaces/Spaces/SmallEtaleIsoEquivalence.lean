/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleIsoEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The small étale sites of isomorphic algebraic spaces

An isomorphism $e \colon X \cong Y$ of algebraic spaces gives an equivalence of small étale sites,
under which the structure sheaves correspond.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleIsoEquivalence`: the equivalence of sites.
* `AlgebraicGeometry.Space.smallEtaleIsoStructureMap` and
  `AlgebraicGeometry.Space.smallEtaleIsoStructureMapInverse`: the identifications of the structure
  sheaves.

## References

* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- The morphism of presheaves which underlies an isomorphism of algebraic spaces is an isomorphism.
-/
instance isIso_hom_hom_of_iso : IsIso e.hom.hom :=
  Iso.isIso_hom ((ObjectProperty.ι _).mapIso e)

/-- An isomorphism of algebraic spaces is étale. -/
theorem isEtale_hom_hom_of_iso : IsEtale B S hS e.hom.hom :=
  isEtale_of_isIso B S hS e.hom.hom

/-- The equivalence of the small étale sites of isomorphic algebraic spaces, given by composition of
étale charts with the isomorphism. -/
def smallEtaleIsoEquivalence : SmallEtale B S hS X.1 ≌ SmallEtale B S hS Y.1 :=
  Equivalence.mk'
    (smallEtalePostcomp B S hS e.hom (isEtale_hom_hom_of_iso B S hS e))
    (smallEtalePostcomp B S hS e.inv (isEtale_hom_hom_of_iso B S hS e.symm))
    (NatIso.ofComponents
      (fun V ↦ ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) (by
        simp [smallEtalePostcomp])))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        ext
        simp [smallEtalePostcomp]))
    (NatIso.ofComponents
      (fun V ↦ ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) (by
        simp [smallEtalePostcomp])))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        ext
        simp [smallEtalePostcomp]))
    (fun V ↦ by
      apply ObjectProperty.hom_ext
      ext
      simp [smallEtalePostcomp])

/-- The functor of `smallEtaleIsoEquivalence` is the composition of étale charts with $e$. -/
@[simp]
theorem smallEtaleIsoEquivalence_functor :
    (smallEtaleIsoEquivalence B S hS e).functor =
      smallEtalePostcomp B S hS e.hom (isEtale_hom_hom_of_iso B S hS e) :=
  rfl

/-- The inverse functor of `smallEtaleIsoEquivalence` is the composition of étale charts with
$e^{-1}$. -/
@[simp]
theorem smallEtaleIsoEquivalence_inverse :
    (smallEtaleIsoEquivalence B S hS e).inverse =
      smallEtalePostcomp B S hS e.inv (isEtale_hom_hom_of_iso B S hS e.symm) :=
  rfl

/-- The equivalence of small étale sites is continuous. -/
instance isContinuous_smallEtaleIsoEquivalence_functor :
    (smallEtaleIsoEquivalence B S hS e).functor.IsContinuous
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
  smallEtalePostcomp_isContinuous B S hS e.hom (isEtale_hom_hom_of_iso B S hS e)

/-- The inverse of the equivalence of small étale sites is continuous. -/
instance isContinuous_smallEtaleIsoEquivalence_inverse :
    (smallEtaleIsoEquivalence B S hS e).inverse.IsContinuous
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  smallEtalePostcomp_isContinuous B S hS e.inv (isEtale_hom_hom_of_iso B S hS e.symm)

/-- The equivalence of small étale sites is continuous for the topologies of the ringed sites. -/
instance isContinuous_smallEtaleIsoEquivalence_functor_ringedSite :
    (smallEtaleIsoEquivalence B S hS e).functor.IsContinuous
      (smallEtaleRingedSite B S hS X.1 X.2).J (smallEtaleRingedSite B S hS Y.1 Y.2).J :=
  smallEtalePostcomp_isContinuous B S hS e.hom (isEtale_hom_hom_of_iso B S hS e)

/-- The inverse of the equivalence of small étale sites is continuous for the topologies of the
ringed sites. -/
instance isContinuous_smallEtaleIsoEquivalence_inverse_ringedSite :
    (smallEtaleIsoEquivalence B S hS e).inverse.IsContinuous
      (smallEtaleRingedSite B S hS Y.1 Y.2).J (smallEtaleRingedSite B S hS X.1 X.2).J :=
  smallEtalePostcomp_isContinuous B S hS e.inv (isEtale_hom_hom_of_iso B S hS e.symm)

/-- The map from $\mathcal O_X$ to the direct image of $\mathcal O_Y$ along the equivalence of small
étale sites. It is the identity on sections. -/
def smallEtaleIsoStructureMap :
    DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O ⟶
      ((smallEtaleIsoEquivalence B S hS e).functor.sheafPushforwardContinuous RingCat.{u}
        (smallEtaleRingedSite B S hS X.1 X.2).J (smallEtaleRingedSite B S hS Y.1 Y.2).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) where
  hom := 𝟙 _

/-- The map from $\mathcal O_Y$ to the direct image of $\mathcal O_X$ along the inverse equivalence
of small étale sites. It is the identity on sections. -/
def smallEtaleIsoStructureMapInverse :
    DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O ⟶
      ((smallEtaleIsoEquivalence B S hS e).inverse.sheafPushforwardContinuous RingCat.{u}
        (smallEtaleRingedSite B S hS Y.1 Y.2).J (smallEtaleRingedSite B S hS X.1 X.2).J).obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) where
  hom := 𝟙 _

/-- The map from $\mathcal O_X$ to the direct image of $\mathcal O_Y$ is an isomorphism. -/
instance isIso_smallEtaleIsoStructureMap : IsIso (smallEtaleIsoStructureMap B S hS e) :=
  ⟨⟨⟨𝟙 _⟩, rfl, rfl⟩⟩

/-- The map from $\mathcal O_Y$ to the direct image of $\mathcal O_X$ is an isomorphism. -/
instance isIso_smallEtaleIsoStructureMapInverse :
    IsIso (smallEtaleIsoStructureMapInverse B S hS e) :=
  ⟨⟨⟨𝟙 _⟩, rfl, rfl⟩⟩

/-- The two maps of structure sheaves compose to the map induced by the counit of the equivalence.
-/
theorem smallEtaleIsoStructureMap_counit :
    Functor.whiskerRight (NatTrans.op (smallEtaleIsoEquivalence B S hS e).counit)
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj =
      (smallEtaleIsoStructureMapInverse B S hS e).hom ≫
        (smallEtaleIsoEquivalence B S hS e).inverse.op.whiskerLeft
          (smallEtaleIsoStructureMap B S hS e).hom := by
  ext : 2
  exact rfl

/-- The two maps of structure sheaves and the map induced by the unit of the equivalence compose to
the identity. -/
theorem smallEtaleIsoStructureMap_unit :
    (smallEtaleIsoStructureMap B S hS e).hom ≫
        (smallEtaleIsoEquivalence B S hS e).functor.op.whiskerLeft
          (smallEtaleIsoStructureMapInverse B S hS e).hom ≫
        Functor.whiskerRight (NatTrans.op (smallEtaleIsoEquivalence B S hS e).unit)
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj =
      𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj := by
  ext : 2
  exact rfl

end AlgebraicGeometry.Space
