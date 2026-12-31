/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBinaryProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite

/-!
# Binary products of étale charts

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.prodObj`: the product `U ×_F V` of two étale charts of `F`.
* `AlgebraicGeometry.Space.SmallEtale.prodFst`: the first projection of `prodObj`.
* `AlgebraicGeometry.Space.SmallEtale.prodSnd`: the second projection of `prodObj`.
* `AlgebraicGeometry.Space.SmallEtale.prodIsLimit`: the chart `U ×_F V` is the product of `U` and
  `V` in the small étale site.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.instHasBinaryProducts`: the small étale site of `F` has binary
  products.
* `AlgebraicGeometry.Space.smallEtaleRingedSite_hasBinaryProducts`: the category of the small étale
  ringed site has binary products.
* `AlgebraicGeometry.Space.smallEtaleRingedSite_essentiallySmall`: the category of the small étale
  ringed site is essentially small.
* `AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over`: Presheaves of abelian groups on
  the localizations of the small étale ringed site have sheafifications.

## References

* [Stacks Project, Tag 03EC](https://stacks.math.columbia.edu/tag/03EC)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

namespace SmallEtale

/-- The product `U ×_F V` of two étale charts of `F`. -/
noncomputable def prodObj (X Y : SmallEtale B S hS F) : SmallEtale B S hS F :=
  ⟨CostructuredArrow.mk (yoneda.map (X.property.rep.snd Y.obj.hom) ≫ Y.obj.hom),
    etale_comp_of_scheme B S hS _ Y.obj.hom
      (X.property.property_snd Y.obj.hom) Y.property⟩

/-- The first projection of `prodObj`. -/
noncomputable def prodFst (X Y : SmallEtale B S hS F) : prodObj B S hS F X Y ⟶ X :=
  ObjectProperty.homMk (CostructuredArrow.homMk (X.property.rep.fst' Y.obj.hom)
    (X.property.rep.isPullback' Y.obj.hom).w)

/-- The second projection of `prodObj`. -/
noncomputable def prodSnd (X Y : SmallEtale B S hS F) : prodObj B S hS F X Y ⟶ Y :=
  ObjectProperty.homMk (CostructuredArrow.homMk (X.property.rep.snd Y.obj.hom) rfl)

/-- The chart `U ×_F V` is the product of `U` and `V` in the small étale site. -/
noncomputable def prodIsLimit (X Y : SmallEtale B S hS F) :
    IsLimit (BinaryFan.mk (prodFst B S hS F X Y) (prodSnd B S hS F X Y)) := by
  refine BinaryFan.isLimitMk (fun s ↦ ObjectProperty.homMk (CostructuredArrow.homMk
    (X.property.rep.lift' (s.fst : s.pt ⟶ X).hom.left (s.snd : s.pt ⟶ Y).hom.left
      ((CostructuredArrow.w (s.fst : s.pt ⟶ X).hom).trans
        (CostructuredArrow.w (s.snd : s.pt ⟶ Y).hom).symm)) ?_)) ?_ ?_ ?_
  · change yoneda.map _ ≫ yoneda.map (X.property.rep.snd Y.obj.hom) ≫ Y.obj.hom = _
    rw [← Functor.map_comp_assoc, Functor.relativelyRepresentable.lift'_snd]
    exact CostructuredArrow.w (s.snd : s.pt ⟶ Y).hom
  · intro s
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
    exact Functor.relativelyRepresentable.lift'_fst _ _ _ _
  · intro s
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ?_)
    exact Functor.relativelyRepresentable.lift'_snd _ _ _ _
  · intro s m h₁ h₂
    have e₁ : m.hom.left ≫ X.property.rep.fst' Y.obj.hom = (s.fst : s.pt ⟶ X).hom.left :=
      congrArg (fun f : s.pt ⟶ X ↦ f.hom.left) h₁
    have e₂ : m.hom.left ≫ X.property.rep.snd Y.obj.hom = (s.snd : s.pt ⟶ Y).hom.left :=
      congrArg (fun f : s.pt ⟶ Y ↦ f.hom.left) h₂
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
      (Functor.relativelyRepresentable.hom_ext' _ ?_ ?_))
    · exact e₁.trans (Functor.relativelyRepresentable.lift'_fst _ _ _ _).symm
    · exact e₂.trans (Functor.relativelyRepresentable.lift'_snd _ _ _ _).symm

/-- The small étale site of `F` has binary products. -/
instance instHasBinaryProducts : HasBinaryProducts (SmallEtale B S hS F) :=
  have : ∀ {X Y : SmallEtale B S hS F}, HasLimit (pair X Y) := fun {X Y} ↦
    ⟨_, prodIsLimit B S hS F X Y⟩
  hasBinaryProducts_of_hasLimit_pair _

end SmallEtale

/-- The category of the small étale ringed site has binary products. -/
instance smallEtaleRingedSite_hasBinaryProducts (hF : IsAlgebraicSpace B S hS F) :
    HasBinaryProducts (smallEtaleRingedSite B S hS F hF).C := by
  change HasBinaryProducts (SmallEtale B S hS F)
  infer_instance

/-- The category of the small étale ringed site is essentially small. -/
theorem smallEtaleRingedSite_essentiallySmall (hF : IsAlgebraicSpace B S hS F) :
    EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
  change EssentiallySmall.{u} (SmallEtale B S hS F)
  infer_instance

/-- Presheaves of abelian groups on the localizations of the small étale ringed site have
sheafifications. -/
instance smallEtaleRingedSite_hasSheafify_over (hF : IsAlgebraicSpace B S hS F) :
    ∀ U : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over U) AddCommGrpCat.{u} := by
  change ∀ U : SmallEtale B S hS F,
    HasSheafify ((SmallEtale.topology B S hS F).over U) AddCommGrpCat.{u}
  infer_instance

end AlgebraicGeometry.Space

end
