/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleLocalRingEtaleInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# The étale local ring under an étale morphism

## Main definitions

* `AlgebraicGeometry.Space.EtaleNeighborhood.postcomp`: Composition with an étale morphism `Y ⟶ X`,
  from the étale neighbourhoods of a point of `Y` to those of its image.
* `AlgebraicGeometry.Space.EtaleNeighborhood.ofSource`: the source of an étale morphism, as an étale
  neighbourhood of the image of a point.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.postcomp`: Composition with an étale morphism `Y ⟶
  X`, from the étale neighbourhoods of a point of `Y` to those of its image.
* `AlgebraicGeometry.Space.etaleLocalRingIsoOfIsEtale`: an étale morphism induces an isomorphism of
  étale local rings.

## Main results

* `AlgebraicGeometry.Space.EtaleNeighborhood.initial_postcomp`: Composition with an étale morphism
  is initial on étale neighbourhoods.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.postcomp_comp_ofSmallEtale`: Composition with an
  étale morphism is the same on étale neighbourhoods by charts and on all.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.initial_postcomp`: Composition with an étale
  morphism is initial on étale neighbourhoods.
* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.postcomp_op_comp_sections`: Composition with an
  étale morphism preserves the sections of the structure sheaf.

## References

* [Stacks Project, Tag 04JV](https://stacks.math.columbia.edu/tag/04JV)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The small étale neighbourhoods are initial among all étale neighbourhoods -/

/-! ### Postcomposition on the general étale neighbourhoods -/

/-- Composition with an étale morphism `Y ⟶ X`, from the étale neighbourhoods of a point of `Y` to
those of its image. -/
def EtaleNeighborhood.postcomp
    {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hX : IsAlgebraicSpace B S hS X) (φ : Y ⟶ X) (hφ : IsEtale B S hS φ)
    (y : GeometricPoint B S hS Y) :
    EtaleNeighborhood B S hS Y hY y ⥤
      EtaleNeighborhood B S hS X hX (geometricPointMap φ y) where
  obj A :=
    { space := A.space
      isAlgebraicSpace := A.isAlgebraicSpace
      toBase := A.toBase ≫ φ
      etale_toBase := isEtale_comp B S hS A.etale_toBase hφ
      point := A.point
      point_comp := congrArg (φ.app (Opposite.op y.val.siteObject)) A.point_comp }
  map f :=
    { hom := f.hom
      over := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) f.over)
      point_comp := f.point_comp }
  map_id _ := EtaleNeighborhood.Hom.ext rfl
  map_comp _ _ := EtaleNeighborhood.Hom.ext rfl

/-- The source of an étale morphism, as an étale neighbourhood of the image of a point. -/
def EtaleNeighborhood.ofSource
    {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hX : IsAlgebraicSpace B S hS X) (φ : Y ⟶ X) (hφ : IsEtale B S hS φ)
    (y : GeometricPoint B S hS Y) :
    EtaleNeighborhood B S hS X hX (geometricPointMap φ y) where
  space := Y
  isAlgebraicSpace := hY
  toBase := φ
  etale_toBase := hφ
  point := y.val.value
  point_comp := rfl

/-- An étale neighbourhood of the image with a morphism to `Y` over `X`, as an étale neighbourhood
of the point of `Y`. -/
private def EtaleNeighborhood.ofHomToSource
    {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hX : IsAlgebraicSpace B S hS X) (φ : Y ⟶ X) (hφ : IsEtale B S hS φ)
    (y : GeometricPoint B S hS Y) (W : EtaleNeighborhood B S hS X hX (geometricPointMap φ y))
    (g : W.space ⟶ Y) (hg : g ≫ φ = W.toBase)
    (hp : g.app (Opposite.op y.val.siteObject) W.point = y.val.value) :
    EtaleNeighborhood B S hS Y hY y where
  space := W.space
  isAlgebraicSpace := W.isAlgebraicSpace
  toBase := g
  etale_toBase := isEtale_of_isEtale_over B S hS W.isAlgebraicSpace hY hX g W.toBase φ
    W.etale_toBase hφ hg
  point := W.point
  point_comp := hp

/-- Composition with an étale morphism is initial on étale neighbourhoods. -/
theorem EtaleNeighborhood.initial_postcomp
    {Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hX : IsAlgebraicSpace B S hS X) (φ : Y ⟶ X) (hφ : IsEtale B S hS φ)
    (y : GeometricPoint B S hS Y) :
    (EtaleNeighborhood.postcomp B S hS hY hX φ hφ y).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ (fun M ↦ ?_) (fun {_ A} s s' ↦ ?_)
  · obtain ⟨W, a, b, -⟩ :=
      IsCofilteredOrEmpty.cone_objs M (EtaleNeighborhood.ofSource B S hS hY hX φ hφ y)
    exact ⟨EtaleNeighborhood.ofHomToSource B S hS hY hX φ hφ y W b.hom b.over b.point_comp,
           ⟨{ hom := a.hom
              over := a.over.trans b.over.symm
              point_comp := a.point_comp }⟩⟩
  · obtain ⟨W, e, he⟩ := IsCofilteredOrEmpty.cone_maps s s'
    exact ⟨EtaleNeighborhood.ofHomToSource B S hS hY hX φ hφ y W (e.hom ≫ A.toBase)
             ((Category.assoc _ _ _).trans e.over)
             ((congrArg (A.toBase.app (Opposite.op y.val.siteObject)) e.point_comp).trans
               A.point_comp),
           { hom := e.hom
             over := rfl
             point_comp := e.point_comp },
           EtaleNeighborhood.Hom.ext
             (congrArg EtaleNeighborhood.Hom.hom he :
               e.hom ≫ s.hom = e.hom ≫ s'.hom)⟩

/-! ### Postcomposition on the small étale neighbourhoods -/

/-- Composition with an étale morphism, on the étale neighbourhoods by charts. -/
def SmallEtaleNeighborhood.postcomp {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    SmallEtaleNeighborhood y ⥤ SmallEtaleNeighborhood (geometricPointMap φ.hom y) where
  obj A :=
    { chart := (smallEtalePostcomp B S hS φ hφ).obj A.chart
      point := A.point
      point_comp :=
        congrArg (φ.hom.app (Opposite.op y.val.siteObject)) A.point_comp }
  map f :=
    { hom := (smallEtalePostcomp B S hS φ hφ).map f.hom
      point_comp := f.point_comp }
  map_id A := SmallEtaleNeighborhood.Hom.ext
    ((smallEtalePostcomp B S hS φ hφ).map_id A.chart)
  map_comp f g := SmallEtaleNeighborhood.Hom.ext
    ((smallEtalePostcomp B S hS φ hφ).map_comp f.hom g.hom)

/-- Composition with an étale morphism is the same on étale neighbourhoods by charts and on all. -/
theorem SmallEtaleNeighborhood.postcomp_comp_ofSmallEtale {Y X : AlgebraicSpaces B S hS}
    (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    SmallEtaleNeighborhood.postcomp B S hS φ hφ y ⋙
        EtaleNeighborhood.ofSmallEtale X.2 (geometricPointMap φ.hom y) =
      EtaleNeighborhood.ofSmallEtale Y.2 y ⋙
        EtaleNeighborhood.postcomp B S hS Y.2 X.2 φ.hom hφ y :=
  rfl

/-- Composition with an étale morphism is initial on étale neighbourhoods by charts. -/
theorem SmallEtaleNeighborhood.initial_postcomp {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    (SmallEtaleNeighborhood.postcomp B S hS φ hφ y).Initial := by
  have h₂ := EtaleNeighborhood.initial_postcomp B S hS Y.2 X.2 φ.hom hφ y
  have h₃ : (SmallEtaleNeighborhood.postcomp B S hS φ hφ y ⋙
      EtaleNeighborhood.ofSmallEtale X.2 (geometricPointMap φ.hom y)).Initial := by
    rw [SmallEtaleNeighborhood.postcomp_comp_ofSmallEtale]
    infer_instance
  exact Functor.initial_of_comp_full_faithful _
    (EtaleNeighborhood.ofSmallEtale X.2 (geometricPointMap φ.hom y))

/-! ### The étale local ring is unchanged -/

/-- Composition with an étale morphism preserves the sections of the structure sheaf. -/
theorem SmallEtaleNeighborhood.postcomp_op_comp_sections {Y X : AlgebraicSpaces B S hS}
    (φ : Y ⟶ X) (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    (SmallEtaleNeighborhood.postcomp B S hS φ hφ y).op ⋙
        SmallEtaleNeighborhood.sections (x := geometricPointMap φ.hom y)
          (liftedStructurePresheaf B S hS X.1) =
      SmallEtaleNeighborhood.sections (x := y) (liftedStructurePresheaf B S hS Y.1) :=
  rfl

/-- An étale morphism induces an isomorphism of étale local rings. -/
noncomputable def etaleLocalRingIsoOfIsEtale {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    etaleLocalRing B S hS Y.1 y ≅
      etaleLocalRing B S hS X.1 (geometricPointMap φ.hom y) :=
  have := SmallEtaleNeighborhood.initial_postcomp B S hS φ hφ y
  HasColimit.isoOfNatIso
      (eqToIso (SmallEtaleNeighborhood.postcomp_op_comp_sections B S hS φ hφ y).symm) ≪≫
    Functor.Final.colimitIso (SmallEtaleNeighborhood.postcomp B S hS φ hφ y).op
      (SmallEtaleNeighborhood.sections (x := geometricPointMap φ.hom y)
        (liftedStructurePresheaf B S hS X.1))

end AlgebraicGeometry.Space

end
