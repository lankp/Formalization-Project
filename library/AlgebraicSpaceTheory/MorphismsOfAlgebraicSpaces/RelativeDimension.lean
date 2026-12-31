/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.BaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.CohenMacaulayRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.JacobsonPoints.Tfae
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Morphisms of bounded relative dimension

A morphism of algebraic spaces has relative dimension at most `d` if it has so at every point. Let
`X ⟶ Y ⟶ Z` be morphisms of algebraic spaces with `X ⟶ Y` locally quasi-finite. A point of `X` and
its image in `Y` have the same transcendence degree over `Z`.

## References

* [Stacks Project, Tag 02NJ](https://stacks.math.columbia.edu/tag/02NJ)
* [Stacks Project, Tag 04N5](https://stacks.math.columbia.edu/tag/04N5)
* [Stacks Project, Tag 04NL](https://stacks.math.columbia.edu/tag/04NL)
* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
* [Stacks Project, Tag 06LR](https://stacks.math.columbia.edu/tag/06LR)
* [Stacks Project, Tag 06RX](https://stacks.math.columbia.edu/tag/06RX)
* [Stacks Project, Tag 0AFE](https://stacks.math.columbia.edu/tag/0AFE)
* [Stacks Project, Tag 0AFH](https://stacks.math.columbia.edu/tag/0AFH)
* [Stacks Project, Tag 0ECY](https://stacks.math.columbia.edu/tag/0ECY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Relative dimension -/

/-- The relative dimension of `f` at `x` is at most `d`. -/
abbrev HasRelativeDimensionLEAt (d : ℕ) (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (x : points B S hS F) : Prop :=
  ∃ e : ℕ, e ≤ d ∧ HasRelativeDimensionAt (e : ℕ∞) B S hS f x

/-- A morphism of algebraic spaces has *relative dimension at most `d`* if it has so at every point
of its source. -/
@[stacks 06LR "part (1): relative dimension at most d"]
abbrev HasRelativeDimensionLE (d : ℕ) (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) : Prop :=
  ∀ x : points B S hS F, HasRelativeDimensionLEAt d B S hS f x

end AlgebraicGeometry.Space

namespace AlgebraicGeometry

/-! ### Residue fields of locally quasi-finite morphisms -/

/-- A locally quasi-finite morphism of schemes induces finite extensions of residue fields. -/
theorem residueField_module_finite_of_locallyQuasiFinite
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] (x : X) :
    let _ := (f.residueFieldMap x).hom.toAlgebra
    Module.Finite (Y.residueField (f x)) (X.residueField x) := by
  let R : Type u := Y.presheaf.stalk (f x)
  let A : Type u := X.presheaf.stalk x
  let φ : R →+* A := (f.stalkMap x).hom
  let : Algebra R A := φ.toAlgebra
  let : Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    (IsLocalRing.ResidueField.map φ).toAlgebra
  have : Algebra.QuasiFinite R A :=
    RingHom.quasiFinite_algebraMap.mp (Scheme.Hom.quasiFiniteAt f x)
  have : IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.QuasiFinite R (IsLocalRing.ResidueField A) := .trans R A _
  have : Algebra.QuasiFinite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) :=
    .of_restrictScalars R _ _
  exact (Module.Finite.of_quasiFinite :
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A))

/-- Let `p : A ⟶ B` and `q : B ⟶ C` be morphisms of schemes with `p` locally quasi-finite, and let
`x` be a point of `A`. The residue fields at `x` and at `p x` have the same transcendence degree
over the residue field at `q (p x)`. -/
theorem trdeg_residueField_eq_of_locallyQuasiFinite
    {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C) [LocallyQuasiFinite p] (x : A) :
    let _ : Algebra (C.residueField (q (p x))) (A.residueField x) :=
      ((p ≫ q).residueFieldMap x).hom.toAlgebra
    let _ : Algebra (C.residueField (q (p x))) (B.residueField (p x)) :=
      (q.residueFieldMap (p x)).hom.toAlgebra
    Algebra.trdeg (C.residueField (q (p x))) (A.residueField x) =
      Algebra.trdeg (C.residueField (q (p x))) (B.residueField (p x)) := by
  let K := C.residueField (q (p x))
  let K' := B.residueField (p x)
  let L := A.residueField x
  let : Algebra K' L := (p.residueFieldMap x).hom.toAlgebra
  let : Algebra K K' := (q.residueFieldMap (p x)).hom.toAlgebra
  let : Algebra K L := ((p ≫ q).residueFieldMap x).hom.toAlgebra
  have : IsScalarTower K K' L := IsScalarTower.of_algebraMap_eq' (by
    ext a
    change ((p ≫ q).residueFieldMap x).hom a =
      (p.residueFieldMap x).hom ((q.residueFieldMap (p x)).hom a)
    rw [Scheme.residueFieldMap_comp]
    rfl)
  have : Module.Finite K' L := residueField_module_finite_of_locallyQuasiFinite p x
  have : Algebra.IsAlgebraic K' L := Algebra.IsAlgebraic.of_finite K' L
  simpa [show Algebra.trdeg K' L = 0 from trdeg_eq_zero] using (trdeg_add_eq K K' (A := L)).symm

namespace MorphismOfGerms

/-- Let `h = p ≫ q` be morphisms of schemes with `p` locally quasi-finite. The germs of `h` at `x`
and of `q` at `p x` have the same transcendence degree. -/
theorem hasResidueFieldTranscendenceDegree_comp_iff_of_locallyQuasiFinite (r : ℕ∞)
    {A B C : Scheme.{u}} (h : A ⟶ C) (p : A ⟶ B) (q : B ⟶ C) (hh : h = p ≫ q)
    [LocallyQuasiFinite p] (x : A) (y : B) (hy : p x = y) :
    HasResidueFieldTranscendenceDegree r (ofSchemeHom h x) ↔
      HasResidueFieldTranscendenceDegree r (ofSchemeHom q y) := by
  subst hy hh
  rw [hasResidueFieldTranscendenceDegree_ofSchemeHom_iff,
    hasResidueFieldTranscendenceDegree_ofSchemeHom_iff]
  exact Iff.of_eq (congrArg (fun c : Cardinal ↦ Cardinal.toENat c = r)
    (trdeg_residueField_eq_of_locallyQuasiFinite p q x))

end MorphismOfGerms

namespace Space

/-! ### Transcendence degree of points of algebraic spaces -/

/-- The transcendence degree at a point can be read on any étale chart at the point. -/
private theorem holdsOnEveryEtaleChartAtPoint_hasResidueFieldTranscendenceDegree_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (r : ℕ∞)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} {x : points B S hS F}
    (c : EtaleChartAtPoint B S hS f x) :
    HoldsOnEveryEtaleChartAtPoint B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r) f x ↔
    MorphismOfGerms.HasResidueFieldTranscendenceDegree r
      (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
        (c.sourcePoint B S hS)) :=
  holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS _
    (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget r) f x c

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces with `f` locally quasi-finite.
The transcendence degree of a point `x` of `X` over its image in `Z` is that of `f x`. -/
@[stacks 06RX]
theorem hasTranscendenceDegreeAt_comp_iff_of_isLocallyQuasiFinite
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsLocallyQuasiFinite B S hS f) (x : points B S hS X) (r : ℕ∞) :
    HasTranscendenceDegreeAt B S hS (f ≫ g) x r ↔
      HasTranscendenceDegreeAt B S hS g (pointsMap B S hS X f x) r := by
  classical
  obtain ⟨U, V, W, a, b, c, α, β, u, v, w, _haSurj, haEt, _hbSurj, hbEt, _hcSurj, _hcEt,
    hcommF, _hcommG, _hau, hαu, _hβv, _hvb, _hwc, _hdF, _hdG, _hdC, _htrF, htrG, htrComp⟩ :=
    exists_compatible_etale_charts_comp B S hS hX hY hZ f g x
  rw [htrComp r, htrG r]
  clear _htrF htrG htrComp _hdF _hdG _hdC
  obtain ⟨p, rfl⟩ := Quot.exists_rep u
  subst hαu
  set T := BigFppfOver.toScheme B S hS
  let pV := FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map α) p
  let t : Spec (.of p.carrier) := IsLocalRing.closedPoint p.carrier
  let c₁ := etaleChartAtPointOfId B S hS U W (α ≫ β) p t
  let c₂ := etaleChartAtPointOfId B S hS V W β pV t
  change HoldsOnEveryEtaleChartAtPoint B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r) (yoneda.map (α ≫ β))
      (p.class B S hS (yoneda.obj U)) ↔
    HoldsOnEveryEtaleChartAtPoint B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r) (yoneda.map β)
      (pV.class B S hS (yoneda.obj V))
  rw [holdsOnEveryEtaleChartAtPoint_hasResidueFieldTranscendenceDegree_iff B S hS r c₁,
    holdsOnEveryEtaleChartAtPoint_hasResidueFieldTranscendenceDegree_iff B S hS r c₂]
  have hlqf : LocallyQuasiFinite (T.map α) := (hf U V a b α haEt hbEt hcommF).2
  have hy : (T.map α) ((T.map p.value) t) = (T.map pV.value) t := by
    exact (congrArg (fun k : T.obj p.siteObject ⟶ T.obj V ↦ k t) (T.map_comp p.value α)).symm
  exact MorphismOfGerms.hasResidueFieldTranscendenceDegree_comp_iff_of_locallyQuasiFinite r
    (T.map (α ≫ β)) (T.map α) (T.map β) (T.map_comp α β) _ _ hy

end Space

end AlgebraicGeometry

end
