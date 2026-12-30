/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackOfRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
public import Preliminaries.DerivedCategories.LeftDerivedCounitCommShift
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
import all Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects

/-!
# Derived pullback along a morphism of ringed topoi

Let `f : (Sh(C), 𝒪) ⟶ (Sh(C'), 𝒪')` be a morphism of ringed topoi.  Tag 06YY asserts that
degreewise pullback has a left derived functor

`Lf^* : D(𝒪') ⟶ D(𝒪)`

which is *exact* as a functor of triangulated categories, and that `Lf^* 𝒦^• = f^* 𝒦^•` for a
K-flat complex `𝒦^•` with flat terms, in particular for a bounded above complex of flat
`𝒪'`-modules.

The derived functor itself,
  `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback`, and its canonical
    comparison
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison` with degreewise
  pullback are already built in
Chapter 21, Section 19, from a resolving datum whose resolving half is discharged by Tag 06YS.
What this file adds is the rest of 06YY: the compatibility of the derived pullback with the
shift, its *exactness*, and the two computation statements.

Everything here is relative to the single hypothesis
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.PullbackInvertsQuasiIso f
  DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` — that degreewise pullback
carries a quasi-isomorphism between K-flat complexes of `𝒪'`-modules to an isomorphism of
`D(𝒪)`.  That hypothesis is exactly the input the source obtains from Tags 0G7E and 06YT, or, in
the other route the source offers, from Tags 0G7C and 0G6R.  **The second route now closes**, in
`library/Preliminaries/CohomologyOnSites/DerivedPullback/DerivedPullbackExistence.lean`,
whose `pullbackInvertsQuasiIso_isKFlat` discharges the hypothesis for every morphism of ringed
topoi and where the unconditional forms of the clauses below carry the tag.  It is still a
parameter here, because the reduction to Tag 0G6R is downstream of this file in the import
order and because the results below hold along any morphism with the resolving property,
whether or not its underlying continuous functor is a morphism of sites.  So
`derivedPullback_commShift`,
`derivedPullback_isTriangulated` and the two `isIso_derivedPullbackComparison_app_*` results
below are the whole of 06YY once it is supplied.  Nothing else is left over:
`derivedPullback_isTriangulated` is the conclusion "there exists an exact functor `Lf^*`", and
the computation statements are "`Lf^* 𝒦^• = f^* 𝒦^•`" in the form of invertibility of the
canonical comparison.

## Main definitions

* `DCAG.Sheaves.RingedToposDerivedPullback.derivedPullbackComparisonCommShift` is the
  compatibility of the canonical
  comparison with the commutation of `Lf^*` with the shift.

## Main results

* `DCAG.Sheaves.RingedToposDerivedPullback.isKFlat_mappingCone`: the mapping cone of a morphism
  between K-flat complexes
  with flat terms is again K-flat with flat terms.
* `DCAG.Sheaves.RingedToposDerivedPullback.derivedPullback_commShift`: `Lf^*` commutes with the
  shift.
* `DCAG.Sheaves.RingedToposDerivedPullback.derivedPullback_isTriangulated`: **the exactness
  assertion of Tag 06YY.**
  `Lf^*` is an exact functor of triangulated categories.
* `DCAG.Sheaves.RingedToposDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat_of_flat`:
  **the computation
  assertion of Tag 06YY.**  The canonical comparison `Lf^* 𝒦^• ⟶ f^* 𝒦^•` is invertible for a
  K-flat complex `𝒦^•` with flat terms, which is the form the source states.
* `isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat`: the same for a
  bounded above complex of flat `𝒪'`-modules, by Tag 06YQ.
* `DCAG.Sheaves.RingedToposDerivedPullback.pullbackInvertsQuasiIso_isKFlat_of_exact`: the
  hypothesis carried through this
  file is satisfiable — it holds along every morphism whose degreewise pullback is exact.

## Implementation notes

*Why the hypothesis is carried here even though it is now discharged.*  The source's proof of 06YY
  applies the
general criterion of Derived Categories, Lemma 06XN to the class of K-flat complexes with flat
terms.  Condition (1) of that criterion — that the class resolves every complex — is Tag 06YS
and is proved (`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat`).
  Condition (2) is that `f^*` carries a
quasi-isomorphism between members of the class to a quasi-isomorphism, and the source obtains
it by writing `f^* = (f^{-1}-) ⊗_{f^{-1}𝒪'} 𝒪`, using exactness of `f^{-1}`, stability of
K-flatness under pullback (Tag 0G7E) and Tag 06YT.  Tag 06YT has no declaration anywhere in the
tree, and Tag 0G7E is in the tree only as
  `DCAG.Sheaves.DerivedPullback.KFlatPullback.kFlat_pullbackComplex`, conditional on
`f.u.IsMorphismOfSites` together with its three named predicates, of which `CyclesIsFlat`
(Tag 0G7C) is discharged unconditionally by
`DCAG.Sheaves.DerivedPullback.KFlatPullback.cyclesIsFlat`, `PullbackPreservesIsFlat`
(Tag 05VD) by `AlgebraicGeometry.RingedToposSiteHom.pullbackPreservesIsFlat` and
`PullbackPreservesShortExact` (Tag 0G6R) by
`AlgebraicGeometry.RingedToposSiteHom.pullbackPreservesShortExact`, both in
`library/Preliminaries/ModulesOnSites/FlatMorphisms/PullbackPreservesFlatness.lean`.  The
route through 0G7C and 0G6R therefore closes, and condition (2) follows — but only downstream of
this file, so condition (2) is still the parameter `hinv` here, in the spelling Chapter 21,
Section 19 already uses for it.  Note that 0G7E states K-flatness with
`DCAG.SheafOfModules.KFlat`, which `DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor`
  identifies with the
spelling `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` uses here.

*The class is K-flatness together with flatness of the terms.*
  `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` is the
conjunction, which is the class Tag 06YS resolves by and the class Tag 0G7E's argument consumes.
The cone-closure step is therefore `isKFlat_mappingCone` and **not** an
`IsTriangulatedClosed₃`: termwise flatness is not invariant under homotopy equivalence, so the
abstract third vertex of a distinguished triangle of `K(𝒪')` need not have flat terms even when
the first two do.  `derivedPullback_isTriangulated` consequently builds its triangle as the
mapping-cone triangle of a representative `(P.ι.map a.hom).out` of the morphism supplied by
essential surjectivity, rather than from `Pretriangulated.distinguished_cocone_triangle`; the
identification of the two first maps is `HomotopyCategory.quotient_map_out`.  This is the one
place where flatness of a binary biproduct of flat sheaves of modules is needed, which is
`DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize`.

*The comparison's compatibility with shifts is not in the library at the generality needed.*
`DCAG.PseudoCoherence.leftDerivedCommShift` makes a total left derived functor commute
with the shift, but `Functor.isTriangulated_of_rightExtension` also wants the counit to be
compatible with that commutation, and the only copy of that statement,
`leftDerivedCommShift_compatibility` in
`library/Preliminaries/MoreOnAlgebra/Tor/DerivedExtensionScalars.lean`,
is `private`.  The abstract statement this file needs is
`CategoryTheory.Functor.IsLeftDerivedFunctor.natTrans_commShift` of
`Preliminaries.DerivedCategories.LeftDerivedCounitCommShift`, which is imported
rather than copied.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.Sheaves.RingedToposDerivedPullback

/-! ### Derived pullback for a morphism of ringed topoi -/

universe w

attribute [local instance] HasDerivedCategory.standard

section MappingCone

universe v₁ u₁ w₁

variable {Y : RingedTopos.{v₁, u₁, w₁}}
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [HasSheafify Y.J AddCommGrpCat.{w₁}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]

omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- **The class of K-flat complexes with flat terms is stable under mapping cones.**  If
`φ : K ⟶ L` is a morphism of complexes of `𝒪'`-modules whose source and target are K-flat with
flat terms, then so is its mapping cone.

K-flatness of the cone is `CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang` at the
mapping-cone triangle.  Flatness of its terms is
  `DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize`, since the degree
`i` term of the cone is `K^{i+1} ⊞ L^i` by
`HomologicalComplex.homotopyCofiber.XIsoBiprod`.

**The statement cannot be made about the abstract third vertex of a distinguished triangle.**
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` asks for flatness of the *terms*,
  and a homotopy equivalence does not
preserve that — a contractible complex with non-flat terms is isomorphic in `K(𝒪')` to the zero
complex.  So the class is closed under cones of morphisms of complexes while **not** being an
`ObjectProperty.IsTriangulatedClosed₃`, and `derivedPullback_isTriangulated` below is written
with the mapping-cone triangle of a representative rather than with an abstract cocone.

**Universes.**  The three universes of the target ringed topos are independent, matching
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` itself, so that the statement
applies at `RingedTopos.{u, u + 1, u}` — the shape of
`AlgebraicGeometry.Space.smallEtaleRingedTopos`.  Nothing in the argument sees the site: the
cone's K-flatness is a statement about a distinguished triangle in an abstract abelian
category, and the flatness of `K^{i+1} ⊞ L^i` is
`DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize`, which reads the colimit
preservation of `⊗_𝒪` off Stacks 05NB rather than off the monoidal closed structure of
`Mod(𝒪)` and so needs no relation between the module universe and the site. -/
theorem isKFlat_mappingCone
    {K L : CochainComplex (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ}
    (φ : K ⟶ L)
    (h₁ : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    (h₂ : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L)) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone φ)) := by
  refine ⟨CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang _ _ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) h₁.1 h₂.1, fun i => ?_⟩
  have := HomologicalComplex.HasHomotopyCofiber.hasBinaryBiproduct φ i (i + 1) rfl
  exact DCAG.SheafOfModules.FlatCoproduct.isFlat_of_iso_ofSize Y.O
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl).symm
    (DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize Y.O _ _
      (h₁.2 (i + 1)) (h₂.2 i))

end MappingCone

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposSiteHom X Y)

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- **The hypothesis is satisfiable.**  Along a morphism of ringed topoi whose degreewise
pullback is exact, pullback inverts *every* quasi-isomorphism, hence in particular the ones
between K-flat complexes.  So the hypothesis carried through this file is not vacuous, and the
results below have content at every such morphism. -/
theorem pullbackInvertsQuasiIso_isKFlat_of_exact
    [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos] :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.PullbackInvertsQuasiIso f
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)) :=
  fun s hs _ _ ↦
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.pullbackInvertsQuasiIso_top
      f s hs trivial trivial

variable [(DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.pullbackOnHomotopy
  f).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (ComplexShape.up ℤ))]

/-- **Tag 06YY, compatibility with shifts.**  The derived pullback commutes with the shift
functors of the two derived categories. -/
@[stacks 06YY "compatibility with shifts"]
noncomputable instance derivedPullback_commShift :
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f)
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) ℤ

/-- The canonical comparison is compatible with `derivedPullback_commShift`. -/
instance derivedPullbackComparisonCommShift :
    NatTrans.CommShift
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f) ℤ :=
  Functor.IsLeftDerivedFunctor.natTrans_commShift
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f)
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) ℤ

variable (hinv : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.PullbackInvertsQuasiIso f
  (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)))

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
include hinv in
/-- **Tag 06YY, the computation.**  The canonical comparison `Lf^* 𝒦^• ⟶ f^* 𝒦^•` is
invertible at a K-flat complex of `𝒪'`-modules with flat terms: the derived pullback of such a
complex is computed by degreewise pullback.  This is the form the source states.

The flatness of the terms enters only through the resolving class
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat`, which is K-flatness *and*
  termwise flatness. -/
theorem isIso_derivedPullbackComparison_app_of_kFlat_of_flat
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (hK :
      letI := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{w, w, w, w, w} Y.O
      @CochainComplex.KFlatBifunctor.KFlat
        (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (DCAG.SheafOfModules.Tensor.sheafTensor.{w, w, w, w, w} Y.O)
        (DCAG.SheafOfModules.Tensor.sheafTensor_additive.{w, w, w, w, w} Y.O)
        (DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{w, w, w, w, w} Y.O)
        inferInstance K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) :
    IsIso ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  let := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{w, w, w, w, w} Y.O
  LeftDerivedByResolutions.isIso_app_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ))
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y))
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.pullbackOnHomotopy f) hinv
      DerivedCategory.Qh
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f)
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f) _
      ⟨hK, hflat⟩

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
include hinv in
/-- **Tag 06YY, the computation on bounded above complexes of flat modules.**  A bounded above
complex of flat `𝒪'`-modules is K-flat by Tag 06YQ, so its derived pullback is computed by
degreewise pullback. -/
theorem isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) :
    IsIso ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  let := DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{w, w, w, w, w} Y.O
  isIso_derivedPullbackComparison_app_of_kFlat_of_flat f hinv K
    (DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat Y.O K hbound hflat) hflat

omit [X.J.HasSheafCompose (forget₂ CommRingCat RingCat)]
    [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
include hinv in
/-- **Tag 06YY, exactness.**  The derived pullback is an exact functor of triangulated
categories: every morphism of `D(𝒪')` is, up to isomorphism, the image of a morphism between
K-flat complexes, the cone of such a morphism is again K-flat by
`isKFlat_isTriangulatedClosed₃`, and the canonical comparison is invertible there. -/
theorem derivedPullback_isTriangulated :
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f).IsTriangulated := by
  let W := HomotopyCategory.quasiIso
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)
  let P : ObjectProperty (HomotopyCategory
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)) :=
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y)
  have : (Functor.RightAcyclicCriterion.inclusionLocalizerMorphism W P).HasLeftResolutions :=
    fun M => by
      obtain ⟨K, hK, s, hs⟩ :=
        DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat (Y := Y) M
      exact ⟨{ X₁ := ⟨K, hK⟩, w := s, hw := hs }⟩
  have := LeftDerivedByResolutions.isLocalizedEquivalence_inclusionLocalizerMorphism W P
  have := LeftDerivedByResolutions.hasRightCalculusOfFractions_inverseImage_ι W P
  have : (P.ι ⋙ DerivedCategory.Qh).IsLocalization (W.inverseImage P.ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      (Functor.RightAcyclicCriterion.inclusionLocalizerMorphism W P) DerivedCategory.Qh
  have := Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions
    (P.ι ⋙ DerivedCategory.Qh) (W.inverseImage P.ι)
  have hiso : ∀ M, P M → IsIso
      ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison
        f).app M) :=
    fun M hM => isIso_derivedPullbackComparison_app_of_kFlat_of_flat f hinv M.as hM.1 hM.2
  apply Functor.isTriangulated_of_rightExtension
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f)
    (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackComparison f)
  intro K L g
  obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (P.ι ⋙ DerivedCategory.Qh).mapArrow) (Arrow.mk g)
  exact ⟨CochainComplex.mappingCone.triangleh (P.ι.map a.hom).out,
    HomotopyCategory.mappingCone_triangleh_distinguished _, hiso _ a.left.property,
    hiso _ a.right.property,
    hiso _ (isKFlat_mappingCone (P.ι.map a.hom).out a.left.property a.right.property),
    ⟨eqToIso (congrArg (fun m => Arrow.mk (DerivedCategory.Qh.map m))
      (HomotopyCategory.quotient_map_out (P.ι.map a.hom))) ≪≫ ea⟩⟩

omit [Y.J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- **A right adjoint of the derived pullback preserves boundedness below**, as soon as the
derived pullback preserves boundedness above. `D^{≥n}` is the right orthogonal of `D^{≤n-1}`,
and a morphism from an object `L` of `D^{≤n-1}` into `Rf_*K` is adjoint to a morphism
`Lf^*L ⟶ K` with `Lf^*L` again in `D^{≤n-1}`, hence zero.

The derived adjunction is produced in two ways in this development — from exactness of
degreewise pullback (`pullbackInvertsQuasiIso_isKFlat_of_exact`) and from `f` being a morphism
of sites — and the argument is the same for both, so it is stated here with the adjunction and
the boundedness-above statement as hypotheses. -/
theorem isGE_derivedPushforward_obj_of_adjunction
    [(DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f).IsTriangulated]
    (adj : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f ⊣
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPushforward f)
    (hLE : ∀ (L : DerivedCategory
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) (m : ℤ), L.IsLE m →
      ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullback f).obj L).IsLE m)
    (K : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (n : ℤ) (hK : K.IsGE n) :
    ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPushforward f).obj
      K).IsGE n := by
  change DerivedCategory.TStructure.t.IsGE
    ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPushforward f).obj K) n
  rw [DerivedCategory.TStructure.t.isGE_iff_orthogonal (n - 1) n (by omega)]
  intro L g hL
  have := hLE L (n - 1) hL
  refine (adj.homEquiv L K).symm.injective
    ((DerivedCategory.TStructure.t.zero ((adj.homEquiv L K).symm g) (n - 1) n (by omega)).trans ?_)
  rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

end DCAG.Sheaves.RingedToposDerivedPullback

end
