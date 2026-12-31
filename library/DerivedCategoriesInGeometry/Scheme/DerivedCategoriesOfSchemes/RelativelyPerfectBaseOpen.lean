/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectBaseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectArrowIso

/-!
# Relative perfectness over an open of the base

Let `j : W ⟶ S` be an open immersion of schemes and `g : X ⟶ W` a morphism with `X` quasi-compact.
The ringed spaces `(X, g⁻¹𝒪_W)` and `(X, (g ≫ j)⁻¹𝒪_S)` are isomorphic, and derived pullback along
this isomorphism identifies derived restriction of scalars along `g` and along `g ≫ j`.  So an
object of `D(𝒪_X)` is perfect relative to `S` if and only if it is perfect relative to `W`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.baseOpenInverseImageIso`: the isomorphism
  `(X, (g ≫ j)⁻¹𝒪_S) ≅ (X, g⁻¹𝒪_W)`.
* `AlgebraicGeometry.Scheme.Hom.derivedScalarRestrictionBaseOpenIso`: derived restriction of scalars
  along `g ≫ j` is the derived pullback of that along `g`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.locallyHasFiniteTorDimension_baseOpen_iff`: finite Tor dimension
  over `S` and over `W`.
* `AlgebraicGeometry.Scheme.Hom.isPerfectRelativeTo_baseOpen_iff`: relative perfectness over `S` and
  over `W`.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect
open RingedSpaceModuleAdjunction
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RingedSpace

variable (S : RingedSpace.{u, u}) {Z : TopCat.{u}} (i : Z ⟶ S.carrier)

/-- The morphism to `(Z, i⁻¹𝒪_S)` given by a map to `Z` and a morphism to `S` depends only on these
two. -/
theorem inverseImageLiftOfHom_congr₂ {V : RingedSpace.{u, u}} {g g' : V.carrier ⟶ Z}
    (hg : g = g') {q q' : V ⟶ S} (hqq : q = q') (hq : q.hom.base = g ≫ i)
    (hq' : q'.hom.base = g' ≫ i) :
    inverseImageLiftOfHom S i V g q hq = inverseImageLiftOfHom S i V g' q' hq' := by
  subst hg hqq
  rfl

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Hom

variable {X W S : Scheme.{u}} (g : X ⟶ W) (j : W ⟶ S) [IsOpenImmersion j]

/-- An open immersion of schemes as a morphism of ringed spaces. -/
def ringedOpenImmersion : W.toRingedSpace ⟶ S.toRingedSpace :=
  Scheme.forgetToRingedSpace.map j

/-- An open immersion of schemes is an open immersion of ringed spaces. -/
instance : SheafedSpace.IsOpenImmersion (ringedOpenImmersion j) :=
  show LocallyRingedSpace.IsOpenImmersion j.toLRSHom from inferInstance

/-- The square `(𝟙 X, j)` from `g` to `g ≫ j` in the arrow category of ringed spaces. -/
def baseOpenArrowHom : ringedArrow g ⟶ ringedArrow (g ≫ j) :=
  Arrow.homMk (𝟙 _) (Scheme.forgetToRingedSpace.map j)
    (by rw [Category.id_comp]; exact Scheme.forgetToRingedSpace.map_comp g j)

/-- The morphism `(X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S)` given by `j`. -/
def baseOpenInverseImageMap :
    RingedSpace.inverseImage W.toRingedSpace g.base ⟶
      RingedSpace.inverseImage S.toRingedSpace (g ≫ j).base :=
  inverseImageArrow.map (baseOpenArrowHom g j)

omit [IsOpenImmersion j] in
/-- The morphism `(X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S)` is given by the identity of `X` and the composite
`(X, g⁻¹𝒪_W) ⟶ W ⟶ S`. -/
theorem baseOpenInverseImageMap_eq :
    baseOpenInverseImageMap g j =
      inverseImageLiftOfHom S.toRingedSpace (g ≫ j).base
        (RingedSpace.inverseImage W.toRingedSpace g.base) (𝟙 _)
        (inverseImageProjection W.toRingedSpace g.base ≫ ringedOpenImmersion j)
        (arrow_base_comm (baseOpenArrowHom g j)) :=
  rfl

omit [IsOpenImmersion j] in
/-- The composites `(X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S) ⟶ S` and `(X, g⁻¹𝒪_W) ⟶ W ⟶ S` agree. -/
theorem baseOpenInverseImageMap_comp_projection :
    baseOpenInverseImageMap g j ≫ inverseImageProjection S.toRingedSpace (g ≫ j).base =
      inverseImageProjection W.toRingedSpace g.base ≫ ringedOpenImmersion j :=
  inverseImageArrowMap_comp_projection (baseOpenArrowHom g j)

omit [IsOpenImmersion j] in
/-- The range of `(X, (g ≫ j)⁻¹𝒪_S) ⟶ S` lies in the range of `j`. -/
theorem range_inverseImageProjection_subset :
    Set.range (inverseImageProjection S.toRingedSpace (g ≫ j).base).hom.base ⊆
      Set.range (ringedOpenImmersion j).hom.base := by
  rintro _ ⟨x, rfl⟩
  exact ⟨g.base x, (ConcreteCategory.congr_hom (Scheme.Hom.comp_base g j) x).symm⟩

/-- The morphism `(X, (g ≫ j)⁻¹𝒪_S) ⟶ W` through which `(X, (g ≫ j)⁻¹𝒪_S) ⟶ S` factors. -/
def baseOpenProjectionLift :
    RingedSpace.inverseImage S.toRingedSpace (g ≫ j).base ⟶ W.toRingedSpace :=
  InducedCategory.homMk (PresheafedSpace.IsOpenImmersion.lift (ringedOpenImmersion j).hom
    (inverseImageProjection S.toRingedSpace (g ≫ j).base).hom
      (range_inverseImageProjection_subset g j))

/-- The composite `(X, (g ≫ j)⁻¹𝒪_S) ⟶ W ⟶ S` is the projection. -/
theorem baseOpenProjectionLift_comp :
    baseOpenProjectionLift g j ≫ ringedOpenImmersion j =
      inverseImageProjection S.toRingedSpace (g ≫ j).base :=
  InducedCategory.hom_ext (PresheafedSpace.IsOpenImmersion.lift_fac (ringedOpenImmersion j).hom
    (inverseImageProjection S.toRingedSpace (g ≫ j).base).hom
      (range_inverseImageProjection_subset g j))

/-- The underlying map of `(X, (g ≫ j)⁻¹𝒪_S) ⟶ W` is that of `g`. -/
theorem baseOpenProjectionLift_base :
    (baseOpenProjectionLift g j).hom.base = g.base := by
  have : Mono j.base := (TopCat.mono_iff_injective _).2 j.isOpenEmbedding.injective
  refine (cancel_mono j.base).1 ?_
  exact (congrArg (fun t ↦ t.hom.base) (baseOpenProjectionLift_comp g j)).trans
    (Scheme.Hom.comp_base g j)

/-- The morphism `(X, (g ≫ j)⁻¹𝒪_S) ⟶ (X, g⁻¹𝒪_W)`. -/
def baseOpenInverseImageInv :
    RingedSpace.inverseImage S.toRingedSpace (g ≫ j).base ⟶
      RingedSpace.inverseImage W.toRingedSpace g.base :=
  inverseImageLiftOfHom W.toRingedSpace g.base _ (𝟙 _) (baseOpenProjectionLift g j)
    ((baseOpenProjectionLift_base g j).trans (Category.id_comp _).symm)

/-- The composite `(X, (g ≫ j)⁻¹𝒪_S) ⟶ (X, g⁻¹𝒪_W) ⟶ W` is
`AlgebraicGeometry.Scheme.Hom.baseOpenProjectionLift`. -/
theorem baseOpenInverseImageInv_comp_projection :
    baseOpenInverseImageInv g j ≫ inverseImageProjection W.toRingedSpace g.base =
      baseOpenProjectionLift g j :=
  inverseImageLiftOfHom_comp_projection _ _ _ _ _ _

/-- The composite `(X, (g ≫ j)⁻¹𝒪_S) ⟶ (X, g⁻¹𝒪_W) ⟶ W ⟶ S` is the projection. -/
theorem baseOpenInverseImageInv_comp_projection_comp :
    baseOpenInverseImageInv g j ≫ inverseImageProjection W.toRingedSpace g.base ≫
        ringedOpenImmersion j =
      inverseImageProjection S.toRingedSpace (g ≫ j).base := by
  rw [← Category.assoc, baseOpenInverseImageInv_comp_projection, baseOpenProjectionLift_comp]

/-- The composite `(X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S) ⟶ W` is the projection. -/
theorem baseOpenInverseImageMap_comp_lift :
    baseOpenInverseImageMap g j ≫ baseOpenProjectionLift g j =
      inverseImageProjection W.toRingedSpace g.base := by
  rw [← cancel_mono (ringedOpenImmersion j), Category.assoc, baseOpenProjectionLift_comp,
    baseOpenInverseImageMap_comp_projection]

/-- Let `γ : (Z, i⁻¹𝒪_S) ⟶ (Z, k⁻¹𝒪_T)` be the identity on `Z` and `q : (Z, k⁻¹𝒪_T) ⟶ S` a morphism
such that `γ ≫ q` is the projection.  Then `γ` followed by the morphism to `(Z, i⁻¹𝒪_S)` given by
`q` is the identity. -/
private theorem comp_inverseImageLiftOfHom_eq_id {S T : RingedSpace.{u, u}} {Z : TopCat.{u}}
    (i : Z ⟶ S.carrier) (k : Z ⟶ T.carrier) (γ : RingedSpace.inverseImage S i ⟶
      RingedSpace.inverseImage T k) (q : RingedSpace.inverseImage T k ⟶ S)
    (hq : q.hom.base = 𝟙 Z ≫ i) (hγ : γ.hom.base = 𝟙 Z) (h : γ ≫ q = inverseImageProjection S i) :
    γ ≫ inverseImageLiftOfHom S i (RingedSpace.inverseImage T k) (𝟙 _) q hq = 𝟙 _ := by
  refine (comp_inverseImageLiftOfHom _ _ _ _ γ _ _
    ((congrArg (fun t ↦ t.hom.base) h).trans (by simp [hγ]))).trans ?_
  refine (inverseImageLiftOfHom_congr₂ S i ((Category.comp_id _).trans hγ) h _ rfl).trans ?_
  exact inverseImageLiftOfHom_projection_eq_id _ _ rfl

/-- The composite `(X, (g ≫ j)⁻¹𝒪_S) ⟶ (X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S)` is the identity. -/
theorem baseOpenInverseImageInv_comp_map :
    baseOpenInverseImageInv g j ≫ baseOpenInverseImageMap g j = 𝟙 _ := by
  rw [baseOpenInverseImageMap_eq]
  exact comp_inverseImageLiftOfHom_eq_id _ _ _ _ _ rfl
    (baseOpenInverseImageInv_comp_projection_comp g j)

/-- The composite `(X, g⁻¹𝒪_W) ⟶ (X, (g ≫ j)⁻¹𝒪_S) ⟶ (X, g⁻¹𝒪_W)` is the identity. -/
theorem baseOpenInverseImageMap_comp_inv :
    baseOpenInverseImageMap g j ≫ baseOpenInverseImageInv g j = 𝟙 _ :=
  comp_inverseImageLiftOfHom_eq_id _ _ _ _ _ rfl (baseOpenInverseImageMap_comp_lift g j)

/-- **The isomorphism `(X, (g ≫ j)⁻¹𝒪_S) ≅ (X, g⁻¹𝒪_W)`** for an open immersion `j`. -/
def baseOpenInverseImageIso :
    RingedSpace.inverseImage S.toRingedSpace (g ≫ j).base ≅
      RingedSpace.inverseImage W.toRingedSpace g.base where
  hom := baseOpenInverseImageInv g j
  inv := baseOpenInverseImageMap g j
  hom_inv_id := baseOpenInverseImageInv_comp_map g j
  inv_hom_id := baseOpenInverseImageMap_comp_inv g j

/-- The morphism `(X, 𝒪_X) ⟶ (X, (g ≫ j)⁻¹𝒪_S)` is the composite
`(X, 𝒪_X) ⟶ (X, g⁻¹𝒪_W) ≅ (X, (g ≫ j)⁻¹𝒪_S)`. -/
theorem arrowUnit_comp_eq :
    arrowUnit (g ≫ j) = arrowUnit g ≫ (baseOpenInverseImageIso g j).inv :=
  (Category.id_comp _).symm.trans (inverseImageArrowUnit.naturality (baseOpenArrowHom g j))

/-- **Restriction of scalars along `g ≫ j` is restriction of scalars along `g` followed by pullback
along `(X, (g ≫ j)⁻¹𝒪_S) ≅ (X, g⁻¹𝒪_W)`.** -/
def scalarRestrictionBaseOpenIso :
    modulePushforward (arrowUnit (g ≫ j)) ≅
      modulePushforward (arrowUnit g) ⋙ modulePullback (baseOpenInverseImageIso g j).hom :=
  eqToIso (congrArg modulePushforward (arrowUnit_comp_eq g j)) ≪≫
    (modulePushforwardComp (arrowUnit g)
      (baseOpenInverseImageIso g j).inv).symm ≪≫
    Functor.isoWhiskerLeft _
      (modulePullbackIsoPushforwardInv (baseOpenInverseImageIso g j)).symm

/-- Derived pushforward along `(X, 𝒪_X) ⟶ (X, (g ≫ j)⁻¹𝒪_S)` is derived pushforward along
`(X, 𝒪_X) ⟶ (X, g⁻¹𝒪_W)` followed by derived pullback along
`(X, (g ≫ j)⁻¹𝒪_S) ≅ (X, g⁻¹𝒪_W)`. -/
def derivedPushforwardArrowUnitBaseOpenIso
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    (modulePushforward (arrowUnit (g ≫ j))).mapDerivedCategory.obj E ≅
      (derivedPullback (baseOpenInverseImageIso g j).hom).obj
        ((modulePushforward (arrowUnit g)).mapDerivedCategory.obj E) :=
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (scalarRestrictionBaseOpenIso g j)).app E ≪≫
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).app E ≪≫
    (DCAG.Cohomology.DerivedPullbackAlongIso.derivedPullbackIsoMapDerivedCategory
      (baseOpenInverseImageIso g j)).symm.app _

/-- **Derived restriction of scalars along `g ≫ j` is derived restriction of scalars along `g`
followed by derived pullback along `(X, (g ≫ j)⁻¹𝒪_S) ≅ (X, g⁻¹𝒪_W)`.** -/
def derivedScalarRestrictionBaseOpenIso (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    (derivedScalarRestriction (g ≫ j)).obj E ≅
      (derivedPullback (baseOpenInverseImageIso g j).hom).obj
        ((derivedScalarRestriction g).obj E) := by
  rw [derivedScalarRestriction_eq_mapDerivedCategory (g ≫ j),
    derivedScalarRestriction_eq_mapDerivedCategory g]
  exact derivedPushforwardArrowUnitBaseOpenIso g j E

/-- For an open immersion `j : W ⟶ S` and `g : X ⟶ W` with `X` quasi-compact, an object of `D(𝒪_X)`
locally has finite Tor dimension over `(g ≫ j)⁻¹𝒪_S` if and only if it does over `g⁻¹𝒪_W`. -/
theorem locallyHasFiniteTorDimension_baseOpen_comp_iff [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    RingedSpace.LocallyHasFiniteTorDimension
        (RingedSpace.inverseImage S.toRingedSpace (g ≫ j).base)
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedScalarRestriction (g ≫ j)).obj E) ↔
      RingedSpace.LocallyHasFiniteTorDimension (RingedSpace.inverseImage W.toRingedSpace g.base)
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedScalarRestriction g).obj E) :=
  ⟨fun h ↦ (RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff
      (baseOpenInverseImageIso g j) _).1
      (RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso
        (derivedScalarRestrictionBaseOpenIso g j E) h),
    fun h ↦ RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_of_iso
      (derivedScalarRestrictionBaseOpenIso g j E).symm
      ((RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iso_iff
        (baseOpenInverseImageIso g j) _).2 h)⟩

/-- **Finite Tor dimension over an open of the base**: for `f = g ≫ j` with `j` an open immersion
and `X` quasi-compact, an object of `D(𝒪_X)` locally has finite Tor dimension over `f⁻¹𝒪_S` if and
only if it does over `g⁻¹𝒪_W`. -/
theorem locallyHasFiniteTorDimension_baseOpen_iff [CompactSpace X.carrier] {f : X ⟶ S}
    (hf : g ≫ j = f) (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    RingedSpace.LocallyHasFiniteTorDimension (RingedSpace.inverseImage S.toRingedSpace f.base)
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedScalarRestriction f).obj E) ↔
      RingedSpace.LocallyHasFiniteTorDimension (RingedSpace.inverseImage W.toRingedSpace g.base)
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedScalarRestriction g).obj E) := by
  subst hf
  exact locallyHasFiniteTorDimension_baseOpen_comp_iff g j E

/-- **Relative perfectness, [Stacks, Tag 0DI0], over an open of the base.**  For `f = g ≫ j` with
`j` an open immersion and `X` quasi-compact, an object of `D(𝒪_X)` is perfect relative to `S` if and
only if it is perfect relative to `W`. -/
theorem isPerfectRelativeTo_baseOpen_iff [CompactSpace X.carrier] {f : X ⟶ S} (hf : g ≫ j = f)
    [Flat f] [LocallyOfFinitePresentation f] [Flat g] [LocallyOfFinitePresentation g]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) :
    f.IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E ↔
      g.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E :=
  and_congr Iff.rfl (locallyHasFiniteTorDimension_baseOpen_iff g j hf E)

end AlgebraicGeometry.Scheme.Hom

end
