/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/AdjunctionForRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.HomotopyCategory.QuasiIsoAlongExactFunctor

/-!
# The derived adjunction of a morphism of ringed sites

Let `f : (C, 𝒪) ⟶ (D, 𝒪')` be a morphism of ringed sites given by a continuous functor `D ⥤ C`. The
derived direct image `Rf_*` exists on the unbounded derived category and is computed by K-injective
complexes. Let `P` be a class of complexes such that every complex receives a quasi-isomorphism from
one of `P`, and such that `f^*` maps the quasi-isomorphisms between complexes of `P` to
quasi-isomorphisms. Then `Lf^*` exists, and it is left adjoint to `Rf_*`. The class of the K-flat
complexes with flat terms has the first property. If `f^*` is exact, then the class of all
complexes has both.

## Main definitions

* `derivedPushforward`, `derivedPushforwardUnit`: the functor `Rf_*` and the comparison
  `f_* ⟶ Rf_*`.
* `derivedPullback`, `derivedPullbackComparison`: the functor `Lf^*` and the comparison
  `Lf^* ⟶ f^*`.
* `HasResolutions`, `PullbackInvertsQuasiIso`: the two properties of a class of complexes.
* `IsKFlat`: the class of the K-flat complexes with flat terms.
* `derivedPullbackPushforwardAdjunction`: the adjunction `Lf^* ⊣ Rf_*` of a class with the two
  properties.
* `derivedPullbackPushforwardAdjunctionOfExact`: the adjunction for `f^*` exact.

## Main results

* `pushforward_hasRightDerivedFunctor`: the functor `Rf_*` exists.
* `hasResolutions_isKFlat`: every complex has a K-flat resolution with flat terms.
* `derivedPullbackPushforwardAdjunction_unit_fac`: the unit of `Lf^* ⊣ Rf_*` is induced by the unit
  of `f^* ⊣ f_*`.

## Implementation notes

The adjunction needs more than the existence of `Lf^*`: the composite `Rf_* ∘ Lf^*` has to be a left
derived functor. This holds since the complexes of `P` compute `Lf^*`.

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

universe w

/-! ### Classes of resolutions -/

section Resolving

universe v₁ u₁ w₁

variable {Y : RingedTopos.{v₁, u₁, w₁}}
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [HasSheafify Y.J AddCommGrpCat.{w₁}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]

attribute [local instance] DCAG.SheafOfModules.KFlatResolution.hasTotal

/-- Every complex of `𝒪'`-modules receives a quasi-isomorphism from a complex with the property `P`.
-/
abbrev HasResolutions
    (P : ObjectProperty (HomotopyCategory (SheafOfModules.{w₁}
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ))) : Prop :=
  ∀ M : HomotopyCategory (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ),
    ∃ (K : HomotopyCategory (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ)) (_ : P K) (s : K ⟶ M),
      HomotopyCategory.quasiIso (SheafOfModules.{w₁}
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ) s

/-- The K-flat complexes of `𝒪'`-modules with flat terms. -/
def IsKFlat : ObjectProperty (HomotopyCategory (SheafOfModules.{w₁}
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ)) :=
  fun M ↦ @CochainComplex.KFlatBifunctor.KFlat
    (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    _ _ _ _ _ _
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} Y.O)
    (DCAG.SheafOfModules.Tensor.sheafTensor_additive.{u₁, v₁, w₁, w₁, w₁} Y.O)
    (DCAG.SheafOfModules.Tensor.sheafTensor_obj_additive.{u₁, v₁, w₁, w₁, w₁} Y.O)
    _ M.as ∧
    ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v₁, u₁, w₁, w₁} (O := Y.O) (M.as.X i)

omit [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})] in
/-- Every complex of `𝒪'`-modules receives a quasi-isomorphism from a K-flat complex with flat
terms. Source: [Stacks Project, Tag 06YS]. -/
theorem hasResolutions_isKFlat : HasResolutions (IsKFlat (Y := Y)) := by
  intro M
  obtain ⟨N, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨K, g, hK, hflat, hg, _⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution Y.O N
  refine ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K, ⟨hK, hflat⟩,
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g, ?_⟩
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff g).mpr hg

end Resolving

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposSiteHom X Y)

/-- The adjunction `f^* ⊣ f_*` on the homotopy categories. -/
noncomputable abbrev homotopyPullbackPushforwardAdjunction :
    f.pullbackTopos.mapHomotopyCategory (.up ℤ) ⊣
      f.pushforwardTopos.mapHomotopyCategory (.up ℤ) :=
  CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction
    f.pullbackPushforwardAdjunctionTopos (.up ℤ)

section Pushforward

variable [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]

/-- The direct image `f_*`, applied in each degree, with values in the derived category. -/
noncomputable abbrev pushforwardOnHomotopy :
    HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  f.pushforwardTopos.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

/-- The derived direct image `Rf_*` exists on the unbounded derived category. Source: [Stacks
Project, Tag 07A5]. -/
instance pushforward_hasRightDerivedFunctor :
    (pushforwardOnHomotopy f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ)) :=
  have := SheafOfModules.isGrothendieckAbelianU (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  have := UnboundedComplexes.hasPointwiseRightDerivedFunctor.{w} (pushforwardOnHomotopy f)
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

variable [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- The derived direct image `Rf_* : D(𝒪) ⥤ D(𝒪')`. -/
noncomputable abbrev derivedPushforward :
    DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (pushforwardOnHomotopy f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (.up ℤ))

/-- The comparison `f_* ⟶ Rf_*` of the degreewise direct image with the derived one. -/
noncomputable abbrev derivedPushforwardUnit :
    pushforwardOnHomotopy f ⟶ DerivedCategory.Qh ⋙ derivedPushforward f :=
  (pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (.up ℤ))

end Pushforward

variable [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- The inverse image `f^*`, applied in each degree, with values in the derived category. -/
noncomputable abbrev pullbackOnHomotopy :
    HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  f.pullbackTopos.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh

section Pullback

variable (P : ObjectProperty (HomotopyCategory (SheafOfModules.{w}
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ)))

/-- The degreewise inverse image maps every quasi-isomorphism between complexes with the property
`P` to an isomorphism of the derived category. -/
abbrev PullbackInvertsQuasiIso : Prop :=
  ∀ {K M : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ)} (s : K ⟶ M),
    HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ) s → P K → P M →
      IsIso ((pullbackOnHomotopy f).map s)

variable (hP : HasResolutions P) (hinv : PullbackInvertsQuasiIso f P)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
include hP hinv in
/-- If `P` has the two properties, then `Lf^*` exists as a pointwise left derived functor. -/
theorem pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor :
    (pullbackOnHomotopy f).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ)) :=
  LeftDerivedByResolutions.hasPointwiseLeftDerivedFunctor_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ)) P hP
    (pullbackOnHomotopy f) hinv

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
include hP hinv in
/-- If `P` has the two properties, then `Lf^*` exists. -/
theorem pullbackOnHomotopy_hasLeftDerivedFunctor :
    (pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ)) :=
  have := pullbackOnHomotopy_hasPointwiseLeftDerivedFunctor f P hP hinv
  Functor.hasLeftDerivedFunctor_of_hasPointwiseLeftDerivedFunctor _ _

end Pullback

section

variable [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]
variable [(pullbackOnHomotopy f).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (.up ℤ))]

/-- The derived inverse image `Lf^* : D(𝒪') ⥤ D(𝒪)`. Source: [Stacks Project, Tag 06YY]. -/
@[stacks 06YY "the derived pullback functor"]
noncomputable abbrev derivedPullback :
    DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ⥤
      DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  (pullbackOnHomotopy f).totalLeftDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ))

/-- The comparison `Lf^* ⟶ f^*` of the derived inverse image with the degreewise one. Source:
[Stacks Project, Tag 06YY]. -/
@[stacks 06YY "canonical comparison"]
noncomputable abbrev derivedPullbackComparison :
    DerivedCategory.Qh ⋙ derivedPullback f ⟶ pullbackOnHomotopy f :=
  (pullbackOnHomotopy f).totalLeftDerivedCounit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ))

end

section Main

variable [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]
variable (P : ObjectProperty (HomotopyCategory (SheafOfModules.{w}
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (.up ℤ)))
  [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ))]
  (hP : HasResolutions P) (hinv : PullbackInvertsQuasiIso f P)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
include hP hinv in
/-- If `P` has the two properties, then `Rf_* ∘ Lf^*` is a left derived functor. -/
theorem comp_isLeftDerivedFunctor :
    (derivedPullback f ⋙ derivedPushforward f).IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Qh (derivedPullback f)
          (derivedPushforward f)).inv ≫
        Functor.whiskerRight (derivedPullbackComparison f) (derivedPushforward f))
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions _ P hP
    (pullbackOnHomotopy f) hinv DerivedCategory.Qh (derivedPullback f)
    (derivedPullbackComparison f) (derivedPushforward f)

include hP hinv in
/-- The adjunction `Lf^* ⊣ Rf_*` on the unbounded derived categories, for a class `P` with the two
properties. Source: [Stacks Project, Tag 07A6]. -/
noncomputable def derivedPullbackPushforwardAdjunction :
    derivedPullback f ⊣ derivedPushforward f :=
  have := comp_isLeftDerivedFunctor f P hP hinv
  have := SheafOfModules.isGrothendieckAbelianU (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  UnboundedComplexes.derivedAdjunction.{w} (homotopyPullbackPushforwardAdjunction f)
    (HomotopyCategory.quasiIso _ _) (derivedPullbackComparison f) (derivedPushforwardUnit f)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
include hP hinv in
/-- The unit of `Lf^* ⊣ Rf_*` is induced by the unit of `f^* ⊣ f_*`. -/
theorem derivedPullbackPushforwardAdjunction_unit_fac
    (M : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (.up ℤ)) :
    (derivedPullbackPushforwardAdjunction f P hP hinv).unit.app
          (DerivedCategory.Qh.obj M) ≫
        (derivedPushforward f).map ((derivedPullbackComparison f).app M) =
      DerivedCategory.Qh.map ((homotopyPullbackPushforwardAdjunction f).unit.app M) ≫
        (derivedPushforwardUnit f).app
          ((f.pullbackTopos.mapHomotopyCategory (.up ℤ)).obj M) :=
  have := comp_isLeftDerivedFunctor f P hP hinv
  have := SheafOfModules.isGrothendieckAbelianU (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  UnboundedComplexes.derivedAdjunction_unit_app.{w} (homotopyPullbackPushforwardAdjunction f)
    (HomotopyCategory.quasiIso _ _) (derivedPullbackComparison f) (derivedPushforwardUnit f) M

end Main

section Exact

/-- Every complex is resolved by a complex: itself. -/
theorem hasResolutions_top (Z : RingedTopos.{w, w, w})
    [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasSheafify Z.J AddCommGrpCat.{w}]
    [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    ∀ M : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
        (.up ℤ),
      ∃ (K : HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
          (.up ℤ))
        (_ : (⊤ : ObjectProperty
          (HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
            (.up ℤ))) K) (s : K ⟶ M),
        HomotopyCategory.quasiIso (SheafOfModules.{w}
          (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) (.up ℤ) s :=
  fun M ↦ ⟨M, trivial, 𝟙 M, MorphismProperty.id_mem _ _⟩

variable [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos]

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- If `f^*` is exact, then it maps every quasi-isomorphism to an isomorphism of the derived
category. -/
theorem pullbackInvertsQuasiIso_top : PullbackInvertsQuasiIso f ⊤ :=
  fun s hs _ _ ↦ Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) _
    (f.pullbackTopos.quasiIso_mapHomotopyCategory_map (.up ℤ) s hs)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- If `f^*` is exact, then `Lf^*` exists. -/
theorem pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact :
    (pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ)) :=
  pullbackOnHomotopy_hasLeftDerivedFunctor f ⊤ (hasResolutions_top Y)
    (pullbackInvertsQuasiIso_top f)

/-- The adjunction `Lf^* ⊣ Rf_*` if `f^*` is exact. Source: [Stacks Project, Tag 07A6]. -/
noncomputable def derivedPullbackPushforwardAdjunctionOfExact
    [HasDerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))]
    [(pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (.up ℤ))] :
    derivedPullback f ⊣ derivedPushforward f :=
  derivedPullbackPushforwardAdjunction f ⊤ (hasResolutions_top Y)
    (pullbackInvertsQuasiIso_top f)

end Exact

end DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

end
