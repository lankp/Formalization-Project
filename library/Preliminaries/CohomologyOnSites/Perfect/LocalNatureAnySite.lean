/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/LocalNatureAnySite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.Perfect.LocalModelsGeneral
public import Preliminaries.CohomologyOnSites.Perfect.LocalModels
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.TorAmplitude.LocallyFiniteTorDimension

/-!
# Perfectness of a derived object is local on the site, on a site of any size

Let `(C, O)` be a ringed site and let `E` be an object of `D(O)`. If every object `U` of `C`
admits a covering `{V → U}` such that each restriction `E|_V` is perfect on the localized ringed
site `(C/V, O|_V)`, then `E` is itself perfect. This is the local-to-global half of Stacks 08G5
read through the local models of Stacks 08G6, part (1), with the objects of the site, its
morphisms and the sections of its structure sheaf in three independent universes.

## Main results

* `AlgebraicGeometry.RingedSite.isPerfect_of_locally_anySite`: perfectness descends along a
  covering.
* `AlgebraicGeometry.RingedSite.exists_covering_strictlyPerfect_of_isPerfect_over`: a perfect
  restriction `E|_V` is locally represented by strictly perfect complexes on `C`.

## Implementation notes

The hypothesis is used only at the terminal object `Over.mk (𝟙 V)` of `C/V`, whose covering
presieves are those of `V` in `C`. The strictly perfect model over an object `Z` of `C/V` lives on
`(C/V)/Z` and is carried down to `C/Z.left` by `DCAG.SheafOfModules.sliceBackward`, which is exact
and matches up the two structure sheaves. It is compared there with the restriction of a chosen
representative of `E`, as a quasi-isomorphism of complexes.

The three universes are independent because `AlgebraicGeometry.Space.smallEtaleRingedSite` has
its objects one universe above its morphisms.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
* [Stacks Project, Tag 08FU](https://stacks.math.columbia.edu/tag/08FU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w d

namespace AlgebraicGeometry.RingedSite

section Transfer

/-- **An exact functor carries a quasi-isomorphism to a quasi-isomorphism, up to a chosen
isomorphism of its target.** The quasi-isomorphism is an explicit hypothesis rather than an
instance: at the use site the source complex is written at one of the two spellings of the
structure sheaf of a slice and the functor at the other, and the two agree at default
transparency but not at the transparency typeclass synthesis uses. -/
private theorem quasiIsoMapCompIsoGeneral {A D : Type*} [Category A] [Abelian A] [Category D]
    [Abelian D] (T : A ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {K L : CochainComplex A ℤ} {M : CochainComplex D ℤ} (ψ : K ⟶ L)
    (ε : (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ≅ M) (hψ : QuasiIso ψ) :
    QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ ≫ ε.hom) := by
  have := hψ
  have : T.PreservesHomology := Functor.preservesHomologyOfExact T
  have : QuasiIso ((T.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) := inferInstance
  have : IsIso ε.hom := ε.isIso_hom
  infer_instance

end Transfer

section GeneralUniverses

local instance perfGenOvHasSheafifyIterAll (X : RingedSite.{u, v, w})
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}] (U : X.C) :
    ∀ W : (X.over U).C, HasSheafify ((X.over U).J.over W) AddCommGrpCat.{w} :=
  fun W => (inferInstance : ∀ (U : X.C) (W : Over U),
    HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}) U W

local instance perfGenOvWEqIterAll (X : RingedSite.{u, v, w})
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}] (U : X.C) :
    ∀ W : (X.over U).C, ((X.over U).J.over W).WEqualsLocallyBijective AddCommGrpCat.{w} :=
  fun W => (inferInstance : ∀ (U : X.C) (W : Over U),
    ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}) U W

-- Exactness of restriction to a slice and of restriction along an arrow of the site. These are
-- the universe-general local instances `ovFunctorLimits`, `ovFunctorColimits`, `overMapLimits`
-- and `overMapColimits` of
-- `library/Preliminaries/CohomologyOnSites/PseudoCoherent/LocalNature.lean`, whose
-- declarations are imported, so only the instance attribute is re-enabled here. The
-- `AddCommGrpCat.{0}` instances of
-- `library/Preliminaries/CohomologyOnSites/PseudoCoherent/BoundedLocalApproximations.lean`,
-- which the statement pinned to `Type` borrows, restate the same content for sections in
-- `Type`.
attribute [local instance] ovFunctorLimits ovFunctorColimits overMapLimits overMapColimits

/-- Transport of sheaves of modules from an iterated slice `(C/V)/Z` down to `C/Z.left`
preserves finite limits. This names the instance at the spelling of the arrow that the
descent argument below produces, `W.hom` for `W` an object of the slice: synthesizing the
sheafification hypotheses of
`DCAG.SheafOfModules.sliceBackward_preservesFiniteLimits` against the iterated-slice
hypotheses of this section is what costs, and here it is paid once. -/
private theorem perfGenSliceBackwardLimits (X : RingedSite.{u, v, w})
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {V : X.C} (W : Over V) :
    PreservesFiniteLimits
      (DCAG.SheafOfModules.sliceBackward.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        W.hom) :=
  DCAG.SheafOfModules.sliceBackward_preservesFiniteLimits W.hom

/-- Transport of sheaves of modules from an iterated slice `(C/V)/Z` down to `C/Z.left`
preserves finite colimits, named at the same spelling and for the same reason as
`perfGenSliceBackwardLimits`. -/
private theorem perfGenSliceBackwardColimits (X : RingedSite.{u, v, w})
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {V : X.C} (W : Over V) :
    PreservesFiniteColimits
      (DCAG.SheafOfModules.sliceBackward.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        W.hom) :=
  DCAG.SheafOfModules.sliceBackward_preservesFiniteColimits W.hom

/-- A strictly perfect complex on an iterated slice `(C/V)/Z` transports to a strictly perfect
complex on the slice `C/Z.left`, the transport being exact and matching up the two structure
sheaves. -/
private theorem perfGenIsStrictlyPerfectSliceBackward (X : RingedSite.{u, v, w})
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {V : X.C} (W : Over V)
    {P : CochainComplex (SheafOfModules.{w}
      (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V).over (Over.mk W.hom))) ℤ}
    (hP : IsStrictlyPerfect
      (((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V).over (Over.mk W.hom)) P) :
    IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W.left)
      (((DCAG.SheafOfModules.sliceBackward.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        W.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  have : PreservesFiniteColimits (DCAG.SheafOfModules.sliceBackward.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) W.hom) :=
    perfGenSliceBackwardColimits X W
  SheafOfModules.isStrictlyPerfect_map _
    (DCAG.SheafOfModules.sliceBackwardUnitIso.{w} W.hom).symm hP

attribute [local instance] locallyOverRingSheafHasDerivedCategory ovHasDerived

/-- A strictly perfect model over an iterated slice `(C/V)/Z` of a complex that represents `K|_V`
gives a strictly perfect complex over `Z.left` that represents `K`. -/
private theorem exists_strictlyPerfect_of_quasiIso_slice (X : RingedSite.{u, v, w})
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasDerivedCategory.{d}
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))]
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    {V : X.C} (Ecpx : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf (X.over V).O)) ℤ)
    (eE' : DerivedCategory.Q.obj (Ecpx : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ) ≅
          DerivedCategory.Q.obj (X.restrictComplex K V)) (Z : Over V)
    {P : CochainComplex (SheafOfModules.{w}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (X.over V).O).over Z)) ℤ}
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf (X.over V).O).over Z) P)
    (q : P ⟶ (X.over V).restrictComplex Ecpx Z) (hq : QuasiIso q) :
    ∃ P' : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over Z.left)) ℤ,
      IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over Z.left) P' ∧
        Nonempty (DerivedCategory.Q.obj P' ≅
          DerivedCategory.Q.obj (X.restrictComplex K Z.left)) := by
  let Om := SheafOfModules.overMap.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) Z.hom
  let Sb :=
    DCAG.SheafOfModules.sliceBackward.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) Z.hom
  let Sbc := Sb.mapHomologicalComplex (ComplexShape.up ℤ)
  have : PreservesFiniteLimits Sb := perfGenSliceBackwardLimits X Z
  have : PreservesFiniteColimits Sb := perfGenSliceBackwardColimits X Z
  have : Sb.PreservesHomology := Functor.preservesHomologyOfExact Sb
  let e₁ : Sbc.obj ((X.over V).restrictComplex Ecpx Z) ≅
      ((Om.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Ecpx : CochainComplex
        (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ)) :=
    (DCAG.SheafOfModules.sliceBackwardComplexIso.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) Z.hom).app Ecpx
  let β := Sbc.map q ≫ e₁.hom
  have hβ : QuasiIso β := quasiIsoMapCompIsoGeneral Sb q e₁ hq
  have : IsIso (DerivedCategory.Q.map β) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso
      (C := SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over Z.left))
      β).2 hβ
  refine ⟨Sbc.obj P, perfGenIsStrictlyPerfectSliceBackward X Z hP, ⟨?_⟩⟩
  refine asIso (DerivedCategory.Q.map β) ≪≫ ?_
  refine (Om.mapDerivedCategoryFactors.app _).symm ≪≫ Om.mapDerivedCategory.mapIso eE' ≪≫ ?_
  refine Om.mapDerivedCategoryFactors.app _ ≪≫ ?_
  exact DerivedCategory.Q.mapIso
    ((DCAG.SheafOfModules.overFunctorMapComplexIso
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) Z.hom).app K)

/-- If the restriction `E|_V` is perfect on `(C/V, O|_V)`, then `V` admits a covering over each
member `W` of which `E|_W` is represented by a strictly perfect complex. -/
theorem exists_covering_strictlyPerfect_of_isPerfect_over (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{d} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    [∀ U : X.C, HasDerivedCategory.{d}
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))]
    (E : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {V : X.C} (hV : (X.over V).IsPerfect
      ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        V).mapDerivedCategory.obj E)) :
    ∃ T : Presieve V, Sieve.generate T ∈ X.J V ∧
      ∀ ⦃W : X.C⦄ (g : W ⟶ V), T g →
        ∃ P : CochainComplex
            (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W)) ℤ,
          IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over W) P ∧
            Nonempty (DerivedCategory.Q.obj P ≅
              (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
                W).mapDerivedCategory.obj E) := by
  classical
  obtain ⟨K, eK⟩ : Σ' K : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ,
      DerivedCategory.Q.obj K ≅ E :=
    ⟨DerivedCategory.Q.objPreimage E, DerivedCategory.Q.objObjPreimageIso E⟩
  have hrepr : ∀ V : X.C, DerivedCategory.Q.obj (X.restrictComplex K V) ≅
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        V).mapDerivedCategory.obj E := fun V =>
    ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      V).mapDerivedCategoryFactors.app K).symm ≪≫
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        V).mapDerivedCategory.mapIso eK
  obtain ⟨Ecpx, hEcpx, ⟨eE⟩⟩ := hV
  have eE' : DerivedCategory.Q.obj (Ecpx : CochainComplex
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ) ≅
        DerivedCategory.Q.obj (X.restrictComplex K V) := eE ≪≫ (hrepr V).symm
  obtain ⟨S₁, hS₁, hdata₁⟩ := hEcpx (Over.mk (𝟙 V))
  refine ⟨Presieve.map (Over.forget V) S₁, ?_, ?_⟩
  · rw [Sieve.generate_map_eq_functorPushforward]
    exact hS₁
  · rintro W g @⟨Z, u, hv⟩
    obtain ⟨P, hP, q, hq⟩ := hdata₁ u hv
    obtain ⟨P', hP', ⟨e'⟩⟩ := exists_strictlyPerfect_of_quasiIso_slice X K Ecpx eE' Z hP q hq
    exact ⟨P', hP', ⟨e' ≪≫ hrepr Z.left⟩⟩

/-- **Perfectness descends along a covering.** Let `E` be an object of `D(O)` and suppose that
every object `U` of `C` admits a covering `{V → U}` over each member of which the restriction
`E|_V` is perfect on the localized ringed site `(C/V, O|_V)`. Then `E` is perfect.

This is the local-to-global half of Stacks 08G5 read through the local models of Stacks 08G6,
part (1). -/
theorem isPerfect_of_locally_anySite (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U), HasSheafify ((X.J.over U).over W) AddCommGrpCat.{w}]
    [∀ (U : X.C) (W : Over U),
      ((X.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{d} (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    [∀ U : X.C, HasDerivedCategory.{d}
      (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over U))]
    (E : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (h : ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
      ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
        (X.over V).IsPerfect
          ((SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
            V).mapDerivedCategory.obj E)) :
    X.IsPerfect E := by
  refine isPerfect_of_forall_coveringFamily_strictlyPerfect_general X E (fun U => ?_)
  obtain ⟨S, hS, hdata⟩ := h U
  exact X.J.exists_presieve_of_forall_exists hS fun V f hf ↦
    exists_covering_strictlyPerfect_of_isPerfect_over X E (hdata f hf)

end GeneralUniverses

end AlgebraicGeometry.RingedSite

end
